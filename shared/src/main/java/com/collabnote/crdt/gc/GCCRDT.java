package com.collabnote.crdt.gc;

import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;
import java.util.NoSuchElementException;

import com.collabnote.crdt.CRDT;
import com.collabnote.crdt.CRDTID;
import com.collabnote.crdt.CRDTItem;
import com.collabnote.crdt.CRDTItemSerializable;
import com.collabnote.crdt.CRDTLocalListener;
import com.collabnote.crdt.CRDTRemoteTransaction;

public class GCCRDT extends CRDT {
    protected ArrayList<CRDTItemSerializable> pendingRecoverQueue;

    public GCCRDT(int agent, CRDTRemoteTransaction remotelistener, CRDTLocalListener localListener) {
        super(agent, remotelistener, localListener);
        this.pendingRecoverQueue = new ArrayList<>(0);
    }

    public List<CRDTItemSerializable> getPendingRecoverQueue() {
        return this.pendingRecoverQueue;
    }

    /**
     * Returns all locally compacted bracket pairs (left, right) currently marked with
     * getCompactedRight() == true, so a P2P client with non-empty pendingRecoverQueue
     * can request on-demand recovery of those spans from the centralized GC server.
     */
    public List<DeleteGroupSerializable> getCompactedBrackets() {
        List<DeleteGroupSerializable> brackets = new ArrayList<>();
        GCCRDTItem o = (GCCRDTItem) this.start;
        while (o != null) {
            if (o.getCompactedRight() && o.right != null) {
                brackets.add(new DeleteGroupSerializable(o.serialize(), o.right.serialize(), null));
            }
            o = (GCCRDTItem) o.right;
        }
        return brackets;
    }

    private void enqueuePendingRecover(CRDTItemSerializable item) {
        for (CRDTItemSerializable existing : this.pendingRecoverQueue) {
            if (existing.id.equals(item.id)) {
                return;
            }
        }
        this.pendingRecoverQueue.add(item);
    }

    /**
     * Checks whether a remote (e.g. P2P) insert conflicts with a locally compacted GC
     * region and therefore must wait for server RECOVER before integration:
     * - Race 1B: originLeft or originRight was compacted by GC (missing from VersionVectors
     *   despite exists() == true, or detached with getGc() == true).
     * - Race 1A: the integration window [originLeft, originRight) touches any node marked
     *   getCompactedRight() == true (indicating removed interior items / rewired origins).
     */
    protected boolean isBlockedByGC(CRDTItemSerializable item) {
        if (item.isGC) {
            return false;
        }

        GCCRDTItem origL = null;
        if (item.originLeft != null) {
            if (!versionVector.exists(item.originLeft)) {
                // Waiting on causal predecessor (not GC-blocked)
                return false;
            }
            try {
                origL = (GCCRDTItem) versionVector.find(item.originLeft);
                if (origL == null || origL.getGc()) {
                    return true;
                }
            } catch (NoSuchElementException e) {
                return true;
            }
        }

        GCCRDTItem origR = null;
        if (item.originRight != null) {
            if (!versionVector.exists(item.originRight)) {
                // Waiting on causal predecessor (not GC-blocked)
                return false;
            }
            try {
                origR = (GCCRDTItem) versionVector.find(item.originRight);
                if (origR == null || origR.getGc()) {
                    return true;
                }
            } catch (NoSuchElementException e) {
                return true;
            }
        }

        // Scan [origL (or start), origR) for any compacted-right bracket delimiter
        GCCRDTItem o = origL != null ? origL : (GCCRDTItem) this.start;
        while (o != null && o != origR) {
            if (o.getCompactedRight()) {
                return true;
            }
            o = (GCCRDTItem) o.right;
        }

        return false;
    }

    @Override
    public void tryRemoteInsert(CRDTItemSerializable item) {
        if (versionVector.exists(item.id)) {
            if (item.isDeleted)
                tryRemoteDelete(item);
            return;
        }

        if (!item.isGC && isBlockedByGC(item)) {
            enqueuePendingRecover(item);
            return;
        }

        super.tryRemoteInsert(item);
    }

    @Override
    protected void delete(CRDTItem item) {
        if (((GCCRDTItem) item).getGc()) {
            return;
        }
        super.delete(item);
    }

    @Override
    public void tryRemoteDelete(CRDTItemSerializable item) {
        if (versionVector.exists(item.id)) {
            try {
                CRDTItem bitem = versionVector.find(item.id);
                if (bitem != null && !((GCCRDTItem) bitem).getGc())
                    delete(bitem);
            } catch (NoSuchElementException e) {
            }
        } else {
            deleteQueue.add(item);
        }
    }

    @Override
    public CRDTItem bindItem(CRDTItemSerializable item) {
        GCCRDTItem bitem = new GCCRDTItem(
                item.content,
                item.id,
                item.isDeleted,
                null,
                null);

        // make stable gc'ed item to increase vector version only
        if (item.isGC) {
            bitem.setServerGc(true);
            return bitem;
        }

        if (isBlockedByGC(item)) {
            enqueuePendingRecover(item);
            return null;
        }

        return this.bindItem(item, bitem);
    }

    @Override
    protected void integrate(CRDTItem item) {
        if (((GCCRDTItem) item).getServerGc()) {
            return;
        }
        super.integrate(item);
    }

    @Override
    public CRDTItem localInsert(int pos, String value) {
        CRDTItem item = new GCCRDTItem(value,
                new CRDTID(agent, versionVector.get(agent) + 1),
                false,
                null,
                null);
        return this.localInsert(pos, value, item);
    }

    // client gc items expected marked and sorted by deleted group first
    // runs by network thread
    public List<DeleteGroupSerializable> GC(List<DeleteGroupSerializable> items) {
        List<DeleteGroupSerializable> stableDeleteGroup = new ArrayList<>();

        ArrayList<GCCRDTItem> stableDelimiters = new ArrayList<>(items.size() * 2);

        for (DeleteGroupSerializable i : items) {
            GCCRDTItem leftDelimiter;
            GCCRDTItem rightDelimiter;
            try {
                leftDelimiter = (GCCRDTItem) versionVector.find(i.leftDeleteGroup.id);
                if (!leftDelimiter.isDeleted)
                    delete(leftDelimiter);

                rightDelimiter = (GCCRDTItem) versionVector.find(i.rightDeleteGroup.id);

                if (leftDelimiter.getGc() || rightDelimiter.getGc())
                    throw new NoSuchElementException("group has been removed");
            } catch (NoSuchElementException e) {
                continue;
            }

            boolean isDeleteGroupStable = true;
            ArrayList<CRDTID> actualInteriorIds = new ArrayList<>();

            GCCRDTItem o = (GCCRDTItem) leftDelimiter.right;
            // delete group stable if not splitted
            while (o != null && o != rightDelimiter && (isDeleteGroupStable = o.isGarbageCollectable())) {
                actualInteriorIds.add(o.id);
                o = (GCCRDTItem) o.right;
            }
            if (o != rightDelimiter) {
                isDeleteGroupStable = false;
            }

            // Exact-span validation (prevents P2P Race 2: unseen deleted P2P item inside [L, R])
            if (isDeleteGroupStable && i.expectedInteriorIds != null) {
                if (actualInteriorIds.size() != i.expectedInteriorIds.size()) {
                    isDeleteGroupStable = false;
                } else {
                    for (int k = 0; k < actualInteriorIds.size(); k++) {
                        if (!actualInteriorIds.get(k).equals(i.expectedInteriorIds.get(k))) {
                            isDeleteGroupStable = false;
                            break;
                        }
                    }
                }
            }

            if (isDeleteGroupStable) {
                stableDelimiters.add(leftDelimiter);
                stableDelimiters.add(rightDelimiter);
                stableDeleteGroup.add(i);
            }
        }

        // remove vector history without lock, version vector used by network threads
        // operation
        // should be safe
        ArrayList<GCCRDTItem> unremovable = new ArrayList<>(stableDelimiters.size());
        for (int i = 0; i < stableDelimiters.size(); i += 2) {
            GCCRDTItem leftDelimiter = stableDelimiters.get(i);
            GCCRDTItem rightdelimiter = stableDelimiters.get(i + 1);
            // delimiter, level base, conflicted item origin, must set gc to false
            leftDelimiter.setGc(false);
            rightdelimiter.setGc(false);

            GCCRDTItem o = (GCCRDTItem) leftDelimiter.right;
            GCCRDTItem lastKept = leftDelimiter;

            unremovable.add(leftDelimiter);
            while (o != rightdelimiter) {
                // cannot remove level base, items referenced as originRight (leftReferencer > 0),
                // or conflicting originLeft reference items (rightReferencer >= 2)
                if (!o.getLevelBase() && o.getLeftRefrencer() == 0 && o.getRightRefrencer() < 2) {
                    o.setGc(true);
                    lastKept.setCompactedRight(true);
                    o.left.right = o.right;
                    if (o.right != null)
                        o.right.left = o.left;
                    versionVector.remove(o);
                } else {
                    o.setGc(false);
                    unremovable.add(o);
                    lastKept = o;
                }

                if (o == rightdelimiter)
                    break;

                o = (GCCRDTItem) o.right;
            }
            unremovable.add(rightdelimiter);
        }

        // change gc delete group item origin
        for (GCCRDTItem i : unremovable) {
            if (i.getOriginLeft() != null
                    && ((GCCRDTItem) i.getOriginLeft()).isGarbageCollectable()
                    && ((GCCRDTItem) i.getOriginLeft()).getGc()) {
                if (i.left.getOriginRight() != i)
                    i.changeOriginLeft(i.left);
                else
                    // set as a new level starter item
                    i.changeOriginLeft(i.left.getOriginLeft());
            }
            if (i.getOriginRight() != null
                    && ((GCCRDTItem) i.getOriginRight()).isGarbageCollectable()
                    && ((GCCRDTItem) i.getOriginRight()).getGc()) {
                i.changeOriginRight(i.right);
            }
        }

        return stableDeleteGroup;
    }

    // client recover can be run concurrently
    // runs by network thread
    public void recover(List<DeleteGroupSerializable> deleteGroupItems, CRDTItemSerializable newItem) {
        ArrayList<GCCRDTItem> recoveredItems = new ArrayList<>(deleteGroupItems.size());
        ArrayList<CRDTItemSerializable> newItems = new ArrayList<>();
        if (newItem != null)
            newItems.add(newItem);

        // recover state
        for (DeleteGroupSerializable deleteGroup : deleteGroupItems) {
            GCCRDTItem left = null;
            boolean prevWasRecovered = false;
            Iterator<CRDTItemSerializable> it = deleteGroup.gcItems.iterator();
            while (it.hasNext()) {
                CRDTItemSerializable i = it.next();
                GCCRDTItem gcItem = null;
                try {
                    if (versionVector.exists(i.id))
                        gcItem = (GCCRDTItem) versionVector.find(i.id);
                    else {
                        newItems.add(i);
                        it.remove();
                        continue;
                    }
                } catch (NoSuchElementException e) {
                }

                // expected first left is dg left delimiter
                if (left == null) {
                    if (gcItem == null || gcItem.getGc()) {
                        // Left delimiter itself was compacted by an enclosing delete group;
                        // skip this sub-group until the enclosing bracket is recovered.
                        it.remove();
                        continue;
                    }
                    left = gcItem;
                    prevWasRecovered = false;
                } else {
                    boolean isRestoredNode = false;
                    if (gcItem == null) {
                        CRDTItem nextRight = left.right;
                        gcItem = new GCCRDTItem(
                                i.content,
                                i.id,
                                i.isDeleted,
                                left,
                                nextRight);
                        if (nextRight != null) {
                            nextRight.left = gcItem;
                        }
                        // set gc to flag item was gc
                        gcItem.setGc(true);
                        versionVector.recover(gcItem);
                        isRestoredNode = true;
                    } else if (gcItem.getGc()) {
                        CRDTItem nextRight = left.right;
                        gcItem.right = nextRight;
                        if (nextRight != null) {
                            nextRight.left = gcItem;
                        }
                        isRestoredNode = true;
                    }

                    // Only relink pointers across a compacted gap or restored node;
                    // preserve existing links (and any locally/P2P-inserted split items)
                    // when this replica never compacted this interval.
                    if (isRestoredNode || prevWasRecovered || left.getCompactedRight()) {
                        gcItem.left = left;
                        left.right = gcItem;
                    }
                    left = gcItem;
                    prevWasRecovered = isRestoredNode;
                }

                recoveredItems.add(gcItem);
            }
        }

        // recover state origin
        int latestCounter = 0;
        for (DeleteGroupSerializable deleteGroup : deleteGroupItems) {
            for (int i = 0; i < deleteGroup.gcItems.size(); i++) {
                GCCRDTItem recoveredItem = recoveredItems.get(latestCounter + i);

                if (recoveredItem == null)
                    throw new NoSuchElementException("unexpected");

                CRDTID leftId = deleteGroup.gcItems.get(i).originLeft;
                if (leftId != null && !versionVector.exists(leftId))
                    throw new NoSuchElementException("unexpected");
                GCCRDTItem itemOriginLeft = leftId != null ? (GCCRDTItem) versionVector.find(leftId) : null;

                CRDTID rightId = deleteGroup.gcItems.get(i).originRight;
                if (rightId != null && !versionVector.exists(rightId))
                    throw new NoSuchElementException("unexpected");
                GCCRDTItem itemOriginRight = rightId != null ? (GCCRDTItem) versionVector.find(rightId) : null;

                // fix existing item, like delimiter
                recoveredItem.changeOriginLeft(itemOriginLeft);
                recoveredItem.changeOriginRight(itemOriginRight);

                // recover gc item level and its origin level base
                if (recoveredItem.getGc())
                    recoveredItem.setLevel();

                // recover gc item references status
                if (itemOriginLeft != null && itemOriginLeft.level == recoveredItem.level
                        && itemOriginLeft.getGc())
                    itemOriginLeft.increaseRightRefrencer();

                if (itemOriginRight != null && itemOriginRight.level == recoveredItem.level
                        && itemOriginRight.getGc())
                    itemOriginRight.increaseLeftRefrencer();

                // recover delete group
                if (recoveredItem.isGarbageCollectable())
                    this.setDeleted(recoveredItem);
            }
            latestCounter += deleteGroup.gcItems.size();
        }

        for (GCCRDTItem i : recoveredItems) {
            i.setGc(false);
            i.setCompactedRight(false);
        }

        // insert item
        for (CRDTItemSerializable i : newItems)
            tryRemoteInsert(i);

        // flush any P2P inserts previously deferred by compacted brackets
        if (!this.pendingRecoverQueue.isEmpty()) {
            ArrayList<CRDTItemSerializable> toRetry = new ArrayList<>(this.pendingRecoverQueue);
            this.pendingRecoverQueue.clear();
            for (CRDTItemSerializable i : toRetry)
                tryRemoteInsert(i);
        }
    }
}
