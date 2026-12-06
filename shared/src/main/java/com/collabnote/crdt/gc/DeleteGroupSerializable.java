package com.collabnote.crdt.gc;

import java.io.Serializable;
import java.util.List;

import com.collabnote.crdt.CRDTID;
import com.collabnote.crdt.CRDTItemSerializable;

public class DeleteGroupSerializable implements Serializable {
    public CRDTItemSerializable leftDeleteGroup;
    public CRDTItemSerializable rightDeleteGroup;
    public List<CRDTItemSerializable> gcItems;
    public List<CRDTID> expectedInteriorIds;

    public DeleteGroupSerializable(CRDTItemSerializable leftDeleteGroup, CRDTItemSerializable rightDeleteGroup,
            List<CRDTItemSerializable> gcItems) {
        this(leftDeleteGroup, rightDeleteGroup, gcItems, null);
    }

    public DeleteGroupSerializable(CRDTItemSerializable leftDeleteGroup, CRDTItemSerializable rightDeleteGroup,
            List<CRDTItemSerializable> gcItems, List<CRDTID> expectedInteriorIds) {
        this.leftDeleteGroup = leftDeleteGroup;
        this.rightDeleteGroup = rightDeleteGroup;
        this.gcItems = gcItems;
        this.expectedInteriorIds = expectedInteriorIds;
    }
}
