----------------------------- MODULE Const -----------------------------

EXTENDS Integers, FiniteSets, FiniteSetsExt, TLC

\* State-size constants   
CONSTANTS WindowSize,    \* The inflight window size (K)
          Drives,        \* Set this, in the cfg, to one of the drive configurations at the bottom
          Instances,     \* The app instances
          NumAddresses   \* Number of writable addresses (0..NumAddresses-1)

CONSTANT UseUnionMaxStripes,
         UseAlg3LiteralQuorumN

\* Model values
CONSTANTS CT_IDLE, CT_INPROG, CT_DONE,
          WT_IDLE, WT_CHILD, WT_SCANNING, WT_REPAIR, WT_DONE,
          SLOT_FREE, SLOT_ACQUIRED, SLOT_COMPLETED,
          UNWRITTEN, WRITTEN,
          PRIMITIVE, STRIPED, QUORUM          

ASSUME NumAddresses \in Nat \ {0}
ASSUME WindowSize \in Nat

Addresses == 0..(NumAddresses - 1)
Sentinel == NumAddresses
Tails == 0..Sentinel
DriveIDs == DOMAIN Drives

MaxVal(a, b) == IF a > b THEN a ELSE b
MinVal(a, b) == IF a < b THEN a ELSE b
MaxOrDef(set, def) ==
    IF set = {} THEN def ELSE Max(set)

\* Quorum drive quorum sizes
N(d) == Drives[d].N                 \* Child count
WQ(d) == Drives[d].WQ               \* Write quorum
RQ(d) == Drives[d].N-Drives[d].WQ+1 \* Read quorum
FQ(d) == MaxVal(RQ(d), WQ(d))       \* Recovery quorum (weak tail)

\**************************************************************
\* DRIVE CONFIGURATIONS (set Drives constant to one of these)
\* add new ones...
\**************************************************************

SingletonDrive ==
    [d \in 0..0 |-> [type |-> PRIMITIVE, childDrives |-> <<>>]]

QuorumDriveTree ==
    [id \in 0..3 |->
        IF id = 0 THEN
            [type |-> QUORUM, childDrives |-> {1, 2, 3}, N |-> 3, WQ |-> 2]
        ELSE 
            [type |-> PRIMITIVE, childDrives |-> {}]]
            
StripedDriveTree ==
    [id \in 0..3 |->
        IF id = 0 THEN
            [type |-> STRIPED, childDrives |-> {1, 2, 3}]
        ELSE 
            [type |-> PRIMITIVE, childDrives |-> {}]]            
            
NestedStripedDriveTree ==
    [id \in 0..6 |->
        CASE id = 0 ->
            [type |-> STRIPED, childDrives |-> {1, 2}]
          [] id = 1 -> 
            [type |-> STRIPED, childDrives |-> {3, 4}]
          [] id = 2 -> 
            [type |-> STRIPED, childDrives |-> {5, 6}]
          [] OTHER -> 
            [type |-> PRIMITIVE, childDrives |-> {}]]

TwoStripedDriveTree ==
    (0 :> [type |-> STRIPED, childDrives |-> {1, 2}]) @@
    [d \in 1..2 |-> [type |-> PRIMITIVE, childDrives |-> {}]]

QuorumOverStrippedDriveTree ==
    (0 :> [type |-> QUORUM,  childDrives |-> {1, 2, 3}, N |-> 3, WQ |-> 2]) @@
    (1 :> [type |-> STRIPED, childDrives |-> {4, 5}])    @@
    (2 :> [type |-> STRIPED, childDrives |-> {6, 7}])    @@
    (3 :> [type |-> STRIPED, childDrives |-> {8, 9}])    @@
    [d \in 4..9 |-> [type |-> PRIMITIVE, childDrives |-> {}]]

=============================================================================