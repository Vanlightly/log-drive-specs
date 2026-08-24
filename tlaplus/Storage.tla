----------------------------- MODULE Storage -----------------------------

(*
    There is one backing storage per PRIMITIVE drive.
*)

EXTENDS Const

VARIABLES written
storVars == <<written>>

StorageWrite(addr, d) ==
    /\ addr \notin written[d]
    /\ written' = [written EXCEPT ![d] = @ \union {addr}]

StorageAddrWritten(addr, d) == addr \in written[d]

StorageStutter == UNCHANGED written

StorageInit == 
    written = [d \in DriveIDs |-> {}]

StorageTypeOK ==
    written \in [DriveIDs -> SUBSET Addresses]

=============================================================================