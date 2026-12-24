import BuiltCircuits.Data.Sealed15
import BuiltCircuits.Data.Sealed24
import BuiltCircuits.Data.Standard15
import BuiltCircuits.Data.Standard24
import BuiltCircuits.Data.Signature
import BuiltCircuits.Data.Cell48
import BuiltCircuits.Data.Cell57
import BuiltCircuits.Data.Au0
import BuiltCircuits.Data.A4
import BuiltCircuits.Data.A8
import BuiltCircuits.Data.A16
import BuiltCircuits.Data.Clearing
import CheckRun.Stored
/-! Same DIR: compares the circuits in Data with the exported files in DIR. -/
open KernelRun
def main (a : List String) : IO UInt32 := compareAll a.head! [stored% Sealed15 none, stored% Sealed24 none, stored% Standard15 none, stored% Standard24 none,
  stored% Signature Signature.order, stored% Cell48 Cell48.order, stored% Cell57 Cell57.order, stored% Au0 Au0.order, stored% A4 A4.order,
  stored% A8 A8.order, stored% A16 A16.order, stored% Clearing Clearing.order]
