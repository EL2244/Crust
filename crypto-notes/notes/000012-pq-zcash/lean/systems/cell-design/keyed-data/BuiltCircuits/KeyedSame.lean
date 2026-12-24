import BuiltCircuits.Data.KeyedCell30
import BuiltCircuits.Data.KeyedCell36
import BuiltCircuits.Data.KeyedClearing
import CheckRun.Stored
/-! KeyedSame DIR: compares the circuits in Data with the exported files in DIR. -/
open KernelRun
def main (a : List String) : IO UInt32 := compareAll a.head! [stored% KeyedCell30 KeyedCell30.order, stored% KeyedCell36 KeyedCell36.order, stored% KeyedClearing KeyedClearing.order]
