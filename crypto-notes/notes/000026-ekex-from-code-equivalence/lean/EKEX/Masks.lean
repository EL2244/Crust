import EKEX.Masks.Negation
import EKEX.Masks.Origin
import EKEX.Masks.Core.Cases

/-! # What a mask hides

An observer who notices Bob's negation (`Masks.hidesNegation`), or who recognises a relayed code (`Masks.hidesOrigin`), can tell
whether a coordinate of one code corresponds to a coordinate of an equivalent code. So it is enough to bound such coordinate
distinguishers.

A distinguisher may work on few codes only, and an inverter has just one code. We therefore split its advantage into layers
(`Observers.unmatchable_of_layers`), and for each layer we resample the one code into many (`Masks.weak_of_refutes`). That takes extra
guesses. Where we cannot afford them, we go through the shortened code and a second distinguisher (`Masks.smallIfMixed`).

All of this is relative to `Observers.Refutes`, which `EKEX.Inverter` derives from the assumption. -/
