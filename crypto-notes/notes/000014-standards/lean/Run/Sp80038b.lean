import Run.Sp80038a
import Standards.Sp80038b
import Standards.Sp80038b.Requirements

/-! The cipher is given as in Run/Sp80038a.lean. -/
namespace Run.Sp80038b
open Standards Standards.Sp80038a Standards.Sp80038b Run.Modes Run.Sp80038a

instance (b : Nat) : Decidable (BlockSize b) := decidable_of_iff _ ⟨BlockSize.mk, fun h => h.mem⟩
instance (a Tlen) : Decidable (PermittedLength a Tlen) := by unfold PermittedLength; infer_instance
instance (x) : Decidable (PermittedMacLengths x) := by unfold PermittedMacLengths; infer_instance
instance (r Tlen) : Decidable (RecommendedLength r Tlen) := by unfold RecommendedLength; infer_instance
instance (Tlen m r h) : Decidable (SufficientLength Tlen m r h) := by unfold SufficientLength; infer_instance
instance (m n) : Decidable (RecommendedInvalids m n) := by unfold RecommendedInvalids; infer_instance
instance (b) [BlockSize b] (n) : Decidable (RecommendedMessages b n) := by unfold RecommendedMessages; infer_instance
instance (b) [BlockSize b] (x) : Decidable (RecommendedBlocks b x) := by unfold RecommendedBlocks; infer_instance

def withCipher (name : String)
    (f : {b : Nat} → [BlockSize b] → (Block b → Block b) → List Value → Option (List Value)) : Op :=
  (name, fun args => do
    let (c, rest) ← cipher args
    if _ : BlockSize c.b then f c.forward rest else none)

def ops : List Op := Basic.ops ++ Modes.ops ++ [
  ("cmac-shift", fun | [.bits X] => do some [.bits (shiftLeft (← vector? len(X) X))] | _ => none),
  ("cmac-R", fun
    | [.int (.ofNat b)] => if _ : BlockSize b then do some [← like (.bytes []) (R b)] else some [.fail]
    | _ => none),
  withCipher "SUBK" fun CIPH_K _ => do
    let (K1, K2) := SUBK CIPH_K
    some [← like (.bytes []) K1, ← like (.bytes []) K2],
  withCipher "CMAC" fun CIPH_K => fun
    | [M, .int (.ofNat Tlen)] => do
      if h : _ then some [← like M (CMAC CIPH_K (← bits M) Tlen h)] else some [.fail]
    | _ => none,
  withCipher "VER" fun CIPH_K => fun
    | [.int (.ofNat Tlen), M, T'] => do
      if h : _ then some [.bits [VER CIPH_K Tlen (← bits M) (← bits T') h]] else some [.fail]
    | _ => none,
  ("cmac-PermittedLength", fun
    | [.int (.ofNat Tlen)] => some [.bits [PermittedLength false Tlen, PermittedLength true Tlen]]
    | _ => none),
  ("cmac-RecommendedLength", fun
    | [.int (.ofNat Tlen)] => some [.bits [RecommendedLength false Tlen, RecommendedLength true Tlen]]
    | _ => none),
  ("cmac-lengths", fun x => do some [.bits [PermittedMacLengths (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  -- The risk is a numerator and a denominator.
  ("SufficientLength", fun
    | [.int (.ofNat Tlen), .int (.ofNat MaxInvalids), .int p, .int q] =>
      if h : _ then some [.bits [SufficientLength Tlen MaxInvalids (p / q) h]] else some [.fail]
    | _ => none),
  ("messageSpan", fun
    | [.int (.ofNat b)] => if _ : BlockSize b then some [.int (messageSpan b)] else some [.fail]
    | _ => none),
  ("cmac-invalids", fun | [.int (.ofNat m), .int (.ofNat n)] => some [.bits [RecommendedInvalids m n]] | _ => none),
  ("cmac-messages", fun
    | [.int (.ofNat b), .int (.ofNat n)] => if _ : BlockSize b then some [.bits [RecommendedMessages b n]] else none
    | _ => none),
  ("cmac-blocks", fun
    | .int (.ofNat b) :: x => do
      let x ← x.mapM fun | .int (.ofNat n) => some n | _ => none
      if _ : BlockSize b then some [.bits [RecommendedBlocks b x]] else none
    | _ => none)]

end Run.Sp80038b
