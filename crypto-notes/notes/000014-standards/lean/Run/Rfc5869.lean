import Run.Rfc2104
import Standards.Rfc5869.Requirements

namespace Run.Rfc5869
open Standards Standards.Rfc5869 Rfc2104

def extract (H : Hash) : List Value → Option Bytes
  | [.bytes salt, .bytes IKM] => if h : _ then some (HKDF_Extract H salt IKM h) else none
  | [.bytes IKM] => if h : _ then some (HKDF_Extract H (IKM := IKM) (h := h)) else none
  | _ => none

def expand (H : Hash) (PRK info : Bytes) (L : Nat) : Option Bytes :=
  if h : _ ∧ _ then some (HKDF_Expand H PRK info L h.1 h.2) else none

/-- Whether each `OKM` is the output for the `info` before it. -/
def accepts (H : Hash) (PRK : Bytes) : List Value → Option Bool
  | [] => some true
  | .bytes info :: .bytes OKM :: rest => do some (expand H PRK info OKM.length = some OKM && (← accepts H PRK rest))
  | _ => none

instance (H s) : Decidable (RecommendedSaltLength H s) := by unfold RecommendedSaltLength; infer_instance
instance (o s) : Decidable (RecommendedSalt o s) := by unfold RecommendedSalt; infer_instance
instance (d e x) : Decidable (RecommendedSteps d e x) := by unfold RecommendedSteps; infer_instance

def ops : List Op :=
  family "HKDF-Extract" (fun H args => some [(extract H args).elim .fail .bytes]) ++
  family "HKDF-Expand" (fun H => fun
    | [.bytes PRK, .bytes info, .int (.ofNat L)] => some [(expand H PRK info L).elim .fail .bytes]
    | _ => none) ++
  family "HKDF-T" (fun H => fun
    | [.bytes PRK, .bytes info, .int (.ofNat n)] =>
      if h : _ ∧ _ then some ((T H PRK info h.1 n h.2).toList.map fun x => .bytes x.toList) else some [.fail]
    | _ => none) ++
  family "HKDF" (fun H => fun
    | [.bytes salt, .bytes IKM, .bytes info, .int (.ofNat L)] => do
      some [(expand H (← extract H [.bytes salt, .bytes IKM]) info L).elim .fail .bytes]
    | .bytes salt :: .bytes IKM :: outputs => do
      some [if ← accepts H (← extract H [.bytes salt, .bytes IKM]) outputs then .int 1 else .fail]
    | _ => none) ++
  family "HKDF-both" (fun H => fun
    | [.bytes salt, .bytes IKM, .bytes info, .int (.ofNat L)] =>
      if h : _ ∧ _ then some [.bytes (HKDF H salt IKM info L h.1 h.2)] else some [.fail]
    | [.bytes IKM, .int (.ofNat L)] =>
      if h : _ ∧ _ then some [.bytes (HKDF H (IKM := IKM) (L := L) (hL := h.1) (h := h.2))] else some [.fail]
    | _ => none) ++
  family "RecommendedSaltLength" (fun H => fun
    | [.bytes salt] => some [.bits [RecommendedSaltLength H salt]]
    | _ => none) ++
  [("RecommendedSalt", fun
    | [.bits [o]] => some [.bits [RecommendedSalt o none]]
    | [.bits [o], .bytes salt] => some [.bits [RecommendedSalt o (some salt)]]
    | _ => none),
  ("RecommendedSteps", fun | [.bits [d, e, x]] => some [.bits [RecommendedSteps d e x]] | _ => none)]

end Run.Rfc5869
