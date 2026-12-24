import PrunedLedger.RecordInvariant
/-! What one paired move must keep -/
namespace PrunedLedger
open Hide
variable {U : Nat} (P : Params) (S : Scheme Nat) (rs : List Nat) (ω : K Tag Nat → Nat) (N : Nat)
def cmW (x : Note Nat) : T := ((x.map Tm.w).tri .h).cm .h
def Pre (R : Rec U) (B : Box) (pl : Nat → Nat → Nat) (cm : Note Nat → Nat) (m : Pair U) (σ : Hid (Hon U T) (Id U)) : Prop :=
  Inv P (envT S rs) ω R B pl σ ∧ (∀ t, ∀ a ∈ R.names t m, ∀ x, R.plain t a = some x →
    cm x ∈ σ.ans ∧ ∀ n, σ.Fix ω (tm P (envT S rs)) n → n (cmW x) = .w (cm x)) ∧
  ∀ n, σ.Fix ω (tm P (envT S rs)) n → ∀ r ∈ R.pending_form m, Sem P (envT S rs) σ n r
def Step (m : Pair U) : Prop := ∀ (R : Rec U) B pl cm sh o (K : Bool → Reply → Hon U T → Box → Play Tag),
  RecOk P R sh o → (∀ t, ∀ a ∈ R.names t m, (R.note t a).isSome) →
  R.verdict P false cm m = R.verdict P true cm m → R.Fair P B cm m →
  (∀ r B' sh' o' pl', RecOk P (R.after m r) sh' o' → Sim N ω (tm P (envT S rs)) sh' o'
    (fun s h => K s r h B') (Inv P (envT S rs) ω (R.after m r) B' pl')) →
  Sim N ω (tm P (envT S rs)) sh o
    (fun s h => moveT P S rs h B (m.move s) fun r => K s r.1 r.2.1 r.2.2) (Pre P S rs ω R B pl cm m)
end PrunedLedger
