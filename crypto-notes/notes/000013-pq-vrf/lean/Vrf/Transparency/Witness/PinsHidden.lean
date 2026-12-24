import Vrf.Transparency.Witness.Hidden
/-! # Pins of Theorem 4 -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating Toy Vrf.Math
/-- With a fixed `first` and `hidden`, `chance` is that of the run in Theorem 4. -/
theorem chance_run {X Key S F Sh C Sd : Type} [Field F] [AddCommGroup Sh] {N : ℕ} [NeZero N] [Inhabited C] (c : Cipher Key F Sh)
    (H : Hash X S F C Sd) (γ) (k : Fin N → Key) (s : Fin N → S) (masks first hidden b A) :
    chance c H γ k s masks (fun _ => first) (fun _ => hidden) b A = (Env.fixed (fixedBack c H γ k s masks)).Pr
      (sealed c (run c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b A)) := by
  rw [chance, fixed_pr, fixed_pr, fixed_sealed, fixed_sealed]; rfl
namespace Small
/-- Privacy returns. Before generation 1 a hidden name is looked up and the key is stolen, and names may not differ. After the
rotation a request with two different hidden names is served, and a hidden name is not looked up. -/
def returns {P : Type} : Att P Prop := do
  let some _ ← call (Call.put true 1 1 1 0) | pure False
  let .none ← call (Call.put true 2 3 5 0) | pure False
  let some (.present .., some _) ← call (Call.lookup 1) | pure False
  let some _ ← call (Call.steal 0) | pure False
  let some _ ← call (Call.rotate 1) | pure False
  let some _ ← call (Call.put true 2 3 5 2) | pure False
  let l ← call (Call.lookup 1)
  pure (l = none)
/-- An audit takes its rows in the attacker's order, with repeats. -/
def ordered : Att (Says Bool F8 F8) Prop := do
  let some a ← call (Call.put true 1 1 1 0) | pure False
  let some a' ← call (Call.put true 2 2 5 0) | pure False
  let some (_, some (.anchors _ l)) ← call (Call.audit [a'.1, a.1, a'.1]) | pure False
  pure (l.map (·.y) = [a'.1, a.1, a'.1])
def Serves : Prop := ∀ b, play true (fun _ => 1) (fun _ _ => True) b returns = 1 ∧ play true (fun _ => 0) (fun _ _ => True) b ordered = 1
theorem serves : Serves := fun b => by
  constructor <;> unfold play <;> refine (chance_eq True ?_).trans (if_pos trivial) <;>
    refine .ask (gives_join 1 (ite_self _) (by simp [Refused]) rfl (by simp)) ?_
  · refine .ask (r := (none, _)) (by rw [server_put, if_pos (by simp [Refused, joined]; decide)]; rfl) ?_
    refine .ask (gives_lookup (by simp [joined]) _ (by simp [joined]; rfl)) ?_
    refine .ask (gives_steal (by simp [joined])) ?_
    refine .ask (gives_rotate ⟨by simp [joined], Nat.one_lt_two⟩ (by simp [Clash, joined]; decide +kernel)) ?_
    refine .ask (gives_join _ rfl (by simp [Refused, turnOf, joined]; decide) (by cases b <;> simp [turnOf, joined] <;> decide)
      (by cases b <;> simp [turnOf, joined] <;> decide +kernel)) ?_
    exact .ask (no_lookup (by simp [turnOf, joined])) (.ret (by simp))
  · refine .ask (gives_join 2 (ite_self _) (by simp [Refused, joined]; decide) (by simp [joined]; decide) (by simp [joined]; decide +kernel)) ?_
    refine .ask (gives_audit (by simp [joined])) (.ret (iff_true_intro ?_))
    have : labelOf c H₀ ![1, 3] ![false, true] 0 1 ≠ labelOf c H₀ ![1, 3] ![false, true] 0 2 := by decide +kernel
    simp [joined, made, Item.anchorRow, this]
end Small
end Vrf.Transparency.Anchored
