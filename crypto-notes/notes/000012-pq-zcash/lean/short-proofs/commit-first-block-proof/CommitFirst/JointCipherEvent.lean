import CommitFirst.IdealCipherStep
import CommitFirst.ShapeNamedFirst
import RecursiveGate.Ends

/-! One cipher, one bad event over both layouts: a plain union, each bound at all calls. -/
open Finset Classical
set_option autoImplicit false
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD
  TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
namespace CommitFirst
open TowerProofs RecursiveGate RecursiveGate.CipherLift Rows
section
variable {Qy Ent α : Type} (I : Ideal Qy Ent) (R : List Ent → Prop) (ω : I.Ω)
/-- the entries shown, oldest first -/
def ents (A : OP Qy Ent α) : List Ent := (A.calls (I.ans ω)).map (·.2)
noncomputable def halt : OP Qy Ent α → List Ent → OP Qy Ent Unit
  | .ret _, _ => .ret ()
  | .ask q k, C => if R C then .ret () else .ask q fun e => halt (k e) (C ++ [e])
theorem halt_ok (A : OP Qy Ent α) : ∀ C, ((halt R A C).calls (I.ans ω)).length ≤ (A.calls (I.ans ω)).length ∧
    ∀ p, p <+: ents I ω A → R (C ++ p) → R (C ++ ents I ω (halt R A C)) := by
  induction A with
  | ret => exact fun C => ⟨le_rfl, fun p h r => by cases List.prefix_nil.1 h; exact r⟩
  | ask q k ih =>
    intro C
    rw [halt]; split
    · exact ⟨Nat.zero_le _, fun _ _ _ => (List.append_nil C).symm ▸ ‹R C›⟩
    refine ⟨Nat.succ_le_succ (ih _ _).1, fun p h r => ?_⟩
    rcases List.prefix_cons_iff.1 h with rfl | ⟨t, rfl, h'⟩
    · exact absurd (List.append_nil C ▸ r) ‹_›
    · simpa [ents, OP.calls] using (ih _ (C ++ [I.ans ω q])).2 t h' (by simpa using r)
theorem ever (P : Finset Ent → Prop) (A : OP Qy Ent α) : ∀ D, P (D ∪ (ents I ω A).toFinset) → I.Ever P ω A D := by
  induction A with
  | ret => exact fun D h => by simpa [ents, OP.calls, Ideal.Ever] using h
  | ask q k ih => exact fun D h => .inr (ih _ _ (by simpa [ents, OP.calls] using h))
end
theorem joint {g : Gt} (t : g.ok = true) {Q : ℕ} {β : ℚ} (hβ : Q ^ 2 / 2 ^ 258 ≤ β) (E : ByteVerifier.Hs → Prop) (rf : ∀ B : ByteVerifier.OP Unit, B.Dep Q →
      UniformProbability.Pr (fun G => ¬ E (B.trace G)) ≤ β) {α : Type} (A : OP _ _ α)
    (a : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ∃ C, C <+: ents bun.ideal ω A ∧ ¬ (g.Good C.toFinset ∧ E (C.filterMap tv))) ≤
      BlakeCipher.ρ * (Q / 2 ^ 131 + (2053 + 33 * g.R.ids.toFinset.card) * Q ^ 2 / 2 ^ 256) +
      (1 + 1 / 2 ^ 235) * (β + Q / 2 ^ 202) := by
  have h := fun ω => halt_ok bun.ideal (fun C => ¬ (g.Good C.toFinset ∧ E (C.filterMap tv))) ω A []
  have b := fun ω => (h ω).1.trans (a ω)
  rw [← Ideal.PrC_empty]
  refine (bun.ideal.PrC_mono fun ω _ ⟨C, p, n⟩ => ?_).trans ((bun.ideal.PrC_or ..).trans
    (add_le_add (Gt.good t Q _ _ b) (to_ic hβ (¬ E ·) rf _ b)))
  refine (not_and_or.1 ((h ω).2 C p n)).imp (fun x => ever _ _ _ _ _ (by rw [empty_union]; convert x; rfl)) fun x => ?_
  rwa [List.nil_append, ents, List.filterMap_map] at x
variable [Fact (ByteVerifier.cOk = true)] (g : Gt) (lane : ℕ) (Adm : TerminalVerifier.D4 → Prop) (img : TerminalVerifier.D4 → ByteVerifier.Img)
  (Wit : TerminalVerifier.D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop)
/-- the list C of entries is good for the recursive design's proofs and folds and for the checker -/
def Both (C : List (In × ChildLayoutSteps.Cell)) : Prop := g.Good C.toFinset ∧ ByteVerifier.GoodF lane Adm img Wit (C.filterMap tv)
variable {g lane Adm img Wit} (t : g.ok = true) {lam : ℕ} (H : ∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧
  lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (LayoutChecks.cnOf (img c).l) v x → Wit c x v)
include t H
/-- **The joint event**: any Q, both directions, at every moment -/
theorem joint_rare {α : Type} {Q : ℕ} (A : OP _ _ α) (a : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ∃ C, C <+: ents bun.ideal ω A ∧ ¬ Both g lane Adm img Wit C) ≤
      BlakeCipher.ρ * (Q / 2 ^ 131 + (2053 + 33 * g.R.ids.toFinset.card) * Q ^ 2 / 2 ^ 256) +
      (1 + 1 / 2 ^ 235) * (Q * (1 / 2 ^ lam + 1 / 2 ^ 202) + 4 * Q ^ 2 / 2 ^ 256) :=
  (joint t (sq_le _ _ (by linarith [Nat.cast_nonneg (α := ℚ) Q])) _ (ByteVerifier.goodF_rom H) A a).trans_eq (by push_cast; ring)
omit t H in
/-- the same with the naming table and stable names; N is a function of the shape, fixed before menu, dumps, cipher and program -/
theorem joint_named : ∃ N : ∀ s, ByteVerifier.Early ByteVerifier.E s → ByteVerifier.Arr s, ∀ (g : Gt) lane lam Adm (img : TerminalVerifier.D4 → ByteVerifier.Img) Wit, g.ok = true → (∀ c, Adm c → (img c).Ok ∧
    (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (LayoutChecks.cnOf (img c).l) v x → Wit c x v) →
    ∀ (α : Type) (Q : ℕ) (A : OP _ _ α), (∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) →
    bun.ideal.Pr (fun ω => ∃ C, C <+: ents bun.ideal ω A ∧
      ¬ (g.Good C.toFinset ∧ ByteVerifier.GoodT lane Adm img Wit (fun c e => (img c).read (N _ e)) (C.filterMap tv))) ≤
      BlakeCipher.ρ * (Q / 2 ^ 131 + (2053 + 33 * g.R.ids.toFinset.card) * Q ^ 2 / 2 ^ 256) +
      (1 + 1 / 2 ^ 235) * (Q * (1 / 2 ^ lam + 1 / 2 ^ 202) + Q * (2 * Q + 1) / 2 ^ 256) :=
  ByteVerifier.goodA_rom.imp fun _ h _ _ _ _ _ _ t H _ Q A a => (joint t (sq_le _ _ (by linarith [Nat.cast_nonneg (α := ℚ) Q])) _
    (h _ _ _ _ _ H _ Q) A a).trans_eq (by push_cast; ring)
end CommitFirst
#print axioms CommitFirst.joint_rare
#print axioms CommitFirst.joint_named
