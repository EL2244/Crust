import TowerProofs.LeafTheoremHalfWeight
/-! The first step in plain words: one uniform permutation P, an attacker that asks P and its inverse. The space does not depend on the leaf, so bounds for several leaf formats add. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.SliceQuantum
open FamilyFormats Leaf
abbrev Pm := Equiv.Perm FamilyFormats.St
/-- the pair (x, P x) that answers a forward or a backward query -/
def pair (P : Pm) : FamilyFormats.St ⊕ FamilyFormats.St → FamilyFormats.St × FamilyFormats.St | .inl x => (x, P x) | .inr y => (P⁻¹ y, y)
/-- probability of E over the permutations that satisfy C -/
noncomputable def PrP (C E : Pm → Prop) : ℝ := (#{P | C P ∧ E P} : ℝ) / #{P | C P}
theorem PrP_or (C E F) : PrP C (fun P => E P ∨ F P) ≤ PrP C E + PrP C F := by
  rw [PrP, PrP, PrP, ← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card fun P m => ?_).trans (card_union_le _ _))) (by positivity)
  simp only [mem_union, mf, mem_univ, true_and] at m ⊢; exact and_or_left.mp m
theorem marg {K V : Type} [Fintype K] {_ : Fintype V} {_ : Fintype (Option K → V)} (F : V → Prop) {_ : DecidablePred F} {_ : DecidablePred fun ω : Option K → V => F (ω none)} :
    #{ω : Option K → V | F (ω none)} = #{P | F P} * Fintype.card (K → V) := by
  rw [← card_univ, ← card_product]; exact card_equiv Equiv.piOptionEquivProd fun ω => by simp
variable {l : Lf} {β : Type} (A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.St) β)
/-- the pairs that A has seen -/
def seen (P : Pm) (g : FamilyFormats.St × FamilyFormats.St) : Prop := ∃ c ∈ A.calls (pair P), c.2 = g
variable (l) in
noncomputable def lift : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.St) β → OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell l.κ) β
  | .ret a => .ret a
  | .ask q k => .ask q fun e => lift (k (epsilon fun g => Shows l.κ e g ∧ (q = .inl g.1 ∨ q = .inr g.2)))
theorem lift_ok (ω : l.I1.Ω) : ((lift l A).calls (l.I1.ans ω)).length = (A.calls (pair (ω none))).length ∧ ∀ D g, seen A (ω none) g → prim l.κ (· ∈ l.I1.log ω (lift l A) D) g := by
  induction A with
  | ret => exact ⟨rfl, nofun⟩
  | ask q k ih =>
    have s : Shows l.κ (l.I1.ans ω q) (pair (ω none) q) ∧ (q = .inl (pair (ω none) q).1 ∨ q = .inr (pair (ω none) q).2) := by
      cases q; exacts [⟨showsIdeal _ _ _ ω _, .inl rfl⟩, ⟨⟨rfl, (cell_own _ Lf.hK ω _).trans (Equiv.apply_symm_apply ..)⟩, .inr rfl⟩]
    have e : (epsilon fun g => Shows l.κ (l.I1.ans ω q) g ∧ (q = .inl g.1 ∨ q = .inr g.2)) = pair (ω none) q := by
      have := epsilon_spec (p := fun g => Shows l.κ (l.I1.ans ω q) g ∧ (q = .inl g.1 ∨ q = .inr g.2)) ⟨_, s⟩
      generalize epsilon (α := FamilyFormats.St × FamilyFormats.St) _ = g at this
      have y : g.2 = ω none g.1 := prim1 _ Lf.hK _ (B := (· = l.I1.ans ω q)) (by rintro _ rfl; rfl) ⟨_, rfl, this.1⟩
      obtain rfl | rfl := this.2; exacts [Prod.ext rfl y, Prod.ext ((Equiv.eq_symm_apply _).2 y.symm) rfl]
    refine ⟨by simp only [lift, OP.calls, e, List.length_cons, (ih _).1], fun D g ⟨c, m, x⟩ => ?_⟩
    obtain rfl | m := List.mem_cons.1 m
    · exact ⟨_, l.I1.calls_log ω (lift l (.ask q k)) D _ (.head _), x ▸ s.1⟩
    · simp only [lift, Ideal.log, e]; exact (ih _).2 _ g ⟨c, m, x⟩
variable (h : l.Ok) (Z : Finset FamilyFormats.St)
/-- w is decoded from the log of the set-up calls Z and of A under P (the model's other coins fixed in some way) -/
def DecP (P : Pm) (w : ℕ → TowerField.K) : Prop := ∃ ω : l.I1.Ω, ω none = P ∧ Lf.Dec h (Lf.log Z (lift l A) ω) w
def KnowP (P : Pm) : Prop := ∀ y ln, l.Row (seen A P) y ln → ∃ w, DecP A h Z P w ∧ l.Cell y w
/-- The first step. P uniform among the permutations equal to g on Z; A makes Q calls. -/
theorem step0P (hZ : ∀ z ∈ Z, kind l.κ z = 0 ∨ 4 < kind l.κ z) (g : FamilyFormats.St → FamilyFormats.St) {Q : ℕ} (q0 : #Z + Q ≤ 2 ^ 130) (hQ : ∀ P, (A.calls (pair P)).length ≤ Q) :
    PrP (fun P => ∀ z ∈ Z, P z = g z) (fun P => ¬ KnowP A h Z P) ≤ BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (#Z + Q) := by
  refine le_trans (le_of_eq ?_) ((l.I1.PrG_mono (E := fun ω => ¬ KnowP A h Z (ω none)) fun ω => mt fun k y ln r => (k y ln ⟨r.1, fun c u => (lift_ok A ω).2 _ _ (r.2 c u)⟩).imp fun w x => ⟨⟨ω, rfl, x.1⟩, x.2⟩).trans
    (Lf.step0S h Z hZ g q0 (lift l A) fun ω => (lift_ok A ω).1 ▸ hQ _))
  rw [Ideal.PrG, marg fun P : Pm => ∀ z ∈ Z, P z = g z, marg fun P : Pm => (∀ z ∈ Z, P z = g z) ∧ ¬ KnowP A h Z P, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), PrP]
/-- on bytes -/
theorem KnowP.bytes {P} (n : KnowP A h Z P) {R} (e : l.KP = R.P) {b} (r : (KeccakPrograms.ByteWires.check R b).Runs (KeccakPrograms.ByteWires.onL (seen A P)) true) : ∃ w, DecP A h Z P w ∧ l.Cell (itemB b) w :=
  have ⟨_, x⟩ := row_of e r; n _ _ x
#print axioms step0P
end TowerProofs.SliceQuantum
