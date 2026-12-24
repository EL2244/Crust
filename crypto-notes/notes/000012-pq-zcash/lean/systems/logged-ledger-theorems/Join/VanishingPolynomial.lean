import Join.LaidSystem
import Join.CantorBasis
/-! The coins of round 1, the vanishing polynomial and the basis of Q on the points om, and existence of the points. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
section draw
variable {B L S A : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype S] [AddCommGroup A] [Fintype A]
  (tag : B →+ A) (c : S → A) (sec : A → B) (hs : ∀ a, tag (sec a) = a) (ω : L) (hω : Algebra.trace B L ω = 1)
/-- r = r' + g ω, g the symbol with tag c - tag (Tr r'). -/
noncomputable def adj (r : S → L) (σ : S) : cls L tag (c σ) :=
  ⟨r σ + sec (c σ - tag (Algebra.trace B L (r σ))) • ω, by simp [cls, hω, hs]⟩
theorem adj_unif (Ev : (∀ σ, cls L tag (c σ)) → Prop) : ClaimLayer.Pr (fun r => Ev (adj tag c sec hs ω hω r)) = ClaimLayer.Pr Ev := by
  have k : ∀ (a : A) σ (r : cls L tag (c σ)), tag (Algebra.trace B L (r.1 - sec (c σ - a) • ω)) = a := fun a σ r => by
    simp [hω, hs, (mem_filter.1 r.2).2]
  let e : (S → L) ≃ (S → A) × ∀ σ, cls L tag (c σ) :=
    ⟨fun r => (fun σ => tag (Algebra.trace B L (r σ)), adj tag c sec hs ω hω r), fun z σ => (z.2 σ).1 - sec (c σ - z.1 σ) • ω,
      fun r => funext fun σ => add_sub_cancel_right _ _,
      fun z => Prod.ext (funext fun σ => k _ _ _) (funext fun σ => Subtype.ext (by simp only [adj, k, sub_add_cancel]))⟩
  refine (ClaimLayer.Pr_equiv e fun z => Ev z.2).trans ?_
  rw [ClaimLayer.Pr_prod]
  show (∑ _a : S → A, ClaimLayer.Pr Ev) / _ = _
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
/-- Raw words for Γ and r' give uniform coins (Γ, r). -/
theorem coins1_unif {G : Type} [Fintype G] (Ev : G × (∀ σ, cls L tag (c σ)) → Prop) :
    ClaimLayer.Pr (fun z : G × (S → L) => Ev (z.1, adj tag c sec hs ω hω z.2)) = ClaimLayer.Pr Ev := by
  rw [ClaimLayer.Pr_prod, ClaimLayer.Pr_prod]
  exact congrArg (· / _) (sum_congr rfl fun g _ => adj_unif tag c sec hs ω hω fun r => Ev (g, r))
end draw

section cantor
variable {B : Type} [Field B]
/-- The symbols of Q weigh N_g U_b(W_ka): a spanning family. -/
theorem spans_Q {κ : Type} [Fintype κ] (v : κ ↪ B) (ka : ℕ) : Spans (fun z : κ × Fin (2 ^ ka) =>
    nov B z.2 * (Lagrange.basis univ v z.1).comp (nov B (2 ^ ka))) (2 ^ ka * Fintype.card κ) :=
  spans_prod (spans_graded (fun g : Fin (2 ^ ka) => nov B g) fun g => by
    rw [degree_eq_natDegree (nov_monic _).1.ne_zero, (nov_monic _).2]) (spans_lagrange v) (nov_monic _).1 (nov_monic _).2
theorem W_eval (i : ℕ) (x : B) : (nov B (2 ^ i)).eval x = (fun y => y ^ 2 + y)^[i] x := by
  induction i generalizing x with
  | zero => rw [nov_eq, nov]; simp
  | succ i ih => rw [nov_eq, show 2 ^ (i + 1) % 2 = 0 by omega, show 2 ^ (i + 1) / 2 = 2 ^ i by omega]; simp [ih]
variable [CharP B 2]
theorem Cantor.W {om : ℕ → B} {n : ℕ} (h : Cantor om n) (i : ℕ) {p : ℕ} (hp : p < n) :
    (nov B (2 ^ i)).eval (om p) = om (p / 2 ^ i) := by
  rw [W_eval]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, h.half ((Nat.div_le_self _ _).trans_lt hp), Nat.div_div_eq_div_mul, pow_succ]
/-- om p, the sum of be_i over the bits of p, for a chain be_0 = 1, be_(i+1)² + be_(i+1) = be_i. -/
theorem cantor_of_chain {be : ℕ → B} {n : ℕ} (b0 : be 0 = 1) (bs : ∀ i < n, be (i + 1) ^ 2 + be (i + 1) = be i) :
    Cantor (fun p => (p.bitIndices.map be).sum) (2 ^ (n + 1)) := by
  have : ∀ l : List ℕ, (∀ i ∈ l, i < n) → (l.map fun i => be (i + 1)).sum ^ 2 + (l.map fun i => be (i + 1)).sum = (l.map be).sum :=
    fun l h => by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, CharTwo.add_sq, ← bs a (h a (by simp)), ← ih fun i hi => h i (by simp [hi])]
        ring
  refine ⟨by simp, fun p hp => ⟨by rw [add_comm _ (1 : B)]; simp [b0], ?_⟩⟩
  simpa [Function.comp_def] using this _ fun i hi =>
    (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.two_pow_le_of_mem_bitIndices hi).trans_lt (by omega : p < 2 ^ n))
theorem iter_pow (j : ℕ) (x : B) : (fun y => y ^ 2 + y)^[2 ^ j] x = x ^ 2 ^ 2 ^ j + x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ 2 j, mul_two, Function.iterate_add_apply, ih, ih, add_pow_char_pow, ← pow_mul, ← pow_add, add_assoc,
      ← add_assoc (x ^ 2 ^ 2 ^ j), CharTwo.add_self_eq_zero (x ^ 2 ^ 2 ^ j), zero_add]
/-- A field of 2^16 elements has such a chain of length 16, so 2^16 points. -/
theorem exists_cantor [Fintype B] (hB : Fintype.card B = 2 ^ 16) : ∃ om : ℕ → B, Cantor om (2 ^ 16) := by
  obtain ⟨z, hz⟩ : ∃ z, (fun y : B => y ^ 2 + y)^[15] z ≠ 0 := by_contra fun n =>
    (nov_monic (B := B) (2 ^ 15)).1.ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
      (fun z => (W_eval 15 z).trans (by_contra fun h => n ⟨z, h⟩)) (by rw [(nov_monic _).2, hB]; norm_num))
  have e := iter_pow 4 z
  rw [show 2 ^ 2 ^ 4 = Fintype.card B from hB.symm, FiniteField.pow_card, CharTwo.add_self_eq_zero,
    show 2 ^ 4 = 15 + 1 from rfl, Function.iterate_succ_apply'] at e
  refine ⟨_, cantor_of_chain (be := fun i => (fun y : B => y ^ 2 + y)^[15 - i] z) (n := 15) (mul_left_cancel₀ hz ?_)
    fun i hi => by rw [show 15 - i = 15 - (i + 1) + 1 by omega, Function.iterate_succ_apply']⟩
  rw [Nat.sub_zero, mul_one, ← sq]
  exact CharTwo.add_eq_zero.1 e
end cantor
end LoggedLedger.ApprovalProof
