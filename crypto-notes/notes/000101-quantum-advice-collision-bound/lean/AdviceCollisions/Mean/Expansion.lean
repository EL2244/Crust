import CollisionMemory.Surroundings.Contraction

/-!
# The expansion of a state in characters (Section 6.1)

A query multiplies the state by the indicator that some position holds some value, and such an indicator is a difference of two
characters. So after `t` queries the state is a sum of at most `(2 |X| |Γ|) ^ t` terms, each of which involves `t` positions.
-/

noncomputable section
namespace AdviceCollisions
open Finset Function Matrix Shared.Quantum CollisionMemory CollisionMemory.Surroundings
variable {X Γ E E' : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Fintype E] [Fintype E'] {t D : ℕ} {C : ℝ}
  {G : (X → Γ) → Ket E}

/-- `G` is a combination of characters that are trivial at all but `t` positions. The lengths of the coefficients add up to at
most `C`. -/
def Expands (t : ℕ) (C : ℝ) (G : (X → Γ) → Ket E) : Prop :=
  ∃ (Term : Type) (_ : Fintype Term) (a : Term → X → Γ) (v : Term → Ket E),
    (∀ i y, (exposed (a i) y).card ≤ t) ∧ ∑ i, ‖v i‖₂ ≤ C ∧ ∀ g, G g = ∑ i, character (a i) g • v i

theorem exists_two_thresholds (y : Γ) : ∃ (sign : Bool → ℂ) (z : Bool → Γ),
    (∀ b, ‖sign b‖ ≤ 1) ∧ ∀ x, ∑ b, (if x ≤ z b then 1 else 0) * sign b = if x = y then 1 else 0 := by
  by_cases lowest : ∀ x, y ≤ x
  · exact ⟨fun b => if b then 1 else 0, fun _ => y, by simp, fun x => by simp [le_antisymm_iff, lowest x]⟩
  obtain ⟨x, hx⟩ := not_forall.1 lowest
  obtain ⟨z, mem, greatest⟩ := exists_max_image (univ.filter (· < y)) id ⟨x, by simpa using hx⟩
  have below (x : Γ) : x ≤ z ↔ x < y := ⟨fun h => h.trans_lt (mem_filter.1 mem).2, fun h => greatest x (by simpa using h)⟩
  refine ⟨fun b => if b then 1 else -1, fun b => if b then y else z, by simp, fun x => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · simp [below, h, h.le, h.ne]
  · simp [below, h]
  · simp [below, h.not_ge, h.not_gt, h.ne']

omit [Fintype Γ] in
theorem character_lower (a : X → Γ) (j : X) (z : Γ) (g : X → Γ) :
    character (fun i => if i = j then min (a i) z else a i) g = (if g j ≤ z then 1 else 0) * character a g := by
  have below : (∀ i, g i ≤ if i = j then min (a i) z else a i) ↔ g j ≤ z ∧ ∀ i, g i ≤ a i := by
    refine ⟨fun h => ⟨(h j).trans (by simp), fun i => (h i).trans (by split_ifs <;> simp)⟩, fun h i => ?_⟩
    split_ifs with eq
    exacts [le_min (h.2 i) (eq ▸ h.1), h.2 i]
  by_cases h : g j ≤ z <;> simp only [character, below, h, true_and, false_and, ite_true, ite_false, one_mul, zero_mul]

/-- One query. The operator `Λ j y` acts on the part of the state that asks for `j`, if the answer is `y`. -/
theorem Expands.query (h : Expands t C G) (Λ : X → Γ → Ket E →ₗ[ℂ] Ket E') (shortens : ∀ j y ψ, ‖Λ j y ψ‖₂ ≤ ‖ψ‖₂) :
    Expands (t + 1) (C * (2 * Fintype.card X * Fintype.card Γ)) fun g => ∑ j, Λ j (g j) (G g) := by
  obtain ⟨Term, _, a, v, degree, length, eq⟩ := h
  choose sign z small indicator using exists_two_thresholds (Γ := Γ)
  refine ⟨X × Γ × Bool × Term, inferInstance, fun (j, y, b, i) l => if l = j then min (a i l) (z y b) else a i l,
    fun (j, y, b, i) => sign y b • Λ j y (v i), ?_, ?_, fun g => ?_⟩
  · rintro ⟨j, y, b, i⟩ x
    refine (card_le_card fun l hl => ?_).trans ((card_insert_le j _).trans (Nat.succ_le_succ (degree i x)))
    by_cases same : l = j
    · exact same ▸ mem_insert_self _ _
    · simpa [exposed, same] using hl
  · simp only [Fintype.sum_prod_type]
    calc _ ≤ ∑ _j : X, ∑ _y : Γ, ∑ _b : Bool, C := sum_le_sum fun j _ => sum_le_sum fun y _ => sum_le_sum fun b _ =>
          le_trans (sum_le_sum fun i _ => (norm₂_smul _ _).trans_le
            ((mul_le_of_le_one_left (norm₂_nonneg _) (small y b)).trans (shortens j y _))) length
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
  · simp only [Fintype.sum_prod_type, character_lower]
    refine sum_congr rfl fun j _ => ?_
    calc _ = ∑ y, (∑ b, (if g j ≤ z y b then 1 else 0) * sign y b) • Λ j y (G g) := by
          simp only [indicator, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
      _ = _ := sum_congr rfl fun y _ => Finset.sum_smul.trans <| sum_congr rfl fun b _ => by
          simp only [eq, map_sum, _root_.map_smul, Finset.smul_sum, smul_smul, mul_right_comm _ (sign y b)]

/-- What query number `t` and the step after it do to the part of the state that asks for `j`, if the answer is `y`. -/
def answering (A : Computation X Γ) (t : ℕ) (j : X) (y : Γ) :
    Ket (A.Memory × (Fin (t + 1) → A.Entry)) →ₗ[ℂ] Ket (A.Memory × (Fin (t + 2) → A.Entry)) :=
  LinearMap.pi fun z => (LinearMap.proj (z.1, z.2 (Fin.last _)) : Ket (A.Memory × A.Entry) →ₗ[ℂ] ℂ).comp
    ((A.step t * ((A.query t).O j y * (A.query t).P j)).mulVecLin.comp (LinearMap.funLeft ℂ ℂ fun m => (m, Fin.init z.2)))

omit [DecidableEq X] [Fintype Γ] [LinearOrder Γ] in
theorem answering_apply (A : Computation X Γ) (t : ℕ) (j : X) (y : Γ) (ψ) (z) : answering A t j y ψ z =
    ((A.step t * ((A.query t).O j y * (A.query t).P j)) *ᵥ fun m => ψ (m, Fin.init z.2)) (z.1, z.2 (Fin.last _)) := rfl

variable [Nonempty Γ]

theorem expands_state (A : Computation X Γ) (t : ℕ) : Expands t ((2 * Fintype.card X * Fintype.card Γ) ^ t) (A.state t) := by
  induction t with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => highest, fun _ => A.state 0 highest, by simp [exposed_highest], ?_, fun g => ?_⟩
    · simp only [Fintype.sum_unique, (A.isState_state 0 highest).norm₂_eq, pow_zero, le_refl]
    · rw [Fintype.sum_unique, character, ite_eq_left fun j => le_highest _ j, one_smul]
      rfl
  | succ t ih =>
    have next : A.state (t + 1) = fun g => ∑ j, answering A t j (g j) (A.state t g) := by
      ext g ⟨m, record⟩
      simp only [Computation.state, Query.op, Matrix.mul_sum, Matrix.sum_mulVec, Finset.sum_apply, answering_apply]
    rw [next, pow_succ]
    refine ih.query _ fun j y ψ => ?_
    rw [norm₂_le_norm₂, normSq_eq_sum_snd ψ, normSq, A.sum_succ]
    refine sum_le_sum fun record _ => ?_
    simp only [answering_apply, Fin.init_snoc, Fin.snoc_last, ← Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    exact (((A.step_isIsometry t).mul ((A.query t).isUnitary j y)).normSq_mulVec _).trans_le
      ((single_le_sum (fun i _ => normSq_nonneg ((A.query t).P i *ᵥ _)) (mem_univ j)).trans_eq ((A.query t).sum_normSq _))

theorem expands_of_queryState (state : QueryState t D G) : Expands t ((1 + 2 * Fintype.card X * Fintype.card Γ) ^ t) G := by
  obtain ⟨A, s, U, le, -, isometry, rfl⟩ := state
  obtain ⟨Term, _, a, v, degree, length, eq⟩ := expands_state A s
  have nonneg : (0 : ℝ) ≤ 2 * Fintype.card X * Fintype.card Γ := by exact_mod_cast Nat.zero_le _
  refine ⟨Term, inferInstance, a, fun i => U *ᵥ v i, fun i y => (degree i y).trans le, ?_, fun g => ?_⟩
  · simp only [isometry.norm₂_mulVec]
    exact length.trans ((pow_le_pow_left₀ nonneg (by linarith) s).trans (pow_le_pow_right₀ (by linarith) le))
  · simp only [eq, mulVec_sum, mulVec_smul]

omit [Fintype E] [Nonempty Γ] in
/-- Collecting equal characters gives the coefficients. -/
theorem hatKet_eq_sum {Term : Type} [Fintype Term] {a : Term → X → Γ} {v : Term → Ket E}
    (eq : ∀ g, G g = ∑ i, character (a i) g • v i) (b : X → Γ) : hatKet G b = ∑ i ∈ univ.filter (a · = b), v i := by
  ext e
  refine congrFun (hat_eq (c := fun b => (∑ i ∈ univ.filter (a · = b), v i) e) fun g => ?_) b
  simp only [eq, Finset.sum_apply, Finset.sum_mul]
  rw [← sum_fiberwise univ a]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- After `t` queries, every character that occurs is trivial at all but `t` positions. -/
theorem card_exposed_le (state : QueryState t D G) {a : X → Γ} (occurs : hatKet G a ≠ 0) (y : Γ) : (exposed a y).card ≤ t := by
  obtain ⟨Term, _, b, v, degree, -, eq⟩ := expands_of_queryState state
  rw [hatKet_eq_sum eq] at occurs
  obtain ⟨i, mem, -⟩ := exists_ne_zero_of_sum_ne_zero occurs
  exact (mem_filter.1 mem).2 ▸ degree i y

/-- A count of the terms. -/
theorem sum_norm_hatKet_le (state : QueryState t D G) :
    ∑ a, ‖hatKet G a‖₂ ≤ (1 + 2 * Fintype.card X * Fintype.card Γ) ^ t := by
  obtain ⟨Term, _, b, v, -, length, eq⟩ := expands_of_queryState state
  simp only [hatKet_eq_sum eq]
  exact (sum_le_sum fun _ _ => norm₂_sum_le _ _).trans ((sum_fiberwise univ b _).trans_le length)

end AdviceCollisions
