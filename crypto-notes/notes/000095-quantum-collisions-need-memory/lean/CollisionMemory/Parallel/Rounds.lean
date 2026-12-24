import CollisionMemory.Parallel.Databases
import CollisionMemory.Model.Outputs

/-!
# Parallel queries with unlimited memory

This is the bound of Chung, Fehr, Huang and Liao: `D` rounds of `S` queries find a collision with probability `O(D³S²/N)`.
A round does not change the database while the cells that it asks for are decompressed. So it moves the amplitude of a
collision only as much as decompressing these cells and compressing them again, which is `O(√(DS²/N))`.

If `k` steps each add `√c` to an amplitude, then its square divided by `k` grows by at most `c` in each step. We follow this
quotient, because it adds up over orthogonal parts of the state.
-/

noncomputable section
namespace CollisionMemory.Parallel
open Matrix Shared.Quantum Finset Function
variable {X Y E L : Type} [Fintype E] [Fintype L] {w S d D : ℕ} {c k : ℝ}

/-- A step that adds at most `√c` to each of several amplitudes, relative to the part of `G` that it belongs to. -/
theorem sum_div_le {I : Type} [Fintype I] {G : I → Ket E} {a b : E → ℝ} (hb : ∀ e, 0 ≤ b e) (hc : 0 ≤ c) (hk : 0 < k)
    (step : ∀ e, √(a e) - √(b e) ≤ √c * ‖fun f => G f e‖₂) :
    (∑ e, a e) / (k + 1) ≤ (∑ e, b e) / k + c * ∑ f, normSq (G f) := by
  have schwarz (x y : ℝ) : (x + y) ^ 2 / (k + 1) ≤ x ^ 2 / k + y ^ 2 := by
    obtain ⟨u, rfl⟩ : ∃ u, x = k * u := ⟨x / k, by field_simp⟩
    rw [show (k * u) ^ 2 / k = k * u ^ 2 by field_simp, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hk.le (sq_nonneg (u - y))]
  rw [show ∑ f, normSq (G f) = ∑ e, normSq fun f => G f e from sum_comm, sum_div, sum_div, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  refine (div_le_div_of_nonneg_right (Real.sqrt_le_iff.1 (sub_le_iff_le_add'.1 (step e))).2 (by positivity)).trans
    ((schwarz _ _).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (hb e), Real.sq_sqrt hc, norm₂_sq]

theorem readsOnly_round [DecidableEq X] {R : Type} (j : Fin w → X) (φ : (Fin w → Y) → R) :
    ReadsOnly (fun f : X → Y => f) (univ.image j) fun f => φ (f ∘ j) :=
  fun _ _ agree => congrArg φ (funext fun a => agree _ (mem_image_of_mem j (mem_univ a)))

theorem card_round_le [DecidableEq X] (hw : w ≤ S) (j : Fin w → X) : (univ.image j).card ≤ S :=
  card_image_le.trans (by simpa using hw)

/-- Each round adds at most `S` to the degree. -/
theorem degreeIn_rounds [DecidableEq X] {R : Type} [AddCommMonoid R] {G : ((Fin w → X) → Fin w → Y) → R} (hw : w ≤ S)
    (degree : DegreeIn (fun F : (Fin w → X) → Fin w → Y => F) d G) :
    DegreeIn (fun f : X → Y => f) (d * S) fun f => G (f ∘ ·) :=
  degree.comp (g := fun (f : X → Y) j => f ∘ j) fun j => ⟨_, card_round_le hw j, readsOnly_round j id⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The squared amplitude of a collision in the database, summed over the basis states of the algorithm. -/
def weight (Q : Finset X) (G : (X → Y) → Ket E) : ℝ := ∑ e, collisionMass Q fun f => G f e

open Classical in
theorem weight_eq (Q : Finset X) (G : (X → Y) → Ket E) :
    weight Q G = ∑ D : Database X Y, if D.HasCollision then normSq (∑ f, view Y Q D f • G f) else 0 := by
  refine sum_comm.trans (sum_congr rfl fun D _ => ?_)
  split_ifs <;> simp [normSq, mulVec, dotProduct]

/-- An isometry that looks only at decompressed cells does not change the database. -/
theorem weight_isometry [DecidableEq L] {Q : Finset X} {U : (X → Y) → Matrix E L ℂ} (isometry : ∀ f, IsIsometry (U f))
    (reads : ReadsOnly (fun f : X → Y => f) Q U) (G : (X → Y) → Ket L) : weight Q (fun f => U f *ᵥ G f) = weight Q G := by
  classical
  rw [weight_eq, weight_eq]
  refine sum_congr rfl fun D _ => if_congr Iff.rfl ?_ rfl
  by_cases zero : ∀ f, view Y Q D f = 0
  · simp [zero]
  obtain ⟨f₀, h₀⟩ := not_forall.1 zero
  have shown {f} (nonzero : view Y Q D f ≠ 0) {x} (mem : x ∈ Q) : D x = some (f x) :=
    by_contra fun ne => nonzero (prod_eq_zero (mem_univ x) (by simp [mem, basisMap_apply, ne]))
  rw [← (isometry f₀).normSq_mulVec, mulVec_sum]
  refine congrArg normSq (sum_congr rfl fun f _ => ?_)
  by_cases h : view Y Q D f = 0
  · simp [h]
  · rw [mulVec_smul, reads f f₀ fun x mem => Option.some.inj ((shown h mem).symm.trans (shown h₀ mem))]

theorem sum_weight {J Z : Type} [Fintype J] [DecidableEq L] (query : Query J Z L) (Q : Finset X) (G : (X → Y) → Ket L) :
    ∑ j, weight Q (fun f => query.P j *ᵥ G f) = weight Q G := by
  simp only [weight_eq]
  refine sum_comm.trans (sum_congr rfl fun D _ => ?_)
  split_ifs
  · simpa only [mulVec_sum, mulVec_smul] using query.sum_normSq (∑ f, view Y Q D f • G f)
  · exact sum_const_zero

variable [Nonempty Y]

/-- **One round** is two steps: decompress the cells that are asked for, and compress them again. -/
theorem weight_round_le [DecidableEq L] (query : Query (Fin w → X) (Fin w → Y) L) (hw : w ≤ S) {G : (X → Y) → Ket L}
    {d' : ℕ} (degree : DegreeIn (fun f : X → Y => f) d' G) (hd : S + d' ≤ d) (hk : 0 < k) :
    weight ∅ (fun f => query.op (f ∘ ·) *ᵥ G f) / (k + 1 + 1) ≤
      weight ∅ G / k + 2 * (8 * S * (S + d : ℕ) / Fintype.card Y) * ∑ f, normSq (G f) := by
  have parts : ∑ f, normSq (G f) = ∑ j, ∑ f, normSq (query.P j *ᵥ G f) :=
    (sum_congr rfl fun f _ => (query.sum_normSq _).symm).trans sum_comm
  rw [← sum_weight query ∅ G, ← sum_weight query, parts, sum_div, sum_div, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [mulVec_mulVec, query.P_mul_op]
  simp only [← mulVec_mulVec]
  have few := card_round_le hw j
  have before := degree.map (query.P j *ᵥ ·) (mulVec_add _)
  have after := (DegreeIn.reads _ few (readsOnly_round j (query.O j))).mulVec before
  have up : weight (univ.image j) _ / _ ≤ weight ∅ _ / _ + _ := sum_div_le (fun _ => outcomeProb_nonneg _ _) (by positivity) hk
    fun e => (abs_sub_le_iff.1 (abs_sqrt_collisionMass_sub_le ((before.apply e).mono (show d' ≤ d by omega)) few)).1
  have down : weight ∅ _ / _ ≤ weight (univ.image j) _ / _ + _ := sum_div_le (fun _ => outcomeProb_nonneg _ _) (by positivity)
    (add_pos hk one_pos) fun e => (abs_sub_le_iff.1 (abs_sqrt_collisionMass_sub_le ((after.apply e).mono hd) few)).2
  rw [weight_isometry (fun _ => query.isUnitary _ _) (readsOnly_round j (query.O j))] at down
  simp only [(query.isUnitary _ _).normSq_mulVec] at down
  linarith

/-- The first `t` of `D` rounds. -/
theorem weight_state_le (A : Computation (Fin w → X) (Fin w → Y)) (hw : w ≤ S) {t : ℕ} (ht : t ≤ D) :
    weight ∅ (fun f : X → Y => A.state t (f ∘ ·)) / (2 * t + 1) ≤
      2 * t * (8 * S * (S + D * S : ℕ) / Fintype.card Y) * Fintype.card (X → Y) := by
  induction t with
  | zero =>
    suffices zero : weight ∅ (fun f : X → Y => A.state 0 (f ∘ ·)) = 0 by simp [zero]
    refine sum_eq_zero fun e _ => (outcomeProb_congr _ fun D nonzero => iff_false_intro ?_).trans (outcomeProb_false _)
    rintro ⟨i, -, y, -, filled, -⟩
    have empty := card_present_le ((degreeIn_rounds hw (A.degreeIn_state 0)).apply e) nonzero
    exact (card_pos.2 ⟨i, show i ∈ present ∅ D by simp [present, filled]⟩).not_ge (empty.trans (by simp))
  | succ t ih =>
    let part (record) (f : X → Y) : Ket A.Memory := fun m => A.state t (f ∘ ·) (m, record)
    have before : ∑ record, weight ∅ (part record) = weight ∅ fun f : X → Y => A.state t (f ∘ ·) := by
      rw [weight, Fintype.sum_prod_type]
      exact sum_comm
    have after : ∑ record, weight ∅ (fun f => (A.query t).op (f ∘ ·) *ᵥ part record f) =
        weight ∅ fun f : X → Y => A.state (t + 1) (f ∘ ·) := by
      rw [weight, A.sum_succ]
      simp only [A.state_succ, ← mulVec_mulVec]
      exact sum_congr rfl fun record _ => (weight_isometry (fun _ => A.step_isIsometry t) (fun _ _ _ => rfl) _).symm
    have total : ∑ record, ∑ f, normSq (part record f) = Fintype.card (X → Y) := by
      rw [sum_comm, sum_congr rfl fun f _ => (normSq_eq_sum_snd _).symm.trans (A.isState_state t (f ∘ ·)), sum_const,
        card_univ, nsmul_eq_mul, mul_one]
    have round := sum_le_sum (s := univ) fun record _ => weight_round_le (A.query t) hw (G := part record) (d := D * S)
      (k := 2 * t + 1) (.pi fun m => (degreeIn_rounds hw (A.degreeIn_state t)).apply (m, record))
      (by linarith [Nat.mul_le_mul_right S ht]) (by positivity)
    rw [sum_add_distrib, ← sum_div, ← sum_div, ← Finset.mul_sum, before, after, total] at round
    rw [Nat.cast_succ, show 2 * (t + 1 : ℝ) + 1 = 2 * t + 1 + 1 + 1 by ring]
    linarith [ih (by omega)]

/-- A collision of the function is also one of the database, up to one more step. -/
theorem sum_success_le (G : (X → Y) → Ket E) (out : E → X × X) (hc : 8 / Fintype.card Y ≤ c) (hk : 0 < k) :
    (∑ f, outcomeProb (G f) fun e => IsCollision f (out e)) / (k + 1) ≤ weight ∅ G / k + c * ∑ f, normSq (G f) := by
  rw [show (∑ f, outcomeProb (G f) fun e => IsCollision f (out e)) = ∑ e, outcomeProb (G · e) (IsCollision · (out e)) from
    sum_comm]
  refine sum_div_le (fun _ => outcomeProb_nonneg _ _) (le_trans (by positivity) hc) hk fun e => ?_
  have close := abs_sqrt_outcomeProb_compressTable_sub_le (cellSensitivity_collide_le (out e).1 (out e).2) (G · e)
  refine le_trans (sub_le_sub (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)) ((abs_sub_le_iff.1 close).2.trans
    (mul_le_mul_of_nonneg_right ((sum_sqrt_pair_le _ _ _ _).trans (Real.sqrt_le_sqrt hc)) (norm₂_nonneg _)))
  · exact outcomeProb_mono _ fun f ⟨ne, same⟩ => ⟨ne, congrArg some same, Option.some_ne_none _⟩
  · rw [show compressTable X Y = view Y ∅ by simp [view, compressTable]]
    exact outcomeProb_mono _ fun _ => Collide.hasCollision

/-- **`D` rounds of `S` queries find a collision with probability at most `32 (D + 1)³ S² / N`.** -/
theorem collision_le {G : ((Fin w → X) → Fin w → Y) → Ket E} (state : QueryState D d G) (hw : w ≤ S) (S_pos : 1 ≤ S)
    (out : E → X × X) :
    (unif (X → Y)).ex (fun f => outcomeProb (G (f ∘ ·)) fun e => IsCollision f (out e)) ≤
      32 * (D + 1) ^ 3 * S ^ 2 / Fintype.card Y := by
  have unit := state.isState
  obtain ⟨A, t, V, ht, -, isometry, rfl⟩ := state
  have rounds := weight_state_le A hw ht
  have last := sum_success_le (fun f : X → Y => V *ᵥ A.state t (f ∘ ·)) out (c := 8 * S * (S + D * S : ℕ) / Fintype.card Y)
    (k := 2 * t + 1) (div_le_div_of_nonneg_right (by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 8 S_pos) (show 1 ≤ S + D * S by omega)) (Nat.cast_nonneg _))
    (by positivity)
  rw [weight_isometry (fun _ => isometry) fun _ _ _ => rfl] at last
  simp only [(unit _).normSq_eq, sum_const, card_univ, nsmul_eq_mul] at last
  rw [ex_unif, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  refine ((div_le_iff₀ (by positivity)).1 (last.trans (add_le_add rounds le_rfl))).trans ?_
  generalize Fintype.card (X → Y) = n
  calc _ = (2 * t + 1) * (2 * t + 2) * (8 * (D + 1) * S ^ 2 / Fintype.card Y * n : ℝ) := by push_cast; ring
    _ ≤ (2 * D + 2) * (2 * D + 2) * (8 * (D + 1) * S ^ 2 / Fintype.card Y * n : ℝ) := by gcongr; norm_num
    _ = _ := by ring

end CollisionMemory.Parallel
