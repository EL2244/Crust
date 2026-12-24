import RandomFrege.Sensitivity.Boundary
import RandomFrege.Sensitivity.Rare
import RandomFrege.Simple.Functions
/-!
# Few moves change a simple function (Corollary 9.3 and Lemma 9.4)

Lemma 9.2 is proportional to the probability of the event, so it applies to rare events too. This gives all the moments
of the sensitivity, and shows that a short list stays short when it is united over a ball, although a ball has
polynomially many points.
-/
noncomputable section
namespace RandomFrege
open Finset
variable {κ : Constants}

section
variable {Φ : SparseCNF κ} {α : Type}

/-- The number of moves that change `F` at `x`. -/
def sensitivity (F : Point Φ.Var → α) (x : Point Φ.Var) : ℕ := open Classical in #{μ : Move Φ | F (μ.act x) ≠ F x}

/-- `F` has the value `u`, and each move of the tuple `τ` changes it. -/
def ChangedByAll (F : Point Φ.Var → α) (u : α) {j : ℕ} (τ : Fin j → Move Φ) (x : Point Φ.Var) : Prop :=
  F x = u ∧ ∀ μ, μ ∈ Set.range τ → F (μ.act x) ≠ F x

/-- The `j`-th moment of the sensitivity, for a function with values in `R`. -/
def moment (F : Point Φ.Var → α) (R : Finset α) (j : ℕ) : ℝ := ∑ u ∈ R, ∑ τ : Fin j → Move Φ, Pr (ChangedByAll F u τ)

variable {F : Point Φ.Var → α} {R : Finset α} {D e t : ℕ}

/-- One more move that changes `F` leads out of the event, so Lemma 9.2 bounds each moment by the one before. -/
theorem moment_le_pow (measurable : ∀ u j (τ : Fin j → Move Φ), Measurable (ChangedByAll F u τ))
    (few : #R * Fintype.card (Move Φ) ^ t ≤ 2 ^ e)
    (boundary : ∀ u j (τ : Fin j → Move Φ), meanSensitivity (ChangedByAll F u τ) ≤
      D * Pr (ChangedByAll F u τ) + 1 / 2 ^ e) :
    moment F R t ≤ (D + 1) ^ t := by
  classical
  induction t with
  | zero =>
    simpa [moment, meanSize] using meanSize_le (U := R)
      (W := fun x u => ChangedByAll F u (default : Fin 0 → Move Φ) x) (w := 1) (measurable · 0 _)
      fun x => card_le_one.2 fun u hu v hv => (mem_filter.1 hu).2.1.symm.trans (mem_filter.1 hv).2.1
  | succ j ih =>
    have few : #R * Fintype.card (Move Φ) ^ j ≤ 2 ^ e :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fintype.card_pos_iff.2 ⟨.stay⟩) j.le_succ)).trans few
    have error : (#R * Fintype.card (Move Φ) ^ j : ℝ) / 2 ^ e ≤ (D + 1) ^ j :=
      ((div_le_one (by positivity)).2 (by exact_mod_cast few)).trans (one_le_pow₀ (by simp))
    have extend (u) (τ : Fin j → Move Φ) :
        ∑ μ, Pr (ChangedByAll F u (Fin.cons μ τ)) ≤ meanSensitivity (ChangedByAll F u τ) :=
      sum_le_sum fun μ _ => Pr_mono fun x ⟨value, changed⟩ same => changed μ ⟨0, Fin.cons_zero ..⟩
        ((same.mpr ⟨value, fun _ ⟨l, eq⟩ => changed _ ⟨l.succ, (Fin.cons_succ ..).trans eq⟩⟩).1.trans value.symm)
    calc moment F R (j + 1) = ∑ u ∈ R, ∑ τ : Fin j → Move Φ, ∑ μ, Pr (ChangedByAll F u (Fin.cons μ τ)) :=
          sum_congr rfl fun u _ => by rw [← (Fin.consEquiv fun _ => Move Φ).sum_comp, Fintype.sum_prod_type, sum_comm]; rfl
      _ ≤ ∑ u ∈ R, ∑ τ : Fin j → Move Φ, (D * Pr (ChangedByAll F u τ) + 1 / 2 ^ e) :=
          sum_le_sum fun u _ => sum_le_sum fun τ _ => (extend u τ).trans (boundary u j τ)
      _ = D * moment F R j + (#R * Fintype.card (Move Φ) ^ j) / 2 ^ e := by
          simp [moment, sum_add_distrib, ← mul_sum, div_eq_mul_inv, mul_assoc]
      _ ≤ D * (D + 1) ^ j + (D + 1) ^ j := add_le_add (mul_le_mul_of_nonneg_left (ih few) D.cast_nonneg) error
      _ = _ := by ring

/-- Markov's inequality for a moment. -/
theorem Pr_sensitivity_le (measurable : ∀ u (τ : Fin t → Move Φ), Measurable (ChangedByAll F u τ))
    (range : ∀ x, F x ∈ R) (h : moment F R t ≤ (D + 1) ^ t) :
    Pr (fun x => 2 * (D + 1) < sensitivity F x) ≤ 1 / 2 ^ t := by
  classical
  have markov := mul_Pr_le_meanSize (E := fun x => 2 * (D + 1) < sensitivity F x) (w := (2 * (D + 1)) ^ t)
    (U := R ×ˢ (univ : Finset (Fin t → Move Φ))) (W := fun x p => ChangedByAll F p.1 p.2 x)
    (fun p => measurable p.1 p.2) fun x large =>
      calc _ ≤ sensitivity F x ^ t := Nat.pow_le_pow_left large.le t
        _ = #(Fintype.piFinset fun _ : Fin t => {μ : Move Φ | F (μ.act x) ≠ F x}) := by simp [sensitivity]
        _ ≤ _ := card_le_card_of_injOn (F x, ·) (fun τ hτ => by simpa [range, ChangedByAll] using hτ) fun _ _ _ _ =>
          congrArg Prod.snd
  rw [meanSize, sum_product] at markov
  have := markov.trans h
  push_cast at this
  rw [mul_pow] at this
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (D + 1) ^ t)

/-- The set `W x`, unless it has more than `w` elements. -/
def truncate (w : ℕ) (W : Point Φ.Var → Finset α) (x : Point Φ.Var) : Finset α := if #(W x) ≤ w then W x else ∅

theorem card_truncate_le {w : ℕ} {W : Point Φ.Var → Finset α} (x : Point Φ.Var) : #(truncate w W x) ≤ w := by
  unfold truncate
  split_ifs <;> simp [*]

theorem measurable_truncate [Countable α] (w : ℕ) {W : Point Φ.Var → Finset α} (h : Measurable W) :
    Measurable (truncate w W) :=
  (Measurable.of_discrete (f := fun T : Finset α => if #T ≤ w then T else ∅)).comp h

/-- One move away from `x`, the lists are that of `x` and one more for each move that changes it. -/
theorem card_nearby_one_le {w : ℕ} {W : Point Φ.Var → Finset α} {x : Point Φ.Var} (short : ∀ y ∈ ball 1 x, #(W y) ≤ w) :
    #(nearby 1 W x) ≤ (sensitivity (truncate w W) x + 1) * w := by
  classical
  let moves : Finset (Move Φ) := {μ | truncate w W (μ.act x) ≠ truncate w W x}
  have cover : nearby 1 W x ⊆ (insert .stay moves).biUnion fun μ => truncate w W (μ.act x) := fun u hu => by
    obtain ⟨y, near, hu⟩ := mem_nearby.1 hu
    rw [← show truncate w W y = W y from ite_eq_left (short y near)] at hu
    obtain ⟨μ, step⟩ := mem_ball_succ.1 near
    rw [mem_ball_zero.1 step] at hu
    by_cases same : truncate w W (μ.act x) = truncate w W x
    · exact mem_biUnion.2 ⟨.stay, mem_insert_self .., (same ▸ hu : u ∈ truncate w W x)⟩
    · exact mem_biUnion.2 ⟨μ, by simp [moves, same], hu⟩
  refine ((card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun _ _ => card_truncate_le _)).trans
    (Nat.mul_le_mul_right _ ((card_insert_le ..).trans (Nat.succ_le_succ (card_le_card fun μ => by simp [moves]))))

end

variable {ι : Type*} {α : ι → Type} {Φ : ι → SparseCNF κ}

/-- **Corollary 9.3.** A rare simple event is also rarely within reach. -/
theorem Rare.near {t : ι → ℕ} {E : ∀ i, Point (Φ i).Var → Prop} (rare : Rare Φ t E) (ht : Polylog Φ t)
    (simple : Simple Φ E) (s : ℕ) :
    Rare Φ t fun i x => ∃ y ∈ ball s x, E i y := by
  induction s with
  | zero => exact rare.mono (by simp)
  | succ s ih =>
    obtain ⟨D, hD, boundary⟩ := (simple.near s).boundary ht
    have crossing : Rare Φ t fun i x => ∃ μ : Move (Φ i), (∃ y ∈ ball s (μ.act x), E i y) ≠ ∃ y ∈ ball s x, E i y := by
      obtain ⟨w, hw, bound⟩ := ih
      refine ⟨_, (hD.mul hw).add (.const 1), fun i => ?_⟩
      calc _ ≤ meanSensitivity fun x => ∃ y ∈ ball s x, E i y := Pr_le_meanSize fun x ⟨μ, h⟩ => ⟨μ, mem_univ μ, h⟩
        _ ≤ D i * (w i / 2 ^ t i) + 1 / 2 ^ t i := (boundary i).trans (by gcongr; exact bound i)
        _ = _ := by push_cast; ring
    refine (ih.or crossing).mono fun i x ⟨y, near, hy⟩ => or_iff_not_imp_left.2 fun far => ?_
    obtain ⟨μ, near⟩ := mem_ball_succ.1 near
    exact ⟨μ, fun same => far (same.mp ⟨y, near, hy⟩)⟩

/-- **Lemma 9.4(a).** Outside a negligible event, only polylogarithmically many moves change a simple function. -/
theorem SimpleFun.few_moves {F : ∀ i, Point (Φ i).Var → α i} (h : SimpleFun Φ F) : Few Φ fun i => sensitivity (F i) := by
  intro t ht
  obtain ⟨R, size, range⟩ := h.range
  obtain ⟨e, he, few⟩ := (size.mul (Quasipoly.moves.pow ht)).exponent
  have simple : SimpleIn Φ fun i (p : α i × Σ j, Fin j → Move (Φ i)) => ChangedByAll (F i) p.1 p.2.2 :=
    .and (h.eq.at _) (.all .moves (.imp .const ((h.reindex _).changes _)))
  obtain ⟨D, ⟨c, hD⟩, boundary⟩ := Simple.boundary simple (he.reindex Sigma.fst)
  refine ⟨_, (Polylog.const 2).mul ((Polylog.width.pow c).add (.const 1)), _, .const 1, fun i => ?_⟩
  rw [Nat.cast_one]
  have measurable (u j τ) := Simple.measurable simple ⟨i, u, j, τ⟩
  refine Pr_sensitivity_le (measurable · (t i)) (range i) (moment_le_pow measurable (few i) fun u j τ => ?_)
  exact (boundary ⟨i, u, j, τ⟩).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD ⟨i, u, j, τ⟩)) (Pr_nonneg _)) le_rfl)

variable [∀ i, Fintype (α i)]

/-- **Definition 9.1.** Membership in the lists is simple, and outside a negligible event their length is
polylogarithmic. -/
structure Small (Φ : ι → SparseCNF κ) (W : ∀ i, Point (Φ i).Var → Finset (α i)) : Prop where
  candidates : Quasipoly Φ fun i => Fintype.card (α i)
  mem : SimpleIn Φ fun i u x => u ∈ W i x
  few : Few Φ fun i x => #(W i x)

variable {W : ∀ i, Point (Φ i).Var → Finset (α i)}

theorem Small.nearby_one (h : Small Φ W) : Small Φ fun i => nearby 1 (W i) := by
  refine ⟨h.candidates, (Simple.near h.mem 1).congr fun _ _ => mem_nearby, fun t ht => ?_⟩
  -- The list is short at all neighbors,
  obtain ⟨w, hw, long⟩ := h.few t ht
  have simple := Simple.lt_card h.candidates hw h.mem
  have longNearby := long.near ht simple 1
  -- and few moves change it.
  have mem : SimpleIn Φ fun i u x => ¬ w i < #(W i x) ∧ u ∈ W i x := .and (simple.not.reindex _) h.mem
  obtain ⟨m, hm, sensitive⟩ := (SimpleFun.of_mem (W := fun i => truncate (w i) (W i)) h.candidates hw
    (fun _ => card_truncate_le)
    (Simple.congr mem fun p x => by simp only [truncate]; split_ifs <;> simp [*])).few_moves t ht
  refine ⟨_, (hm.add (.const 1)).mul hw, (longNearby.or sensitive).mono fun i x large => ?_⟩
  by_contra! good
  exact large.not_ge ((card_nearby_one_le good.1).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ good.2)))

/-- **Lemma 9.4(b).** The union of a small list over a ball of constant radius is small. -/
theorem Small.nearby (h : Small Φ W) (s : ℕ) : Small Φ fun i => nearby s (W i) := by
  induction s with
  | zero => exact (show W = fun i => RandomFrege.nearby 0 (W i) by ext; simp [mem_nearby]) ▸ h
  | succ s ih =>
    convert ih.nearby_one using 2
    ext
    simp only [mem_nearby, mem_ball_succ, mem_ball_zero]
    exact ⟨fun ⟨y, ⟨μ, near⟩, mem⟩ => ⟨_, ⟨μ, rfl⟩, y, near, mem⟩,
      fun ⟨_, ⟨μ, eq⟩, y, near, mem⟩ => ⟨y, ⟨μ, eq ▸ near⟩, mem⟩⟩

end RandomFrege
