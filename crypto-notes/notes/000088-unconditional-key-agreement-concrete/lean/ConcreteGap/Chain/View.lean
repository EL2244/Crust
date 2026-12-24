import ConcreteGap.Chain.Defs
import ConcreteGap.Chain.Cells
import ConcreteGap.Halves.Defs

/-!
# What the waiting half knows

Besides its gift, the waiting half is told the excluded bits, which determine the earlier seeds, and a further set `J` of
bits, which will be the sample of the next stage. Its cell is usually still large, so that the stage extracts from it
when the seed is independent. This is Step 1 in the paper's proof that the halves take turns.
-/

noncomputable section
namespace ConcreteGap.SeedChain
open Complexity Finset Classical Chain

variable {T : Type} [Fintype T] {a b : ℕ → ℕ} (c : SeedChain T a b)

/-- The changes that lie within `J`. -/
def within (J : Finset T) : Finset (T → F2) := Fintype.piFinset fun i => if i ∈ J then univ else {0}

theorem mem_within {J : Finset T} {d : T → F2} : d ∈ within J ↔ ∀ i ∉ J, d i = 0 := by
  rw [within, Fintype.mem_piFinset]
  exact forall_congr' fun i => by split_ifs <;> simp [*]

theorem card_within (J : Finset T) : #(within J) = 2 ^ #J := by
  simp [within, apply_ite Finset.card]

variable (j : ℕ) (I J : Finset T) (gift : (T → F2) → ℕ) (σ : Seed a b 0)

/-- The changes of `t` that the waiting half of stage `j` cannot see. -/
def unseen (t : T → F2) : Finset (T → F2) :=
  {d ∈ within (I \ (c.excluded j (c.state j σ t) ∪ J)) | gift (t + d) = gift t}

variable {c j I J gift σ} {K : ℕ}

theorem mem_unseen {t d : T → F2} : d ∈ c.unseen j I J gift σ t ↔
    Unnoticed I gift t d ∧ (∀ i ∈ c.excluded j (c.state j σ t), d i = 0) ∧ ∀ i ∈ J, d i = 0 := by
  simp only [unseen, mem_filter, mem_within, Unnoticed, mem_sdiff, mem_union]
  grind

theorem unseen_nonempty (t : T → F2) : (c.unseen j I J gift σ t).Nonempty := ⟨0, by simp [mem_unseen, Unnoticed]⟩

/-- The waiting half knows all seeds so far. -/
theorem HasStages.run_add (h : c.HasStages K) (hj : j < K) {t d : T → F2} (hd : d ∈ c.unseen j I J gift σ t) :
    c.run σ (t + d) j = c.run σ t j :=
  h.excluded_settle j hj σ t _ fun i hi => by simp [(mem_unseen.1 hd).2.1 i hi]

theorem HasStages.isPartition_within (h : c.HasStages K) (hj : j < K) :
    IsPartition fun t => within (I \ (c.excluded j (c.state j σ t) ∪ J)) where
  zero_mem t := by simp [mem_within]
  shift t e he d := by
    rw [mem_within] at he
    rw [state, h.excluded_settle j hj σ t (t + e) fun i hi => by simp [he i (by simp [hi])], mem_within, mem_within]
    exact forall₂_congr fun i hi => by simp [he i hi]

theorem HasStages.isPartition_unseen (h : c.HasStages K) (hj : j < K) : IsPartition (c.unseen j I J gift σ) :=
  (h.isPartition_within hj).refine gift

/-- **The cell is large**, unless many bits are excluded. -/
theorem HasStages.pr_unseen_small (h : c.HasStages K) (hj : j < K) {g H X : ℝ}
    (short : ∀ t, (gift t + 1 : ℝ) ≤ 2 ^ g) (enough : H + 60 + X + #J ≤ #I - g) :
    (unif _).pr (fun t => (#(c.unseen j I J gift σ t) : ℝ) < 2 ^ H) ≤
      1 / 2 ^ 60 + (unif _).pr fun t => X < #(I ∩ c.excluded j (c.state j σ t)) := by
  have pos : (0 : ℝ) < 2 ^ g := by positivity
  have rare := (h.isPartition_within (I := I) (J := J) (σ := σ) hj).pr_shrinks_le short
    (x := 2 ^ g * 2 ^ 60) (by positivity)
  rw [div_mul_eq_div_div, div_self pos.ne'] at rare
  refine (Law.pr_le_add _ fun t small => or_iff_not_imp_right.2 fun few => ?_).trans (add_le_add rare le_rfl)
  set D := c.excluded j (c.state j σ t)
  have cover : (#I : ℝ) ≤ #(I \ (D ∪ J)) + #(I ∩ D) + #J := by
    have : I ⊆ I \ (D ∪ J) ∪ I ∩ D ∪ J := fun i hi => by simp only [mem_union, mem_sdiff, mem_inter]; tauto
    exact_mod_cast (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  calc (2 : ℝ) ^ g * 2 ^ 60 * #(c.unseen j I J gift σ t) ≤ 2 ^ g * 2 ^ 60 * 2 ^ H := by gcongr
    _ = 2 ^ (g + (60 : ℕ) + H) := by rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_natCast]
    _ ≤ 2 ^ (#(I \ (D ∪ J)) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    _ = #(within (I \ (D ∪ J))) := by rw [card_within, Real.rpow_natCast]; norm_cast

omit [Fintype T] in
/-- The cell may depend on the next sampler seed `π'`, although that is part of what the stage computes: thanks to the
offset, asking for a given `π'` is like asking for a uniform one. -/
theorem ex_offset (φ : ℝ → ℝ) (D : Finset (T → F2)) (s : c.State) (t : T → F2) (π' : Fin (a (j + 1)) → F2) :
    ((unif (Seed a b j)).ex fun u => (unif _).ex fun rest => φ (density D (c.next j s u) t (π', rest))) =
      (unif _).ex fun π => (unif _).ex fun h => (unif _).ex fun y => φ (density D (c.digest j s π h) t y) := by
  rw [ex_unif_pair]
  refine Law.ex_congr _ fun π => ?_
  rw [ex_unif_pair]
  refine Law.ex_congr _ fun h => ?_
  rw [ex_unif_pair fun y => φ (density D (c.digest j s π h) t y), ← ex_unif_equiv (Equiv.subLeft π')]
  refine Law.ex_congr _ fun o => Law.ex_congr _ fun rest => ?_
  simp only [density, next, Prod.mk.injEq, Prod.ext_iff (y := (o, rest)), Equiv.subLeft_apply, ← eq_sub_iff_add_eq,
    sub_sub_cancel]

/-- With an independent seed, the stage extracts from the cell unless the cell is small. -/
theorem Extracts.ex_unevenness_le {ι H ε : ℝ} (h : c.Extracts j ι H ε) (stages : c.HasStages K) (hj : j < K)
    (hι : 0 ≤ ι) :
    ((unif _).ex fun t => (unif _).ex fun π => (unif _).ex fun k =>
        unevenness ι (c.unseen j I J gift σ t) (c.digest j (c.state j σ t) π k) t) ≤
      ε + (unif _).pr fun t => (#(c.unseen j I J gift σ t) : ℝ) < 2 ^ H := by
  obtain ⟨error, nonneg, total, extracts⟩ := h
  refine le_trans ?_ (add_le_add total le_rfl)
  rw [← (stages.isPartition_unseen (I := I) (J := J) (gift := gift) (σ := σ) hj).ex_ex_cell error, Law.pr_eq,
    ← Law.ex_add]
  refine Law.ex_mono _ fun t => ?_
  split_ifs with small
  · exact Law.ex_le_const _ fun π => Law.ex_le_const _ fun k =>
      (unevenness_le_one hι (unseen_nonempty t) _ t).trans (le_add_of_nonneg_left (Law.ex_nonneg _ _ nonneg))
  · simp only [unevenness_eq_excess ι (unseen_nonempty t), add_zero]
    refine extracts σ t _ _ ?_ fun t' ht' i hi => ?_
    · rw [card_image_of_injective _ (add_right_injective t)]; exact not_lt.1 small
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 ht'
      simp [(mem_unseen.1 hd).2.1 i hi]

end ConcreteGap.SeedChain
