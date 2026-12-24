import LubyRackoffSix.Middle.Witnesses

/-!
# When a witness occurs (inequality (6.5) and Lemma 6.9)

A witness occurs if its steps hold and are independent, so that `k` of them hold together with probability at most `N⁻ᵏ`.
The collision `Y t = Y j` counts as one more step. The union bound is then immediate. A new step is independent of the old
ones if some set of words can be moved that changes the new equation and none of the old ones.
-/

noncomputable section
namespace LubyRackoffSix
open Finset

variable {G H ι : Type}

/-- What a step says about `Y`. -/
def Step.OnY (Y : ι → H) : Step ι G → Prop
  | tie u i => Y u = Y i
  | jump .. => True

/-- What a step says about `X`. -/
def Step.OnX [Group G] (X : ι → G) (g : Bool → G) : Step ι G → Prop
  | tie .. => True
  | jump ε i v => X i = v * g ε

namespace Words
variable [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] [Group G] [Group H] [Fintype G] [Fintype H]
variable (w : Words ι G H) (Y : ι → H) (t j : ι) (X : ι → G) (S : Multiset (Step ι G))

/-- The probability of the ties in `S`, over a fresh choice of `Y`. -/
def tieChance : ℝ := (nextWords w.b w.r).pr fun Y => ∀ e ∈ S, e.OnY Y

/-- The probability of the jumps in `S`, for the clusters that `Y` defines. -/
def jumpChance : ℝ := (w.placements Y t).pr fun X => ∀ e ∈ S, e.OnX X (w.offset t j X)

/-- The steps `S` hold for `X` and `Y`, and they are independent. -/
structure HoldByChance : Prop where
  onY : ∀ e ∈ S, e.OnY Y
  onX : ∀ e ∈ S, e.OnX X (w.offset t j X)
  nodup : S.Nodup
  rare : ∀ S' ≤ S, w.tieChance S' * w.jumpChance Y t j S' ≤ (halfSize G H : ℝ)⁻¹ ^ S'.card

/-- Some member of the family `P` occurs. -/
def Occurs (P : Family (Step ι G)) : Prop := ∃ S ∈ P, w.HoldByChance Y t j X (.tie t j ::ₘ S)

variable {w Y t j X S} {S' : Multiset (Step ι G)} {u i : ι}

theorem holdByChance_zero : w.HoldByChance Y t j X 0 := ⟨by simp, by simp, by simp, by simp [tieChance, jumpChance]⟩

namespace HoldByChance

theorem mono (h : w.HoldByChance Y t j X S) (le : S' ≤ S) : w.HoldByChance Y t j X S' :=
  ⟨fun e he => h.onY e (Multiset.mem_of_le le he), fun e he => h.onX e (Multiset.mem_of_le le he),
    Multiset.nodup_of_le le h.nodup, fun T hT => h.rare T (hT.trans le)⟩

private theorem cons (h : w.HoldByChance Y t j X S) {e : Step ι G} (new : e ∉ S) (onY : e.OnY Y)
    (onX : e.OnX X (w.offset t j X)) {n : ℕ} (large : halfSize G H ≤ n)
    (costs : ∀ T ≤ S, w.tieChance (e ::ₘ T) * w.jumpChance Y t j (e ::ₘ T) = w.tieChance T * w.jumpChance Y t j T / n) :
    w.HoldByChance Y t j X (e ::ₘ S) := by
  classical
  refine ⟨Multiset.forall_mem_cons.2 ⟨onY, h.onY⟩, Multiset.forall_mem_cons.2 ⟨onX, h.onX⟩, h.nodup.cons new, fun T le => ?_⟩
  by_cases mem : e ∈ T
  · obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem mem
    rw [Multiset.cons_le_cons_iff] at le
    rw [costs T le, Multiset.card_cons, pow_succ, div_eq_mul_inv]
    exact mul_le_mul (h.rare T le) (inv_anti₀ (Nat.cast_pos.2 halfSize_pos) (Nat.cast_le.2 large)) (by positivity) (by positivity)
  · exact h.rare T ((Multiset.le_cons_of_notMem mem).1 le)

/-- A new jump is independent of the old steps if a union `R` of clusters separates its two ends and those of no old jump. -/
theorem jump (h : w.HoldByChance Y t j X S) {ε : Bool} {v : G} (holds : X i = v * w.offset t j X ε) (R : ι → Prop)
    (closed : ∀ i i', w.Tied Y t i i' → (R i ↔ R i')) (moves : R i) (stays : ¬R (anchor t j ε))
    (old : ∀ ε i v, .jump ε i v ∈ S → (R i ↔ R (anchor t j ε))) : w.HoldByChance Y t j X (.jump ε i v ::ₘ S) := by
  refine h.cons (fun mem => stays ((old _ _ _ mem).1 moves)) trivial holds halfSize_le_left fun T le => ?_
  rw [mul_div_assoc]
  refine congrArg₂ _ (by simp [tieChance, Step.OnY]) (Eq.trans ?_
    ((movable_placements closed).pr_equation_and (fun δ X => forall₂_congr ?_) moves stays (v * (w.r (anchor t j ε))⁻¹)))
  · simp only [jumpChance, Multiset.forall_mem_cons, mul_assoc]
    rfl
  · rintro (_ | ⟨ε, i, v⟩) he
    · rfl
    · simpa only [Step.OnX, offset, one_mul, mul_assoc] using
        move_tie (old ε i v (Multiset.mem_of_le le he)) 1 (v * (w.r (anchor t j ε))⁻¹) δ X

/-- A new tie is independent of the old steps if a set `R` of values of `r` separates its two ends and those of no old tie. -/
theorem tie (h : w.HoldByChance Y t j X S) (holds : Y u = Y i) (R : G → Prop) (moves : R (w.r u)) (stays : ¬R (w.r i))
    (old : ∀ u i, .tie u i ∈ S → (R (w.r u) ↔ R (w.r i))) : w.HoldByChance Y t j X (.tie u i ::ₘ S) := by
  refine h.cons (fun mem => stays ((old _ _ mem).1 moves)) holds trivial halfSize_le_right fun T le => ?_
  have movable : Movable (nextWords w.b w.r) fun i => R (w.r i) := movable_nextWords _ fun _ _ e h => e ▸ h
  rw [mul_div_right_comm]
  refine congrArg₂ _ (Eq.trans ?_ (movable.pr_equation_and (fun δ Y => forall₂_congr ?_) moves stays 1))
    (by simp [jumpChance, Step.OnX])
  · simp only [tieChance, Multiset.forall_mem_cons, one_mul]
    rfl
  · rintro (⟨u, i⟩ | _) he
    · simpa only [Step.OnY, one_mul] using move_tie (R := fun i => R (w.r i)) (old u i (Multiset.mem_of_le le he)) 1 1 δ Y
    · rfl

/-- **Lemma 6.9.** Let the old ties lie among queries `U` with distinct values of `r`, and let none of them leave the part
`A` of `U`. Then a tie that does leave `A` is independent of them, even if it leads to a query that is related to one in
`U`. -/
theorem tie_leaving (h : w.HoldByChance Y t j X S) (distinct : Distinct w.r Y) (holds : Y u = Y i) {U A : Set ι}
    (unrelated : Set.InjOn w.r U) (sub : A ⊆ U) (inside : u ∈ A) (outside : i ∉ A)
    (old : ∀ u i, .tie u i ∈ S → u ∈ U ∧ i ∈ U ∧ (u ∈ A ↔ i ∈ A)) : w.HoldByChance Y t j X (.tie u i ::ₘ S) := by
  have moved {v} (hv : v ∈ U) : (∃ k ∈ A, Y k = Y u ∧ w.r k = w.r v) ↔ v ∈ A ∧ Y v = Y u :=
    ⟨fun ⟨k, hk, eY, er⟩ => unrelated (sub hk) hv er ▸ ⟨hk, eY⟩, fun ⟨hv, e⟩ => ⟨v, hv, e, rfl⟩⟩
  refine h.tie holds (fun x => ∃ k ∈ A, Y k = Y u ∧ w.r k = x) ⟨u, inside, rfl, rfl⟩
    (fun ⟨k, hk, eY, er⟩ => outside (distinct.eq er (eY.trans holds) ▸ hk)) fun v v' mem => ?_
  obtain ⟨hv, hv', same⟩ := old v v' mem
  simp only [moved hv, moved hv', same, show Y v = Y v' from h.onY _ mem]

end HoldByChance

variable (w t j)

theorem ex_pr_holdByChance_le (S : Multiset (Step ι G)) :
    ((nextWords w.b w.r).ex fun Y => (w.placements Y t).pr fun X => w.HoldByChance Y t j X S) ≤
      (halfSize G H : ℝ)⁻¹ ^ S.card := by
  have price : 0 ≤ (halfSize G H : ℝ)⁻¹ ^ S.card := by positivity
  calc _ ≤ (nextWords w.b w.r).ex fun Y => 𝟙[∀ e ∈ S, e.OnY Y] * ((halfSize G H : ℝ)⁻¹ ^ S.card / w.tieChance S) := by
        refine Law.ex_mono_support _ fun Y hY => ?_
        by_cases possible : ∃ X, w.HoldByChance Y t j X S
        · obtain ⟨X, h⟩ := possible
          have pos : 0 < w.tieChance S := Law.pr_pos_iff.2 ⟨Y, hY, h.onY⟩
          rw [ind_pos h.onY, one_mul]
          exact (Law.pr_mono _ fun _ h => h.onX).trans ((le_div_iff₀' pos).2 (h.rare S le_rfl))
        · rw [Law.pr_eq_zero _ (not_exists.1 possible)]
          exact mul_nonneg (ind_nonneg _) (div_nonneg price (Law.pr_nonneg _ _))
    _ ≤ _ := by
        rw [Law.ex_mul_const, ex_ind, mul_div_left_comm]
        exact mul_le_of_le_one_right price (div_self_le_one _)

/-- **The union bound over a family of witnesses.** -/
theorem ex_pr_occurs_le (P : Family (Step ι G)) :
    ((nextWords w.b w.r).ex fun Y => (w.placements Y t).pr fun X => w.Occurs Y t j X P) ≤
      weight (halfSize G H) P / halfSize G H :=
  calc _ ≤ (nextWords w.b w.r).ex fun Y => ∑ S : Finset (Step ι G),
          (w.placements Y t).pr fun X => S.val ∈ P ∧ w.HoldByChance Y t j X (.tie t j ::ₘ S.val) :=
        Law.ex_mono _ fun _ => le_trans (Law.pr_mono _ fun _ ⟨S, hS, h⟩ => ⟨⟨S, h.nodup.of_cons⟩, hS, h⟩) (Law.pr_exists_le _ _)
    _ ≤ _ := by
        simp only [Law.ex_sum, pr_const_and, Law.ex_const_mul, weight, sum_div, mul_div_assoc]
        exact sum_le_sum fun S _ => ind_mul_le_ind_mul fun _ => (w.ex_pr_holdByChance_le t j _).trans_eq
          (by rw [Multiset.card_cons, pow_succ]; rfl)

end Words
end LubyRackoffSix
