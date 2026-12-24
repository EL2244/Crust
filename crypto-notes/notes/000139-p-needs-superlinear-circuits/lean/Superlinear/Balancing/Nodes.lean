import Superlinear.Balancing.Round
import Superlinear.Halving.Steps

/-! # Evening out the loads of the nodes (Lemma 12.1)

Each round of `Balancing/Round.lean` halves the number of unsettled nodes, and adds `n` settled ones. It needs a
selection of the heavy nodes. We do not compute one, but sum over all selections with signs that add up to 1. After `i`
rounds, `2 ^ i * n` nodes have become `(i + 1) * n`, and the bound on the load of a node has grown only by a
constant factor.

The paper ends by truncating the loads (operation O8), so that the bound holds for all data. We need not, because we
speak only of the data for which it holds. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network BalancingRound

/-- **A selection may be assumed.** Let `s` gates decide whether a node is marked, and let few nodes be marked. To show
that `F` is easy, we may suppose that the data include a selection of the marked nodes. The cost is that of the eight
new bits of each node and of the gates that compute the sign. -/
theorem BalancingRound.easy_of_selection {G Δ J : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]
    [Fintype J] [DecidableEq J] {t : Budget} {A : Translations G Δ} {n m s g : ℕ} (R : BalancingRound J G n m)
    {marked : J → Δ → Prop} {P : Δ → Prop} {F : Δ → ℝ} (circuit : ∀ j, HasCirc (marked j) s)
    (sparse : ∀ δ, P δ → ∀ set : Finset (J × G), (∀ v ∈ set, marked v.1 (A.act v.2 δ)) →
      sparsity * set.card ≤ m * n * Fintype.card G)
    (few : Fintype.card J ≤ 2 * (m * n)) (pos : 0 < m * n) (affords : n * Fintype.card G ≤ t.unit)
    (easy : Easy t (A.withArray (J → Word 8)) g (fun x => P x.1 ∧ R.Selects (fun v => marked v.1 (A.act v.2 x.1)) x.2)
      fun x => F x.1) :
    Easy t A (g + m * (2 * s + 13000) + m * 16) P F := by
  have nodes := Nat.mul_le_mul_left m affords
  have unsettled := Nat.mul_le_mul_right (Fintype.card G) few
  -- Multiply by the sign of the selection, which vanishes unless it selects the marked nodes,
  have signed := easy.mul (g' := m * (2 * s + 13000)) (isArrayCount_selectionSign R.offset R.degree A circuit) <| by
    linarith [Nat.le_mul_of_pos_left (Fintype.card G) pos, Nat.mul_le_mul_left s nodes, Nat.mul_le_mul_left s unsettled,
      Nat.zero_le (m * t.unit)]
  -- and sum over all selections.
  refine (signed.sum (g' := m * 16) (by lengths; linarith)).weaken le_rfl fun δ holds =>
    ⟨fun p nonzero => ⟨holds, of_selectionSign_ne_zero nonzero⟩, ?_⟩
  have : DecidablePred fun v : J × G => marked v.1 (A.act v.2 δ) := Classical.decPred _
  have signs := @Concentrates.sum_sign _ _ _ inferInstance _ _ R.concentrates _ this
    (sparse δ holds _ fun _ member => (mem_filter.1 member).2)
  simp only [← sum_mul]
  refine (one_mul _).symm.trans (congrArg (· * _) (signs.symm.trans ?_))
  exact Fintype.sum_equiv ⟨fun p a j => p (j, a), fun p v => p v.2 v.1, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- What the rounds aim at. Networks of this size are easy on the data for which no node has more than `nodeLoad`
bits. -/
def Frame.EvenAreEasy (f : Frame) (dim nodes degree load nodeLoad tame cost : ℕ) : Prop :=
  ∀ (Δ : Type) [Bits Δ] (A : Translations (Word dim) Δ) (N : Network (Word dim) Δ),
    Fintype.card N.Node ≤ nodes → N.DegreeAtMost degree → (∀ e δ, N.load e δ ≤ load) → N.Tame (2 ^ f.h) f.r tame →
    Easy f.budget A cost (fun δ => ∀ a u, N.nodeLoad A u (A.act a δ) ≤ nodeLoad) (N.contraction A)

/-- The state between two rounds. There are `2 ^ k` sites, and a wire has at most `y` bits. The total load would fill
`n` nodes of `M` bits at each site, and there are still `excess` times as many unsettled nodes. Such networks are easy
on the data for which their loads are within the limits. -/
def Frame.PartlySettledAreEasy (f : Frame) (k n y M : ℕ) (excess settled degree tame cost : ℕ) : Prop :=
  ∀ (Δ S J : Type) [Bits Δ] [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] (A : Translations (Word k) Δ)
    (N : Network (Word k) Δ) (name : S ⊕ J ≃ N.Node), Fintype.card S ≤ settled → Fintype.card J ≤ excess * n →
    HasDegrees N name excess degree → (∀ e δ, N.load e δ ≤ y) → N.Tame (2 ^ f.h) f.r tame →
    Easy f.budget A cost (fun δ => N.totalLoad A δ ≤ n * 2 ^ k * M ∧ WithinLimits N A name M δ) (N.contraction A)

/-- One round halves the excess. -/
theorem balancing_round {m : ℕ} (m0 : 0 < m) (c : ℕ) :
    ∃ c' g', ∀ {f : Frame} {k n y M s D g : ℕ}, 4 * 2 ^ k ≤ n → f.budget.Affords k n →
      f.PartlySettledAreEasy k n y M (excess := m) (settled := s + n) (degree := 2 ^ 13 * D) (tame := c') (cost := g) →
      f.PartlySettledAreEasy k n y M (excess := 2 * m) (settled := s) (degree := D) (tame := c) (cost := g + g') := by
  refine ⟨(2 * m + 64) * (82 * c + 16), m * (2 * (2 ^ (c * c) * (c * c + 2)) + 13000) + m * 16, ?_⟩
  intro f k n y M s D g many affords easy Δ S J _ _ _ _ _ A N name settled unsettled degrees loads tame
  rw [Nat.mul_assoc] at unsettled
  obtain ⟨R⟩ := BalancingRound.nonempty (G := Word k) m0 unsettled (by rwa [card_word])
  -- The network after the round is easy wherever its loads are within the limits.
  have after := easy _ (S ⊕ Fin n) (Fin (m * n)) (A.withArray _) (R.result N A name) (.refl _) (by simpa using settled)
    (by simp) (R.result_degree N A name degrees) (R.result_load_le N A name loads) (R.result_tame N A name tame f.r_pos)
  -- They are, for any selection of the heavy nodes.
  rw [← Nat.add_assoc]
  refine R.easy_of_selection (hasCirc_heavy N A name tame m M)
    (fun δ light => few_heavy N A name (by rw [card_word]; exact light.1)) unsettled
    (Nat.mul_pos m0 (lt_of_lt_of_le (by positivity) many)) (by rw [card_word]; exact affords.nodes) ?_
  exact after.weaken le_rfl fun x ⟨⟨light, limits⟩, selects⟩ =>
    ⟨⟨(R.result_totalLoad N A name x).trans_le light, R.result_withinLimits N A name m0 limits selects⟩,
      (R.result_contraction N A name x).symm⟩

/-- When there is no excess, settled and unsettled nodes can be treated alike. -/
theorem Frame.EvenAreEasy.no_excess {f : Frame} {k n y M s D c g : ℕ}
    (easy : f.EvenAreEasy k (s + n) D y (4 * sparsity * M) c g) : f.PartlySettledAreEasy k n y M 1 s D c g := by
  intro Δ S J _ _ _ _ _ A N name settled unsettled degrees loads tame
  have few : Fintype.card N.Node ≤ s + n := by rw [← Fintype.card_congr name, Fintype.card_sum]; omega
  have degree : N.DegreeAtMost D := fun u => by
    obtain ⟨u, rfl⟩ := name.surjective u
    exact (degrees u).trans (by cases u <;> simp)
  refine (easy Δ A N few degree loads tame).weaken le_rfl fun δ limits => ⟨fun a u => ?_, rfl⟩
  obtain ⟨u | u, rfl⟩ := name.surjective u
  · exact limits.2 a _
  · exact (limits.2 a _).trans (Nat.le_mul_of_pos_left M (Nat.mul_pos (by omega) sparsity_pos))

/-- `i` rounds remove an excess of `2 ^ i`. -/
theorem balancing_rounds (i c : ℕ) :
    ∃ c' g', ∀ {f : Frame} {k n y M s D g : ℕ}, 4 * 2 ^ k ≤ n → f.budget.Affords k n →
      f.EvenAreEasy k (s + (i + 1) * n) (2 ^ (13 * i) * D) y (4 * sparsity * M) c' g →
      f.PartlySettledAreEasy k n y M (2 ^ i) s D c (g + g') := by
  induction i generalizing c with
  | zero => exact ⟨c, 0, fun _ _ easy => Frame.EvenAreEasy.no_excess (by simpa using easy)⟩
  | succ i ih =>
    obtain ⟨c₁, g₁, first⟩ := balancing_round (Nat.two_pow_pos i) c
    obtain ⟨c', g', others⟩ := ih c₁
    refine ⟨c', g' + g₁, fun {f k n y M s D g} many affords easy => ?_⟩
    rw [show s + (i + 1 + 1) * n = s + n + (i + 1) * n by ring,
      show 2 ^ (13 * (i + 1)) * D = 2 ^ (13 * i) * (2 ^ 13 * D) by ring] at easy
    rw [Nat.pow_succ', ← Nat.add_assoc]
    exact first many affords (others many affords easy)

/-- **Lemmas 12.1 and 12.2(b)**, the latter with `2 ^ 13` in place of 576. If the total load would fill `n` of the
`2 ^ i * n` nodes of a site, it fits into `(i + 1) * n` nodes that hold a constant times as much. -/
theorem balance_nodes (i c : ℕ) : ∃ c' g', ∀ {f : Frame} {k n y D g : ℕ}, 4 * 2 ^ k ≤ n → f.budget.Affords k n →
    f.EvenAreEasy (dim := k) (nodes := (i + 1) * n) (degree := 2 ^ (13 * i) * D) (load := y)
      (nodeLoad := 4 * sparsity * (D * y)) (tame := c') (cost := g) →
    f.LightAreEasy (dim := k) (nodes := 2 ^ i * n) (degree := D) (load := y) (total := n * 2 ^ k * (D * y))
      (tame := c) (cost := g + g') := by
  obtain ⟨c', g', rounds⟩ := balancing_rounds i c
  refine ⟨c', g', fun {f k n y D g} many affords easy Δ _ A N few degree loads tame => ?_⟩
  -- At the start all nodes are unsettled.
  have degrees : HasDegrees N (Equiv.emptySum Empty _) (2 ^ i) D := fun | .inr _ => degree _
  have limits (δ : Δ) : WithinLimits N A (Equiv.emptySum Empty _) (D * y) δ := fun
    | _, .inr _ => (sum_le_card_nsmul _ _ y fun _ _ => loads _ _).trans (Nat.mul_le_mul_right y (degree _))
  have all := rounds (s := 0) (M := D * y) (D := D) (y := y) (g := g) many affords (by rwa [Nat.zero_add])
  exact (all Δ Empty N.Node A N _ (by simp) few degrees loads tame).weaken le_rfl
    fun δ light => ⟨⟨light, limits δ⟩, rfl⟩

end Superlinear
