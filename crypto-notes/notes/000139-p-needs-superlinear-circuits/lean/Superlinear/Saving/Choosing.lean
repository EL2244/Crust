import Superlinear.Saving.Bounds
import Superlinear.Saving.Pair
import Superlinear.Sums.Counters

/-! # Choosing among several networks by their energy (operation O11)

Twice in a saving step we have several networks with the same value, and know only that for all data one of them has a
low energy. Which one it is depends on the data at all sites. Counters add up the energies and tell us, and each answer
is treated as a separate case. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-! ## Local sums -/

section
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

/-- The number `total` is a sum of one number `q` from each site. Computing these numbers takes `g` units of
bookkeeping, and their sum fits in a counter. -/
def Budget.IsLocalSum (t : Budget) (A : Translations G Δ) (g : ℕ) (total : Δ → ℕ) : Prop :=
  ∃ (q : Δ → ℕ) (s : ℕ), (total = fun δ => ∑ a, q (A.act a δ)) ∧ (∀ δ, total δ < 2 ^ (2 * t.w)) ∧
    HasCirc (fun δ => bin (2 * t.w) (q δ)) s ∧ s * Fintype.card G ≤ g * t.unit

variable {t : Budget} {A : Translations G Δ} {g g' : ℕ} {θ : ℝ} {F : Δ → ℝ}

theorem Budget.IsLocalSum.mono {total : Δ → ℕ} (h : t.IsLocalSum A g total) (le : g ≤ g') :
    t.IsLocalSum A g' total := by
  obtain ⟨q, s, sum, fits, circuit, cost⟩ := h
  exact ⟨q, s, sum, fits, circuit, cost.trans (Nat.mul_le_mul_right _ le)⟩

/-- The data on which a local sum is small may be treated as a separate case, at a constant factor in cost. -/
theorem Easy.or_small {total : Δ → ℕ} {P : Δ → Prop} (sites : t.Allows G) (g_pos : 0 < g) (θ_nonneg : 0 ≤ θ)
    (isLocal : t.IsLocalSum A g total) (small : Easy t A g (fun δ => total δ ≤ θ) F) (other : Easy t A g P F) :
    Easy t A (85 * g) (fun δ => total δ ≤ θ ∨ P δ) F := by
  obtain ⟨q, s, rfl, fits, circuit, cost⟩ := isLocal
  refine (Easy.cases (g := g) sites circuit cost fits ⌊θ⌋₊ ?below ?above).mono (by omega)
  case below => exact small.weaken le_rfl fun δ h => ⟨(Nat.le_floor_iff θ_nonneg).1 h.2, rfl⟩
  case above => exact other.weaken le_rfl fun δ h => ⟨h.1.resolve_left fun low => h.2.not_ge (Nat.le_floor low), rfl⟩

/-- Several local sums are tried one after the other. -/
theorem Easy.of_some_small {ι : Type} [Fintype ι] [Nonempty ι] {total : ι → Δ → ℕ} (sites : t.Allows G) (g_pos : 0 < g)
    (θ_nonneg : 0 ≤ θ) (isLocal : ∀ i, t.IsLocalSum A g (total i)) (each : ∀ i, Easy t A g (fun δ => total i δ ≤ θ) F) :
    Easy t A (85 ^ Fintype.card ι * g) (fun δ => ∃ i, total i δ ≤ θ) F := by
  classical
  suffices tried : ∀ S : Finset ι, Easy t A (85 ^ S.card * g) (fun δ => ∃ i ∈ S, total i δ ≤ θ) F from
    (tried univ).weaken le_rfl fun δ some => ⟨some.imp fun i low => ⟨mem_univ i, low⟩, rfl⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact (each (Classical.arbitrary ι)).weaken (by simp) (by simp)
  | insert i S new ih =>
    have grown : g ≤ 85 ^ S.card * g := Nat.le_mul_of_pos_left g (Nat.pow_pos (by omega))
    refine (or_small sites (g_pos.trans_le grown) θ_nonneg ((isLocal i).mono grown) ((each i).mono grown) ih).weaken ?_
      fun δ some => ⟨by simpa only [mem_insert, exists_eq_or_imp] using some, rfl⟩
    rw [card_insert_of_notMem new, pow_succ', Nat.mul_assoc]

end

/-! ## The energy is a local sum -/

variable {k D wires y c g : ℕ} {Δ : Type} [Bits Δ] {f : Frame} {A : Translations (Word k) Δ}

/-- The energy, with a weight on each wire. -/
def Network.weightedEnergy (N : Network (Word k) Δ) (A : Translations (Word k) Δ) (weight : N.Wire → ℕ) (δ : Δ) : ℕ :=
  ∑ a, ∑ e, weight e * N.load e (A.act a δ) ^ 2

theorem Network.weightedEnergy_one (N : Network (Word k) Δ) (δ : Δ) :
    N.weightedEnergy A (fun _ => 1) δ = N.energy A δ := by
  simp only [weightedEnergy, energy, Nat.one_mul]

/-- The bookkeeping is enough to count the energy of networks with `2 ^ dim` sites and this number of wires in all. -/
structure Frame.CanCount (f : Frame) (dim wires least cost : ℕ) : Prop where
  sites : f.budget.Allows (Word dim)
  wires_le : wires ≤ 64 * f.budget.unit
  /-- The stage began with thick wires: `f.h` reaches the constant `least`. This gives the paper's (Short numbers). -/
  thick : least ≤ f.h
  /-- Counting costs a multiple of `f.h`, which is then only a constant factor. -/
  cost_ge : f.h ≤ cost

theorem Frame.CanCount.mono {k' least least' g' : ℕ} (h : f.CanCount k wires least g) (dim : k' ≤ k := by omega)
    (thick : least' ≤ least := by omega) (cost : g ≤ g' := by omega) : f.CanCount k' wires least' g' :=
  ⟨h.sites.fewer dim, h.wires_le, thick.trans h.thick, h.cost_ge.trans cost⟩

/-- The constant for counting a weighted energy, in a network with the tameness `c`. Its first part bounds the constant
factor in the energy of a wire. The second pays for a table of these energies, and the third for adding them up. -/
def countingCost (c : ℕ) : ℕ := totalWeight * c ^ 2 + 64 * (2 ^ c * (c + 6)) + 990

theorem countingCost_pos (c : ℕ) : 0 < countingCost c := Nat.succ_pos _

/-- A load reads only a bounded number of bits. So, unlike in the paper, the energy of a wire need not be guessed: a
small table computes it. -/
theorem Network.Bounded.isLocalSum {N : Network (Word k) Δ} {weight : N.Wire → ℕ} (bounded : N.Bounded f D wires y c)
    (counts : f.CanCount k wires (countingCost c) g) (weights : ∀ e, weight e ≤ totalWeight) :
    f.budget.IsLocalSum A (countingCost c * f.h) (N.weightedEnergy A weight) := by
  have few := bounded.wires_le.trans counts.wires_le
  have thick := counts.thick
  unfold countingCost at thick ⊢
  -- The weighted energy of one wire has at most `3 * f.h` bits.
  have short (e δ) : weight e * N.load e δ ^ 2 < 2 ^ (3 * f.h) :=
    calc _ ≤ totalWeight * (c * 2 ^ f.h) ^ 2 :=
          Nat.mul_le_mul (weights e) (Nat.pow_le_pow_left (bounded.isTame.load_le e δ) 2)
      _ = totalWeight * c ^ 2 * (2 ^ f.h) ^ 2 := by ring
      _ < 2 ^ f.h * (2 ^ f.h) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self) (by positivity)
      _ = _ := by ring
  have table (e) : HasCirc (fun δ => bin (3 * f.h) (weight e * N.load e δ ^ 2)) (2 ^ c * ((c + 6) * f.h)) := by
    refine ((bounded.isTame.load_reads e).map fun n => bin (3 * f.h) (weight e * n ^ 2)).hasCirc.mono ?_
    rw [len_word]
    exact Nat.mul_le_mul_left _ (by linarith [Nat.le_mul_of_pos_right c (by omega : 0 < f.h)])
  have circuit : HasCirc (fun δ => bin (2 * f.budget.w) (∑ e, weight e * N.load e δ ^ 2)) _ :=
    (Circ.bin_sum_num (HasCirc.pi_const table)).congr fun δ => by simp only [num_bin (short _ _)]
  refine ⟨_, _, rfl, fun δ => ?fits, circuit, ?cost⟩
  case fits =>
    have long : 2 ^ 7 ≤ 2 ^ f.budget.w := (Nat.pow_le_pow_right two_pos (by omega)).trans
      ((Nat.le_mul_of_pos_left _ f.budget.unit_pos).trans f.counters)
    refine (sum_le_card_nsmul _ _ _ fun a _ => sum_le_card_nsmul _ _ _ fun e _ => (short e _).le).trans_lt ?_
    simp only [smul_eq_mul, card_univ, card_word, Nat.two_mul, pow_add 2 f.budget.w]
    linarith [Nat.mul_le_mul_right (2 ^ (3 * f.h)) few, f.counters, Nat.mul_le_mul_right (2 ^ f.budget.w) long]
  case cost =>
    have counters := Nat.mul_le_mul_left f.h (Easy.counter_costs counts.sites).2.1
    rw [card_word] at counters ⊢
    linarith [Nat.mul_le_mul_left f.h few, Nat.mul_le_mul_left (2 ^ c * ((c + 6) * f.h)) few,
      Nat.zero_le (totalWeight * c ^ 2 * f.h * f.budget.unit)]

/-- **Choosing a network.** Suppose that `F` is easy wherever a given one of the networks `N i` has a low weighted
energy. Then, at a constant factor in cost, it is easy wherever any of them has. -/
theorem Easy.of_some_low_energy {ι : Type} [Fintype ι] [Nonempty ι] {θ : ℝ} {F : Δ → ℝ} (N : ι → Network (Word k) Δ)
    (weight : ∀ i, (N i).Wire → ℕ) (counts : f.CanCount k wires (countingCost c) g)
    (bounded : ∀ i, (N i).Bounded f D wires y c) (weights : ∀ i e, weight i e ≤ totalWeight) (θ_nonneg : 0 ≤ θ)
    (each : ∀ i, Easy f.budget A g (fun δ => (N i).weightedEnergy A (weight i) δ ≤ θ) F) :
    Easy f.budget A (85 ^ Fintype.card ι * (countingCost c * g))
      (fun δ => ∃ i, (N i).weightedEnergy A (weight i) δ ≤ θ) F :=
  have g_pos : 0 < g := (countingCost_pos c).trans_le (counts.thick.trans counts.cost_ge)
  of_some_small counts.sites (Nat.mul_pos (countingCost_pos c) g_pos) θ_nonneg
    (fun i => ((bounded i).isLocalSum counts (weights i)).mono (Nat.mul_le_mul_left _ counts.cost_ge))
    fun i => (each i).mono (Nat.le_mul_of_pos_left g (countingCost_pos c))

end Superlinear
