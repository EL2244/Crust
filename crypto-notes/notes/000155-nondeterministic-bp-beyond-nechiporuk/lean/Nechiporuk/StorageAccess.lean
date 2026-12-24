import Nechiporuk.NechiporuksMethod
import Nechiporuk.StorageAccess.LowerBounds
import Nechiporuk.StorageAccess.Cycles
import Nechiporuk.StorageAccess.Rates
import Shared.LinearAlgebra.GrowthTactic

/-!
# The table look-up: the bound is tight, and cycles defeat it (Theorem 6.1)

Write m = 2^b. Without cycles, each of the `m` pairs needs Θ(b√m) edges to read it. With cycles it needs only Θ(√(mb)),
which is Nechiporuk's count.

The lower bounds are in `LowerBounds`, the two branching programs in `LookUp`, and the network with cycles in `Cycles`.
They follow the paper, except that the induced matchings of Lemma 6.3 are written down explicitly. Here we choose the
parameters.
-/

noncomputable section

namespace Nechiporuk

open Filter Real Classical

namespace Storage

/-! ## The sizes of the three constructions -/

/-- Comparing the bits in series costs O(m · b√m). -/
theorem small_program (b : ℕ) : ∃ G : Network _, G.Acyclic ∧ G.size ≤ 22 * (2 ^ b * (b * √(2 ^ b))) ∧
    ∀ x, G.pathCount x = if storageAccess b x then 1 else 0 := by
  obtain ⟨a, c, sum, first, -, second⟩ := exists_balanced_split (b := b) one_pos Nat.one_le_two_pow
  simp only [Nat.cast_one, one_mul, mul_one] at first second
  obtain ⟨G, acyclic, size, count⟩ := exists_series sum
  have one : 1 ≤ √(2 ^ b) := (one_le_pow₀ one_le_two).trans first
  refine ⟨G, acyclic, ?_, count⟩
  calc (G.size : ℝ) ≤ b * (4 * 2 ^ b * (2 ^ c + 3 * 2 ^ a) + 2 * 1 * 2 ^ b) := by exact_mod_cast size
    _ ≤ b * (4 * 2 ^ b * (2 * √(2 ^ b) + 3 * √(2 ^ b)) + 2 * √(2 ^ b) * 2 ^ b) := by gcongr
    _ = _ := by ring

/-- Guessing a bit that differs costs O(m · √(mb)). -/
theorem small_complement {b : ℕ} (pos : 0 < b) : NBP (storageAccess b)ᶜ ≤ 22 * (2 ^ b * √(2 ^ b * b)) := by
  obtain ⟨a, c, sum, first, -, second⟩ := exists_balanced_split pos b.lt_two_pow_self.le
  obtain ⟨G, acyclic, size, accepts⟩ := exists_parallel sum
  generalize √(2 ^ b * b) = w at *
  have bits : b ≤ w := (le_mul_of_one_le_right b.cast_nonneg (one_le_pow₀ one_le_two)).trans first
  calc (NBP (storageAccess b)ᶜ : ℝ) ≤ 4 * 2 ^ b * (2 ^ c + 3 * (b * 2 ^ a)) + 2 * b * 2 ^ b := by
        exact_mod_cast (NBP_le acyclic accepts).trans size
    _ ≤ 4 * 2 ^ b * (2 * w + 3 * w) + 2 * w * 2 ^ b := by gcongr
    _ = _ := by ring

/-- Sharing the trees, by means of cycles, costs O(m · √(mb)) too. -/
theorem small_network : ∀ᶠ b : ℕ in atTop, ∃ G : Network _, G.size ≤ 70 * (2 ^ b * √(2 ^ b * b)) ∧
    ∀ x, (G.subgraph x).Acyclic ∧ G.pathCount x = if storageAccess b x then 1 else 0 := by
  have cheap : ∀ᶠ b : ℕ in atTop, b * 2 ^ (b / 4 + 1) ≤ √(2 ^ b * b) := by growth
  filter_upwards [cheap, eventually_gt_atTop 0] with b connections pos
  obtain ⟨a, c, sum, first, large, second⟩ := exists_balanced_split pos b.lt_two_pow_self.le
  generalize √(2 ^ b * b) = w at *
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast pos
  have bits : b ≤ w := (le_mul_of_one_le_right b.cast_nonneg (one_le_pow₀ one_le_two)).trans first
  have one := b1.trans bits
  -- A quarter of the bits choose the matching. They are taken from the second part.
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le <| (pow_le_pow_iff_right₀ one_lt_two).1 <|
    (le_mul_of_one_le_left (by positivity) b1).trans (connections.trans large)
  obtain ⟨G, size, correct⟩ := exists_cyclic (b := b) (ℓ := b / 4 + 1) (a := a) (c := c) (by omega) (by omega)
  refine ⟨G, ?_, correct⟩
  generalize b / 4 + 1 = ℓ at *
  calc (G.size : ℝ) ≤ 4 * 2 ^ b * (4 * 2 ^ (ℓ + c) + 6 * (b * 2 ^ a) + (b + 1) + b * 2 ^ ℓ) + 2 * b * 2 ^ b := by
        exact_mod_cast size
    _ ≤ 4 * 2 ^ b * (4 * (2 * w) + 6 * w + (w + w) + w) + 2 * w * 2 ^ b := by gcongr
    _ = _ := by ring

end Storage

open Storage

/-! ## Theorem 6.1 -/

/-- **Theorem 6.1(a)**, the lower bound. -/
theorem storage_access_exactly : StorageAccessExactly := fun _ _ _ =>
  le_AP fun P computes => by simpa using P.card_mul_le_size block block_disjoint (le_reads_block P computes)

/-- **Theorem 6.1(a).** -/
theorem storage_access_without_cycles : StorageAccessWithoutCycles := by
  refine ⟨1 / 32, by norm_num, 44, ?_⟩
  have large : ∀ᶠ b : ℕ in atTop, 50 ≤ b * √(2 ^ b) := by growth
  filter_upwards [large, eventually_gt_atTop 0] with b large pos K _
  obtain ⟨rate_ge, rate_le⟩ := (rates pos).1
  have lower (K : Type) [Field K] {size : ℕ} (h : AP K (storageAccess b) ≤ size) :
      1 / 32 * improvedRate (numVariables (storageAccess b)) ≤ size := by
    have exact := (storage_access_exactly K b).trans (Nat.cast_le.2 h)
    linarith [mul_le_mul_of_nonneg_left large (by positivity : (0 : ℝ) ≤ 2 ^ b)]
  obtain ⟨G, acyclic, small, count⟩ := small_program b
  have upper {size : ℕ} (h : size ≤ G.size) : size ≤ 44 * improvedRate (numVariables (storageAccess b)) :=
    (Nat.cast_le.2 h).trans (by linarith)
  simp only [List.forall_mem_cons]
  exact ⟨⟨lower ℚ (AP_rat_le_NBP _),
      upper (NBP_le acyclic fun x => G.accepts_iff_of_unambiguous (G.acyclic_subgraph acyclic x) (count x))⟩,
    ⟨lower (ZMod 2) (AP_two_eq_ParityBP _).le, upper (ParityBP_le acyclic fun x => G.odd_iff_of_unambiguous (count x))⟩,
    ⟨lower K le_rfl, upper (AP_le (G.toArithmetic acyclic K) fun x => G.value_ne_zero_iff_of_unambiguous acyclic (count x))⟩,
    nofun⟩

/-- **Theorem 6.1(c).** -/
theorem storage_access_unambiguously : StorageAccessUnambiguously := by
  refine ⟨280, ?_⟩
  filter_upwards [small_network, eventually_gt_atTop 0] with b ⟨G, small, correct⟩ pos
  exact ⟨G, by linarith [(rates pos).2.1], correct⟩

/-- **Theorem 6.1(b), (c), (d)**, with the matching lower bounds from Nechiporuk's method. -/
theorem storage_access_with_cycles : StorageAccessWithCycles := by
  refine ⟨1 / 16, by norm_num, 560, ?_⟩
  have large : ∀ᶠ b : ℕ in atTop, 2 ≤ √(2 ^ b * b) := by growth
  filter_upwards [small_network, large, eventually_gt_atTop 0] with b ⟨G, small, correct⟩ large pos
  obtain ⟨acyclic, count⟩ := forall_and.1 correct
  obtain ⟨rate_ge, rate_le⟩ := (rates pos).2
  have m0 : (0 : ℝ) ≤ 2 ^ b := by positivity
  replace large := mul_le_mul_of_nonneg_left large m0
  obtain ⟨Y, blocks, sum_ge⟩ := exists_le_nechiporukSum pos
  have lower : 1 / 16 * nechiporukRate (numVariables (storageAccess b)) ≤ nechiporukSum (storageAccess b) Y := by linarith
  have nechiporuk (f) := nechiporuks_bound _ f _ Y blocks
  have upper {size : ℕ} (h : size ≤ 2 * G.size) : size ≤ 560 * nechiporukRate (numVariables (storageAccess b)) :=
    (Nat.cast_le.2 h).trans (by push_cast; linarith)
  have network : RS (storageAccess b) ≤ G.size := RS_le fun x => G.accepts_iff_of_unambiguous (acyclic x) (count x)
  have span (K : Type) [Field K] : SP K (storageAccess b) ≤ 2 * G.size :=
    have ⟨P, computes, size⟩ := G.exists_spanProgram K acyclic count
    (SP_le P computes).trans size
  simp only [List.forall_mem_cons]
  exact ⟨⟨⟨lower.trans (nechiporuk _ _ (by simp)), upper (by omega)⟩,
    ⟨(lower.trans (nechiporukSum_compl _ Y).ge).trans (nechiporuk _ _ (by simp)), by linarith [small_complement pos]⟩,
    ⟨lower.trans (nechiporuk _ _ (by simp)), upper (span _)⟩, nofun⟩, fun K _ => upper (span K)⟩

end Nechiporuk
