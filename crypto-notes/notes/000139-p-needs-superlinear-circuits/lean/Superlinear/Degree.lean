import Superlinear.Degree.Transposition
import Superlinear.Degree.Digits

/-! # Restoring the degree with translations (Section 13)

A static network of degree `2 ^ v` is a bundled sum, except for a test of many translations (`Degree/Transposition`). If
translations are cheap, this test is very close to a small array sum (`Degree/Translating`). The error does no harm once
the tensors have been expanded in binary (`Degree/Digits`).

The paper combines the approximate translations within a bundle by Sherstov's robust polynomial (Lemma 13.3), and it
describes the result as a factor graph (Lemma 13.2). Neither is needed here. In a bundled sum each position of a bundle
is a site of its own, so compaction combines all the translations at once. The address length is `v` here and `3v` in
the paper. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Transposition
set_option synthInstance.maxSize 2048
variable {v κ : ℕ}

/-- The nodes, the wires and the names each need at most one bundle for each port. -/
theorem Transposition.card_bundle_le {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]
    {N : Network G Δ} {n : ℕ} (few : Fintype.card N.Node ≤ n) (n0 : 0 < n) (degree : N.DegreeAtMost (2 ^ v)) :
    Fintype.card (Bundle N v) ≤ 3 * (n * 2 ^ v) := by
  have nodes := Nat.mul_le_mul_right (2 ^ v) few
  have wires := degree.card_wire
  have names : v ≤ n * 2 ^ v := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ n0)
  lengths
  omega

/-- **Lemma 13.1.** Take a static network with `n` nodes at each site, degree `2 ^ v`, load `2 ^ u` and values 0, 1 and
-1. If `n` is large, the network is a bundled sum `F` with `4 * κ + 3` bundles for each port, up to a power of two and
an error that is exponentially small in the number of bits at all ports. -/
theorem TestsTranslations.degree_reduction (cheap : TestsTranslations v κ) :
    ∃ c, ∀ (k u n r : ℕ) (Δ : Type) [Bits Δ] (A : Translations (Word (k + v)) Δ) (N : Network (Word (k + v)) Δ),
      Fintype.card N.Node ≤ n → 2 ^ (c + u + k) ≤ n → N.DegreeAtMost (2 ^ v) → N.IsStatic (2 ^ u) →
      (∀ x, Reads r (N.tensor x)) → (∀ x δ z, HasHeight 0 (N.tensor x δ z)) →
      ∃ F, IsBundledSum (A.restrict (remaining (joinSites k v))) (2 ^ (v + u)) ((4 * κ + 3) * (n * 2 ^ v)) r F ∧
        ∃ e ≤ (4 * κ + 3) * (n * 2 ^ v) * 2 ^ (v + u + k),
          ∀ δ, |N.contraction A δ - F δ / 2 ^ e| ≤ 1 / 2 ^ (n * 2 ^ v * 2 ^ (v + u + k)) := by
  obtain ⟨c, cheap⟩ := cheap
  refine ⟨c + v, fun k u n r Δ _ A N few many degree static reads values => ?_⟩
  obtain ⟨port, distinct⟩ := Network.DegreeAtMost.nonempty_ports (N := N) (Word v) (by rwa [card_word])
  have positions : Fintype.card ((Word v × Word u) × Word k) = 2 ^ (v + u + k) := by lengths; ring
  have bundles := card_bundle_le few ((Nat.two_pow_pos _).trans_le many) degree
  -- We pay for four times as many translations as there are, which raises the error to the fourth power.
  obtain ⟨test, isSum, close⟩ := cheap ((Word v × Word u) × Word k) N.Node (4 * n) (by omega) <| by
    have : 2 ^ c * 2 ^ (v + u + k) ≤ 2 ^ (c + v + u + k) := by compare_exponents
    rw [positions]
    omega
  rw [positions] at close
  -- Applied to the diagonals and multiplied by `2 ^ e`, the test is the circuit of the bundled sum.
  obtain ⟨e, he, count⟩ := (isSum.comp (B := arrays _ _) (diagonals_wiring N (joinSites k v) port)
    (diagonals_commute N _ port)).mono (t := (4 * κ + 3) * (n * 2 ^ v)) (by linarith [Nat.zero_le (n * 2 ^ v)])
  have tables := table_values (B := Word u) N (joinSites k v) port A values
  refine ⟨fun δ => ∑ Y, 2 ^ e * test (diagonals N (joinSites k v) port Y) * allTables N (joinSites k v) port A δ Y,
    ?bundled, e, positions ▸ he, fun δ => ?error⟩
  case bundled =>
    exact ⟨Word v × Word u, Bundle N v, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
      table N (joinSites k v) port A, by lengths; ring, bundles.trans (Nat.mul_le_mul_right _ (by omega)), count,
      table_reads N _ port A reads, tables, fun _ => rfl⟩
  case error =>
    rw [contraction_eq (B := Word u) N (joinSites k v) port A distinct (by rwa [card_word]), Finset.sum_div]
    refine error_of_sum (a := 4 * n * 2 ^ v * 2 ^ (v + u + k)) (fun Y => ?_) ?_
    · -- The tables do not magnify the error of a term,
      rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity), ← sub_mul, abs_mul, abs_sub_comm]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (close _)
      simpa [allTables] using (HasHeight.prod (S := univ) fun b _ => .prod (S := univ) fun j _ =>
        tables j (A.act (joinSites k v (0, b)) δ) fun x => Y (x, b) j).2
    · -- and the sum over the contents of the bundles uses up three quarters of the accuracy.
      rw [len_fun, len_fun, len_F2, positions]
      linarith [Nat.mul_le_mul_left (2 ^ (v + u + k)) bundles]

/-- **The last step of a stage**: expand the tensors in binary, and reduce the degree. -/
theorem TestsTranslations.degree_can_be_restored {j : ℕ} (cheap : TestsTranslations v κ)
    (overhead : 4 * κ + 3 ≤ 2 ^ j) : DegreeCanBeRestored v j := by
  obtain ⟨c₀, reduce⟩ := cheap.degree_reduction
  -- The steps below cost `48 * f.h + 72` in all.
  refine ⟨c₀ + 72, fun f k m u c g thick many short affords accuracy easy Δ _ A N few degree static tame => ?_⟩
  have height : c * (2 ^ f.h) ^ 2 < 2 ^ (3 * f.h) :=
    (Nat.mul_lt_mul_of_pos_right (thick.trans_lt Nat.lt_two_pow_self) (by positivity)).trans_le (le_of_eq (by ring))
  suffices digits : Easy f.budget (A.withArray _) (g + 12) (fun _ => True)
      ((N.digits (3 * f.h)).contraction (A.withArray _)) from
    (N.easy_of_digits few tame.height height affords f.counters digits).mono (by rw [Nat.add_mul]; omega)
  obtain ⟨F, bundled, e, he, close⟩ := reduce k u (2 ^ m) _ _ (A.withArray _) (N.digits (3 * f.h)) few two_pow_le degree
    (fun e x => static e x.1) (N.digits_reads tame.tensor_reads) fun _ _ _ => hasHeight_signedDigit _ _
  have bundles : (4 * κ + 3) * (2 ^ m * 2 ^ v) ≤ 2 ^ (j + (m + v)) :=
    (Nat.mul_le_mul_right _ overhead).trans (by compare_exponents)
  have exponent : e ≤ 1 * 2 ^ f.budget.w :=
    calc e ≤ 2 ^ (j + (m + v)) * 2 ^ (v + u + k) := he.trans (Nat.mul_le_mul_right _ bundles)
      _ ≤ 2 ^ m * 2 ^ (k + v) * 2 ^ (3 * f.h) := by compare_exponents
      _ ≤ f.budget.unit * 2 ^ (3 * f.h) := Nat.mul_le_mul_right _ affords.nodes
      _ ≤ 1 * 2 ^ f.budget.w := f.counters.trans (Nat.one_mul _).ge
  -- The bundled sum is easy. It stays so after the division by `2 ^ e`, over the old sites, and with the error.
  have scaled := (easy _ _ F (bundled.mono bundles le_rfl)).div_two_pow affords.sites.fewer exponent
  exact (scaled.of_restrict (remaining_injective _)).approx fun x =>
    (close x).trans (smaller_error (accuracy.trans (by compare_exponents)))

end Superlinear
