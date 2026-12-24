import Shared.Algebra.Codes.Dual
import Shared.Algebra.Codes.Equivalence
import Shared.Algebra.Codes.ReedMuller
import Shared.Algebra.Codes.ReedSolomon
import Shared.Algebra.Fields.Subfields
import Shared.Algebra.MvPolynomial.Cube
import Shared.Algebra.MvPolynomial.Multiplicity
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Subspaces

/-! # Codes, degrees of functions and finite fields

Tests of the distance, rate, list decoding, duals, products and equivalence of codes, of the Reed–Solomon and Reed–Muller
codes, of the degree of a function, and of the finite fields. They give the parameters of known codes, objects that the
definitions reject, agreement with Mathlib's notions, and the values in degenerate cases. -/

noncomputable section

open Finset Matrix

namespace Shared.Sanity.AlgebraCodes

/-! ## Codes -/

section Codes
open LinearCode
variable {ι A F : Type*} [Fintype ι] [DecidableEq A] [Field F] [DecidableEq F]

/-- The weight of a string of bits counts the entries `true`. -/
theorem hammingNorm_bool : hammingNorm ![true, false, true] = 2 ∧ hammingDist ![true, false] ![false, false] = 1 := by decide

/-- The minimum distance is infinite exactly for the codes with fewer than two words. -/
theorem minDist_eq_top_iff {C : Set (ι → A)} : Code.minDist C = ⊤ ↔ C.Subsingleton := by
  simp only [Code.minDist, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_not, Set.Subsingleton]

/-- The zero code has every distance, and its minimum distance is infinite. -/
theorem zero_code (d : ℝ) : (⊥ : LinearCode F ι).DistanceAtLeast d ∧ (⊥ : LinearCode F ι).minDist = ⊤ :=
  ⟨fun _ hc h => absurd hc h, by simp +contextual [LinearCode.minDist, Code.minDist]⟩

/-- The minimum distance is the weight of a lightest nonzero codeword. -/
theorem minDist_eq {C : LinearCode F ι} {d : ℕ} (h : C.DistanceAtLeast d) {c : ι → F} (hc : c ∈ C) (h0 : c ≠ 0)
    (hw : hammingNorm c ≤ d) : C.minDist = d :=
  le_antisymm ((Code.minDist_le hc C.zero_mem h0).trans (by rw [hammingDist_zero_right]; exact_mod_cast hw))
    (LinearCode.le_minDist_iff.2 h)

/-- A nonzero code has no distance above its length. -/
theorem le_card_of_distanceAtLeast {C : LinearCode F ι} {d : ℝ} (h : C.DistanceAtLeast d) (h0 : C ≠ ⊥) :
    d ≤ Fintype.card ι :=
  let ⟨c, hc, ne⟩ := (Submodule.ne_bot_iff _).1 h0
  (h c hc ne).trans (by exact_mod_cast hammingNorm_le_card_fintype)

/-- A word is at distance zero from a code exactly if it is a codeword. -/
theorem distTo_eq_zero_iff {C : Set (ι → A)} {y : ι → A} : Code.distTo C y = 0 ↔ y ∈ C := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, Code.distTo_le_iff]
  simp

/-- The code of all words has rate one. -/
theorem rate_univ [Nonempty ι] [Fintype A] [Nontrivial A] : Code.rate (Set.univ : Set (ι → A)) = 1 := by
  classical
  have : 0 < Real.log (Fintype.card A) := Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [Code.rate, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
  field_simp

/-- A code with one word has rate zero. So has the empty code, by the convention `log 0 = 0`. -/
theorem rate_singleton_and_empty [Fintype A] (c : ι → A) :
    Code.rate ({c} : Set (ι → A)) = 0 ∧ Code.rate (∅ : Set (ι → A)) = 0 := by
  simp [Code.rate]

/-- A code of positive rate has a position, two symbols and two words, so no default value of the logarithm or the
quotient is involved. -/
theorem of_rate_pos [Fintype A] {C : Set (ι → A)} (h : 0 < Code.rate C) :
    0 < Fintype.card ι ∧ 1 < Fintype.card A ∧ 1 < Nat.card C := by
  have log {n : ℕ} (hn : n ≤ 1) : Real.log n = 0 := by interval_cases n <;> simp
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hn
  · simp [Code.rate, Nat.eq_zero_of_not_pos hn] at h
  · simp [Code.rate, log (not_lt.1 hn)] at h
  · rw [Code.rate, log (not_lt.1 hn), zero_div] at h
    exact h.false

/-- List decodability bounds the number of codewords in every Hamming ball. -/
theorem listDecodable_iff {C : Set (ι → A)} {ρ : ℝ} {L : ℕ} :
    Code.ListDecodable C ρ L ↔ ∀ y, {c ∈ C | hammingDist y c ≤ ρ * Fintype.card ι}.encard ≤ L := by
  refine forall_congr' fun y => ⟨fun h => ?_, fun h S hS => ?_⟩
  · by_contra lt
    obtain ⟨T, sub, card⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 lt))
    have fin : T.Finite := Set.finite_of_encard_eq_coe (k := L + 1) (by exact_mod_cast card)
    have := h fin.toFinset fun c hc => sub (fin.mem_toFinset.1 hc)
    rw [fin.encard_eq_coe_toFinset_card] at card
    have : #fin.toFinset = L + 1 := by exact_mod_cast card
    omega
  · have := (Set.encard_le_encard (s := (S : Set (ι → A))) fun c hc => hS c hc).trans h
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

/-- Below half the minimum distance, lists have at most one word. -/
theorem listDecodable_one {C : Set (ι → A)} {d ρ : ℝ} (h : Code.DistanceAtLeast C d) (hρ : 2 * (ρ * Fintype.card ι) < d) :
    Code.ListDecodable C ρ 1 := fun y S hS =>
  card_le_one.2 fun a ha b hb => h.eq_of_close (y := y) (hS a ha).1 (hS b hb).1 (by linarith [(hS a ha).2, (hS b hb).2])

/-- The code of all binary words of length two has three words within relative distance one half of a word, and no more. -/
theorem listDecodable_univ :
    Code.ListDecodable (Set.univ : Set (Fin 2 → Bool)) (1 / 2) 3 ∧
      ¬Code.ListDecodable (Set.univ : Set (Fin 2 → Bool)) (1 / 2) 2 := by
  have half (n : ℕ) : (n : ℝ) ≤ 1 / 2 * Fintype.card (Fin 2) ↔ n ≤ 1 := by simp
  simp only [Code.ListDecodable, half]
  exact ⟨by decide +kernel, by decide +kernel⟩

omit [DecidableEq F] in
/-- The dual code is the complement for the dot product. -/
theorem dual_eq_perp (C : LinearCode F ι) : C.dual = Submodule.perp C := rfl

/-- A code can meet its dual: the binary repetition code of length 2 is its own dual. -/
theorem dual_repetition : (ofGenerator (!![1, 1] : Matrix (Fin 1) (Fin 2) (ZMod 2))).dual = ofGenerator !![1, 1] := by
  ext x
  rw [dual_ofGenerator, mem_ofParityCheck, mem_ofGenerator]
  revert x
  decide

omit [DecidableEq F] [Fintype ι] in
/-- The product of two codes is the span of the coordinatewise products, and the zeroth power consists of the constant
words. -/
theorem mul_eq_span (C D : LinearCode F ι) :
    C * D = Submodule.span F {w | ∃ c ∈ C, ∃ d ∈ D, w = fun i => c i * d i} ∧ C ^ 0 = Submodule.span F {fun _ => 1} := by
  refine ⟨?_, by rw [pow_zero, Submodule.one_eq_span]; rfl⟩
  rw [Submodule.mul_def]
  congr 1
  ext w
  exact ⟨fun ⟨c, hc, d, hd, e⟩ => ⟨c, hc, d, hd, e.symm⟩, fun ⟨c, hc, d, hd, e⟩ => ⟨c, hc, d, hd, e.symm⟩⟩

/-- Over the field with three elements, the spans of `(1, 1)` and `(1, -1)` are monomially equivalent and are not permutation
equivalent. The spans of `(1, 1)` and `(1, 0)` have the same dimension and are not monomially equivalent. -/
theorem equivalence_examples :
    let line (v : Fin 2 → ZMod 3) : LinearCode (ZMod 3) (Fin 2) := Submodule.span _ {v}
    (line ![1, 1]).MonomialEquivalent (line ![1, -1]) ∧ ¬(line ![1, 1]).PermEquivalent (line ![1, -1]) ∧
      ¬(line ![1, 1]).MonomialEquivalent (line ![1, 0]) := by
  simp only [LinearCode.MonomialEquivalent, LinearCode.PermEquivalent, Submodule.mem_span_singleton]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Codes of the same length and dimension need not be equivalent, and distinct codes can be. -/
theorem perm_examples :
    let C := ofGenerator (!![1, 1, 0] : Matrix (Fin 1) (Fin 3) (ZMod 2))
    ¬C.MonomialEquivalent (ofGenerator !![1, 1, 1]) ∧ C.PermEquivalent (ofGenerator !![0, 1, 1]) := by
  simp only [monomialEquivalent_iff_permEquivalent, PermEquivalent, mem_ofGenerator]
  exact ⟨by decide, Equiv.swap 0 2, by decide⟩

/-- Puncturing the even-weight code of length three at one position gives all words, and shortening it gives the repetition
code. -/
theorem puncture_and_shorten :
    let C : LinearCode (ZMod 2) (Fin 3) := .ofParityCheck (of fun (_ : Unit) _ => 1)
    (∀ y, y ∈ C.puncture {0}) ∧ ∀ y, y ∈ C.shorten {0} ↔ y ⟨1, by decide⟩ = y ⟨2, by decide⟩ := by
  simp only [LinearCode.puncture, LinearCode.shorten, LinearCode.mem_restrict, LinearCode.mem_vanishingOn,
    LinearCode.mem_ofParityCheck, Set.mem_singleton_iff, forall_eq]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## Known codes -/

/-- The repetition code has dimension one, and its minimum distance is its length. -/
theorem repetition_code [Nonempty ι] :
    let C : LinearCode F ι := .ofGenerator (of fun (_ : Unit) _ => 1)
    C.dim = 1 ∧ C.minDist = Fintype.card ι := by
  intro C
  have one : (fun _ => 1 : ι → F) ≠ 0 := fun e => one_ne_zero (congrFun e (Classical.arbitrary ι))
  refine ⟨LinearCode.dim_ofGenerator fun x hx => funext fun j => ?_,
    minDist_eq (fun c hc h0 => ?_) (LinearCode.row_mem_ofGenerator _ ()) one hammingNorm_le_card_fintype⟩
  · simpa [vecMul, dotProduct] using congrFun hx (Classical.arbitrary ι)
  · obtain ⟨x, rfl⟩ := LinearCode.mem_ofGenerator.1 hc
    have : x () ≠ 0 := fun e => h0 (by ext; simp [vecMul, dotProduct, e])
    simp [hammingNorm, vecMul, dotProduct, this]

/-- The parity checks of the binary Hamming code: the columns are the numbers from 1 to 7. -/
def hammingChecks : Matrix (Fin 3) (Fin 7) (ZMod 2) := !![1, 0, 1, 0, 1, 0, 1; 0, 1, 1, 0, 0, 1, 1; 0, 0, 0, 1, 1, 1, 1]

/-- The binary Hamming code of length 7. -/
def hamming : LinearCode (ZMod 2) (Fin 7) := ofParityCheck hammingChecks

/-- The Hamming code has minimum distance 3. -/
theorem minDist_hamming : hamming.minDist = 3 := by
  refine le_antisymm ?_ ((LinearCode.le_minDist_iff (d := 3)).2 (distanceAtLeast_natCast_iff.2 ?_))
  · have h := Code.minDist_le (C := (hamming : Set (Fin 7 → ZMod 2))) (x := ![1, 1, 1, 0, 0, 0, 0]) (y := 0)
      (mem_ofParityCheck.2 (by decide)) hamming.zero_mem (by decide)
    rwa [show hammingDist (![1, 1, 1, 0, 0, 0, 0] : Fin 7 → ZMod 2) 0 = 3 by decide] at h
  · simp only [hamming, mem_ofParityCheck]
    decide +kernel

/-- The Hamming code has dimension 4. -/
theorem dim_hamming : hamming.dim = 4 := by
  have h := dim_add_dim_dual hamming
  rw [hamming, dual_ofParityCheck, dim_ofGenerator (by decide +kernel)] at h
  simpa [hamming] using h

/-- The Hamming code has rate 4/7, as a linear code and as a set of words. -/
theorem rate_hamming : hamming.rate = 4 / 7 ∧ Code.rate (hamming : Set (Fin 7 → ZMod 2)) = 4 / 7 := by
  rw [← rate_eq, and_self, LinearCode.rate, dim_hamming]
  norm_num

/-- The dual of the Hamming code, the simplex code, has minimum distance 4. -/
theorem minDist_dual_hamming : hamming.dual.minDist = 4 := by
  rw [hamming, dual_ofParityCheck]
  refine le_antisymm ?_ ((LinearCode.le_minDist_iff (d := 4)).2 (distanceAtLeast_natCast_iff.2 ?_))
  · have h := Code.minDist_le (C := (ofGenerator hammingChecks : Set (Fin 7 → ZMod 2))) (x := hammingChecks 0) (y := 0)
      (row_mem_ofGenerator _ _) (Submodule.zero_mem _) (by decide)
    rwa [show hammingDist (hammingChecks 0) 0 = 4 by decide] at h
  · intro c hc
    obtain ⟨x, rfl⟩ := mem_ofGenerator.1 hc
    exact (show ∀ x : Fin 3 → ZMod 2, x ᵥ* hammingChecks ≠ 0 → 4 ≤ hammingNorm (x ᵥ* hammingChecks) by decide +kernel) x

/-- The Hamming code is perfect: every word is within distance 1 of it. -/
theorem distTo_hamming_le (y : Fin 7 → ZMod 2) : Code.distTo (hamming : Set (Fin 7 → ZMod 2)) y ≤ 1 := by
  refine (Code.distTo_le_iff (d := 1)).2 ?_
  have h : ∀ y : Fin 7 → ZMod 2, hammingChecks *ᵥ y = 0 ∨ ∃ i, hammingChecks *ᵥ (y + Pi.single i 1) = 0 ∧
      hammingDist y (y + Pi.single i 1) ≤ 1 := by decide +kernel
  rcases h y with h | ⟨i, h, h'⟩
  exacts [⟨y, mem_ofParityCheck.2 h, by simp⟩, ⟨_, mem_ofParityCheck.2 h, h'⟩]

/-- The Hamming code has lists of one word up to one error, and not up to two. -/
theorem listDecodable_hamming : Code.ListDecodable (hamming : Set (Fin 7 → ZMod 2)) (1 / 7) 1 ∧
    ¬Code.ListDecodable (hamming : Set (Fin 7 → ZMod 2)) (2 / 7) 1 := by
  refine ⟨listDecodable_one (d := (3 : ℕ)) (Code.le_minDist_iff.1 minDist_hamming.ge) (by norm_num), fun h => ?_⟩
  refine absurd (h ![1, 0, 0, 0, 0, 0, 0] {0, ![1, 1, 1, 0, 0, 0, 0]} ?_) (by decide)
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  rw [show hammingDist (![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) 0 = 1 by decide,
    show hammingDist (![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) ![1, 1, 1, 0, 0, 0, 0] = 2 by decide]
  exact ⟨⟨hamming.zero_mem, by norm_num⟩, mem_ofParityCheck.2 (by decide), by norm_num⟩

/-- The Reed–Solomon code of dimension `k` and length `n` has minimum distance exactly `n - k + 1`. -/
theorem minDist_reedSolomon {α : ι → F} (hα : α.Injective) {k : ℕ} (h₀ : 0 < k) (hk : k ≤ Fintype.card ι) :
    (LinearCode.reedSolomon α k).minDist = (Fintype.card ι - k + 1 : ℕ) := by
  refine le_antisymm (not_lt.1 fun lt => ?_) (LinearCode.le_minDist_iff.2 ?_)
  · have far := (LinearCode.le_minDist_iff (d := Fintype.card ι - k + 1 + 1)).1 (by
      rw [Nat.cast_succ]; exact Order.add_one_le_of_lt lt)
    have := far.dim_add_le (r := Fintype.card ι - k + 1) (by norm_cast; omega) (by omega)
    rw [LinearCode.dim_reedSolomon hα hk] at this
    omega
  · simpa [Nat.cast_sub hk] using LinearCode.distanceAtLeast_reedSolomon hα k

/-- The points of `reedSolomon` may repeat, and then the distance `n - k + 1` can fail. -/
theorem reedSolomon_repeated_point : ¬(reedSolomon (![0, 0, 1] : Fin 3 → ZMod 2) 2).DistanceAtLeast 2 := fun h => by
  have := h _ (pow_mem_reedSolomon (j := 1) (by norm_num)) (by decide)
  rw [show hammingNorm (fun i => (![0, 0, 1] : Fin 3 → ZMod 2) i ^ 1) = 1 by decide] at this
  norm_num at this

/-- The binary Reed–Muller code of order `d` in `m` variables has minimum distance exactly `2 ^ (m - d)`. -/
theorem minDist_reedMuller {m d : ℕ} (h : d ≤ m) : (LinearCode.reedMuller (Fin m) (ZMod 2) d).minDist = (2 ^ (m - d) : ℕ) := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := d) (by simpa using h)
  refine minDist_eq (c := fun x => ∏ i ∈ S, x i) ?_ (hS ▸ HasDegreeLEIn.prod_coord S) (fun e => ?_) ?_
  · simpa [pow_sub₀ (2 : ℝ) two_ne_zero h, div_eq_mul_inv] using
      LinearCode.distanceAtLeast_reedMuller_two (σ := Fin m) d
  · simpa using congrFun e 1
  · have : m - d = Fintype.card {i // i ∉ S} := by simp [hS]
    rw [this, hammingNorm, show 2 ^ Fintype.card {i // i ∉ S} = #(univ : Finset ({i // i ∉ S} → ZMod 2)) by
      rw [card_univ, Fintype.card_fun, ZMod.card]]
    refine card_le_card_of_injOn (fun x i => x i.1) (by simp) fun x hx y hy e => funext fun i => ?_
    by_cases hi : i ∈ S
    · have one {z : Fin m → ZMod 2} (hz : ∏ i ∈ S, z i ≠ 0) : z i = 1 :=
        Complexity.F2.eq_one_of_ne_zero (prod_ne_zero_iff.1 hz i hi)
      rw [one (mem_filter.1 hx).2, one (mem_filter.1 hy).2]
    · exact congrFun e ⟨i, hi⟩

/-- The binary Reed–Muller code of order 1 in three variables has dimension 4 and minimum distance 4. -/
theorem reedMuller_one_three :
    (reedMuller (Fin 3) (ZMod 2) 1).dim = 4 ∧ (reedMuller (Fin 3) (ZMod 2) 1).minDist = 4 := by
  refine ⟨finrank_lowDegree_zmod_two.trans (by decide), le_antisymm ?_ ((LinearCode.le_minDist_iff (d := 4)).2 ?_)⟩
  · have h := Code.minDist_le (C := (reedMuller (Fin 3) (ZMod 2) 1 : Set ((Fin 3 → ZMod 2) → ZMod 2))) (x := fun x => x 0)
      (y := 0) (hasDegreeLE_apply 0) (Submodule.zero_mem _) (by decide)
    rwa [show hammingDist (fun x : Fin 3 → ZMod 2 => x 0) 0 = 4 by decide] at h
  · convert distanceAtLeast_reedMuller_two (σ := Fin 3) 1
    norm_num

end Codes

/-! ## The degree of a function -/

section Degree
open MvPolynomial

/-- The functions of degree at most `d` are the values of Mathlib's space of polynomials of total degree at most `d`. -/
theorem lowDegree_eq_map (σ K : Type*) [Field K] (d : ℕ) : lowDegree σ K d = (restrictTotalDegree σ K d).map (evalₗ K σ) := by
  ext f
  simp only [Submodule.mem_map, mem_restrictTotalDegree]
  exact ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, funext fun x => (e x).symm⟩, fun ⟨p, hp, e⟩ => ⟨p, hp, fun x => (congrFun e x).symm⟩⟩

/-- Over an infinite domain, the degree of a polynomial function is the degree of the polynomial. -/
theorem hasDegreeLE_eval_iff {σ R : Type*} [CommRing R] [IsDomain R] [Infinite R] {p : MvPolynomial σ R} {d : ℕ} :
    HasDegreeLE (fun x => eval x p) d ↔ p.totalDegree ≤ d :=
  ⟨fun ⟨_, hq, e⟩ => (MvPolynomial.funext e).symm ▸ hq, fun h => ⟨p, h, fun _ => rfl⟩⟩

/-- The degree is that of the function and not of one formula for it: over a field with `q` elements, `x ^ q` has degree
one. Over the reals, `x ^ 2` has not. -/
theorem degree_of_function (K : Type*) [Field K] [Fintype K] :
    HasDegreeLE (fun x : Unit → K => x () ^ Fintype.card K) 1 ∧ ¬HasDegreeLE (fun x : Unit → ℝ => x () ^ 2) 1 := by
  refine ⟨(hasDegreeLE_apply ()).congr fun x => (FiniteField.pow_card _).symm, fun h => ?_⟩
  obtain ⟨a, b, h⟩ := hasDegreeLEIn_one_iff.1 h
  have h₁ := h fun _ => 0; have h₂ := h fun _ => 1; have h₃ := h fun _ => -1
  simp at h₁ h₂ h₃
  linarith

/-- Over a ring that is not a field a function may have no degree: the indicator of zero modulo four has none. -/
theorem no_degree (d : ℕ) : ¬HasDegreeLE (fun x : Unit → ZMod 4 => if x () = 0 then 1 else 0) d := by
  intro h
  obtain ⟨p, -, e⟩ := HasDegreeLEIn.map (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) h
  have := (e fun _ => 0).trans ((congrArg (eval · p) (by decide)).trans (e fun _ => 2).symm)
  revert this
  decide

/-- The conjunction of `n` bits has degree exactly `n`, over every integral domain. -/
theorem hasCubeDegreeLE_and_iff {σ R : Type*} [CommRing R] [IsDomain R] [Fintype σ] {d : ℕ} :
    HasCubeDegreeLE (fun x : σ → Bool => if ∀ i, x i then (1 : R) else 0) d ↔ Fintype.card σ ≤ d := by
  classical
  refine ⟨fun h => ?_, fun h => (hasCubeDegreeLE_card _).mono h⟩
  have h' := h.two_pow_le_card fun e => by simpa using congrFun e fun _ => true
  have one : #{x : σ → Bool | (if ∀ i, x i then (1 : R) else 0) ≠ 0} ≤ 1 :=
    card_le_one.2 fun a ha b hb => funext fun i => by
      simp only [mem_filter, mem_univ, true_and, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ha hb
      rw [ha i, hb i]
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h'.trans (one.trans_eq (pow_zero 2).symm))
  omega

/-- The parity of two bits has degree one modulo two, and not over the reals. -/
theorem degree_parity :
    HasCubeDegreeLE (fun x : Fin 2 → Bool => if x 0 ^^ x 1 then (1 : ZMod 2) else 0) 1 ∧
      ¬HasCubeDegreeLE (fun x : Fin 2 → Bool => if x 0 ^^ x 1 then (1 : ℝ) else 0) 1 := by
  refine ⟨hasDegreeLEIn_one_iff.2 ⟨1, 0, by unfold cubePoint; decide⟩, fun h => ?_⟩
  obtain ⟨a, b, h⟩ := hasDegreeLEIn_one_iff.1 h
  have h₁ := h ![false, false]; have h₂ := h ![true, false]; have h₃ := h ![false, true]; have h₄ := h ![true, true]
  simp [cubePoint] at h₁ h₂ h₃ h₄
  linarith

/-- `x y` is multilinear and `x ^ 2` is not. -/
theorem multilinear_examples {R : Type*} [CommRing R] [Nontrivial R] :
    (X 0 * X 1 : MvPolynomial (Fin 2) R).IsMultilinear ∧ ¬(X 0 ^ 2 : MvPolynomial (Fin 2) R).IsMultilinear := by
  refine ⟨by simpa using isMultilinear_prod_X (R := R) (univ : Finset (Fin 2)), fun h => ?_⟩
  simpa [X_pow_eq_monomial, degreeOf_monomial_eq] using h 0

/-- `(x - 1) ^ 2` vanishes to order two at 1, and not to order three. In characteristic two the same holds, although all its
formal derivatives are zero. -/
theorem vanishesToOrder_example {R : Type*} [CommRing R] [Nontrivial R] :
    ((X () - 1) ^ 2 : MvPolynomial Unit R).VanishesToOrder 1 2 ∧
      ¬((X () - 1) ^ 2 : MvPolynomial Unit R).VanishesToOrder 1 3 := by
  simp [VanishesToOrder, X_pow_eq_monomial, support_monomial]

end Degree

/-! ## Finite fields -/

section Fields
open FiniteField

/-- `F2` has two elements and characteristic two. -/
theorem f2 : Fintype.card Complexity.F2 = 2 ∧ (1 + 1 : Complexity.F2) = 0 ∧ (0 : Complexity.F2) ≠ 1 := by decide

/-- The field with four elements is not the ring of integers modulo four: it has characteristic two. -/
theorem galoisField_four : Fintype.card (GaloisField 2 2) = 4 ∧ (2 : GaloisField 2 2) = 0 :=
  ⟨GaloisField.fintype_card 2 2 two_ne_zero, CharTwo.two_eq_zero⟩

/-- At degree zero, `GaloisField p 0` has `p` elements and not `p ^ 0`. -/
theorem card_galoisField_zero (p : ℕ) [Fact p.Prime] : Fintype.card (GaloisField p 0) = p := by
  have top : Algebra.adjoin (ZMod p) ((Polynomial.X ^ p ^ 0 - Polynomial.X : Polynomial (ZMod p)).rootSet (GaloisField p 0)) = ⊤ :=
    Polynomial.SplittingField.adjoin_rootSet _
  rw [pow_zero, pow_one, sub_self, Polynomial.rootSet_zero, Algebra.adjoin_empty] at top
  rw [Module.card_eq_pow_finrank (K := ZMod p), Subalgebra.bot_eq_top_iff_finrank_eq_one.1 top, ZMod.card, pow_one]

/-- At degree zero, `ExtensionOfDegree` has degree one. -/
theorem finrank_extensionOfDegree_zero (K : Type*) [Field K] [Finite K] : Module.finrank K (ExtensionOfDegree K 0) = 1 :=
  finrank_extensionOfDegree K (n := 1) one_ne_zero

/-- The extension of degree `n` of a prime field is Mathlib's `GaloisField`. -/
theorem extensionOfDegree_zmod (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    Nonempty (ExtensionOfDegree (ZMod p) n ≃ₐ[ZMod p] GaloisField p n) :=
  nonempty_algEquiv_of_finrank_eq ((finrank_extensionOfDegree _ hn).trans (GaloisField.finrank p hn).symm)

end Fields

end Shared.Sanity.AlgebraCodes
