import AffineExtractors.Correlation

/-!
# A higher degree is as good as an independent source

This is Section 4.1. Suppose that the source chooses its own seed, and that the event of choosing a given seed is
described by equations of low degree. The indicator of that event is an average of signs of low degree. So an output
that ignores low degree does not notice the event, and it behaves as if the seed had come from elsewhere. The price is
one tiny correlation for each possible seed.
-/

noncomputable section

namespace AffineExtractors

open Finset Classical

variable {n m d d' : ℕ} {ε : ℝ} {ι : Type*} {X : Law (BitString n)} {Z Z' : BitString n → Prop}

/-! ## Equations of low degree -/

/-- The condition `Z` says that some functions of degree at most `d` vanish. There may be any number of them. -/
def IsVariety (d : ℕ) (Z : BitString n → Prop) : Prop :=
  ∃ H : Set (BitString n → 𝔽₂), (∀ h ∈ H, HasDegreeLE h d) ∧ ∀ x, Z x ↔ ∀ h ∈ H, h x = 0

namespace IsVariety

theorem mono : IsVariety d Z → d ≤ d' → IsVariety d' Z
  | ⟨H, low, iff⟩, le => ⟨H, fun h hh => (low h hh).mono le, iff⟩

theorem congr (h : IsVariety d Z) (iff : ∀ x, Z x ↔ Z' x) : IsVariety d Z' := (funext fun x => propext (iff x)) ▸ h

theorem eq {h : BitString n → 𝔽₂} (low : HasDegreeLE h d) (a : 𝔽₂) : IsVariety d (h · = a) :=
  ⟨{fun x => h x - a}, by simpa using low.sub (.const a),
    fun x => by simp only [Set.mem_singleton_iff, forall_eq, sub_eq_zero]⟩

theorem all {ι : Sort*} {Z : ι → BitString n → Prop} (h : ∀ i, IsVariety d (Z i)) :
    IsVariety d fun x => ∀ i, Z i x := by
  choose H low iff using h
  exact ⟨{h | ∃ i, h ∈ H i}, fun h ⟨i, hi⟩ => low i h hi, fun x =>
    ⟨fun hx h ⟨i, hi⟩ => (iff i x).1 (hx i) h hi, fun hx i => (iff i x).2 fun h hi => hx h ⟨i, hi⟩⟩⟩

theorem and (h : IsVariety d Z) (h' : IsVariety d Z') : IsVariety d fun x => Z x ∧ Z' x :=
  (all (Z := fun b : Bool => bif b then Z' else Z) (Bool.rec h h')).congr fun _ => Bool.forall_bool

theorem map_eq {F : BitString n → ι → 𝔽₂} (low : MapDegreeLE F d) (v : ι → 𝔽₂) : IsVariety d (F · = v) :=
  (all fun i => eq (low i) (v i)).congr fun _ => funext_iff.symm

end IsVariety

/-- Lemma 9.4(i). A function that ignores low degree is balanced on every set that equations of low degree describe,
since the indicator of that set is the average of `(-1) ^ h` over all linear combinations `h` of the equations. -/
theorem Uncorrelated.on_variety {f : BitString n → 𝔽₂} (hf : Uncorrelated X d ε f) (hZ : IsVariety d Z) :
    |X.ex fun x => if Z x then bitSign (f x) else 0| ≤ ε := by
  obtain ⟨H, low, iff⟩ := hZ
  let _ := Fintype.ofFinite H
  have average (x) : (if Z x then bitSign (f x) else 0) =
      (unif (H → 𝔽₂)).ex fun c => bitSign (f x + c ⬝ᵥ fun h => h.val x) := by
    simp only [bitSign_add, Law.ex_const_mul, dotProduct_comm _ fun h : H => h.val x, Cube.ex_bitSign_dotProduct]
    simp [iff, funext_iff]
  rw [X.ex_congr average, Law.ex_comm]
  exact Law.abs_ex_le_const _ fun c => hf _ (MapDegreeLE.dotProduct (fun h : H => low h h.2) c)

/-- Lemma 9.4(ii). On such a set, every value of the output has almost its fair share of the probability. -/
theorem Ignores.on_variety {F : BitString n → BitString m} (hF : Ignores X d ε F) (nonneg : 0 ≤ ε) (hZ : IsVariety d Z)
    (v : BitString m) : |X.ex fun x => if Z x then (if F x = v then 1 else 0) - 1 / 2 ^ m else 0| ≤ ε := by
  have inversion (x) : (if Z x then (if F x = v then 1 else 0) - 1 / 2 ^ m else 0) =
      (unif (BitString m)).ex fun c => if Z x then bitSign (c ⬝ᵥ (F x - v)) - if c = 0 then 1 else 0 else 0 := by
    by_cases hx : Z x
    · simp only [hx, ite_true, Law.ex_sub, dotProduct_comm _ (F x - v), Cube.ex_bitSign_dotProduct, sub_eq_zero,
        ← Law.pr_eq, pr_unif_eq, card_bitString, Nat.cast_pow, Nat.cast_ofNat]
    · simp [hx]
  rw [X.ex_congr inversion, Law.ex_comm]
  refine Law.abs_ex_le_const _ fun c => ?_
  by_cases hc : c = 0
  · simpa [hc] using nonneg
  · simpa only [hc, ite_false, sub_zero, dotProduct_sub, ← sub_eq_add_neg] using
      ((hF c hc).add_lower (.const (-(c ⬝ᵥ v)))).on_variety hZ

/-! ## Seeds that the source chooses -/

/-- The choice `seed` has at most `K` outcomes, and each is described by equations of degree at most `d`. -/
structure LowDegreeChoice (d K : ℕ) (seed : BitString n → ι) : Prop where
  few : ∃ S : Finset ι, #S ≤ K ∧ ∀ x, seed x ∈ S
  variety : ∀ i, IsVariety d (seed · = i)

/-- A few bits of low degree are such a choice. -/
theorem MapDegreeLE.lowDegreeChoice [Fintype ι] {F : BitString n → ι → 𝔽₂} (h : MapDegreeLE F d) :
    LowDegreeChoice d (2 ^ Fintype.card ι) F :=
  ⟨⟨univ, by simp, fun _ => mem_univ _⟩, .map_eq h⟩

namespace LowDegreeChoice

variable {K K' : ℕ} {seed : BitString n → ι} {good : ι → Prop}

theorem mono (h : LowDegreeChoice d K seed) (hd : d ≤ d') (hK : K ≤ K') : LowDegreeChoice d' K' seed :=
  ⟨h.few.imp fun _ hS => ⟨hS.1.trans hK, hS.2⟩, fun i => (h.variety i).mono hd⟩

/-- A mean is split by the value of the seed. -/
theorem ex_le (h : LowDegreeChoice d K seed) {φ : ι → BitString n → ℝ} (nonneg : 0 ≤ ε) (le_one : ∀ i x, φ i x ≤ 1)
    (small : ∀ i, good i → (X.ex fun x => if seed x = i then φ i x else 0) ≤ ε) :
    (X.ex fun x => φ (seed x) x) ≤ (X.pr fun x => ¬good (seed x)) + K * ε := by
  obtain ⟨S, card, mem⟩ := h.few
  calc (X.ex fun x => φ (seed x) x)
      ≤ X.ex fun x => (if ¬good (seed x) then 1 else 0) + ∑ i ∈ S with good i, if seed x = i then φ i x else 0 :=
        X.ex_mono fun x => by by_cases hx : good (seed x) <;> simp [hx, mem, le_one]
    _ ≤ (X.pr fun x => ¬good (seed x)) + ∑ i ∈ S with good i, ε := by
        rw [Law.ex_add, Law.ex_sum, ← Law.pr_eq]
        exact add_le_add le_rfl (sum_le_sum fun i hi => small i (mem_filter.1 hi).2)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact (card_filter_le _ _).trans card

/-- A bit that ignores low degree for every good seed stays balanced when the source chooses the seed. -/
theorem bias_le (h : LowDegreeChoice d K seed) {f : ι → BitString n → 𝔽₂} (nonneg : 0 ≤ ε)
    (hf : ∀ i, good i → Uncorrelated X d ε (f i)) :
    (bias X fun x => f (seed x) x) ≤ (X.pr fun x => ¬good (seed x)) + K * ε := by
  have side (b : 𝔽₂) := h.ex_le (φ := fun i x => bitSign (f i x + b)) nonneg
    (fun _ _ => (le_abs_self _).trans (abs_bitSign _).le) fun i hi =>
      (le_abs_self _).trans (((hf i hi).add_lower (.const b)).on_variety (h.variety i))
  exact abs_le'.2 ⟨by simpa only [add_zero] using side 0,
    by simpa only [bitSign_add, bitSign_one, mul_neg_one, Law.ex_neg] using side 1⟩

/-- The output is almost uniform even given the seed: no event `E` about the two is much likelier than with a fresh
output. -/
theorem pr_le (h : LowDegreeChoice d K seed) {F : ι → BitString n → BitString m} (nonneg : 0 ≤ ε)
    (hF : ∀ i, good i → Ignores X d ε (F i)) (E : ι → BitString m → Prop) :
    (X.pr fun x => E (seed x) (F (seed x) x)) ≤
      (X.ex fun x => (unif _).pr (E (seed x))) + ((X.pr fun x => ¬good (seed x)) + K * (2 ^ m * ε)) := by
  rw [← sub_le_iff_le_add', Law.pr_eq, ← Law.ex_sub]
  refine h.ex_le (φ := fun i x => (if E i (F i x) then 1 else 0) - (unif _).pr (E i)) (by positivity)
    (fun i x => (sub_le_self _ (Law.pr_nonneg _ _)).trans (by split_ifs <;> norm_num)) fun i hi => ?_
  calc _ = ∑ v with E i v, X.ex fun x => if seed x = i then (if F i x = v then 1 else 0) - 1 / 2 ^ m else 0 := by
        rw [← Law.ex_sum]
        refine X.ex_congr fun x => ?_
        by_cases hx : seed x = i <;> simp [hx, pr_unif, div_eq_mul_inv]
    _ ≤ ∑ v with E i v, ε :=
        sum_le_sum fun v _ => (le_abs_self _).trans ((hF i hi).on_variety nonneg (h.variety i) v)
    _ ≤ ∑ _v : BitString m, ε := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => nonneg
    _ = 2 ^ m * ε := by simp

/-- **The source may choose its own seed.** The choice need not be fair. It has to be short, of low degree, and almost
always good. -/
theorem close_unif (h : LowDegreeChoice d K seed) {F : ι → BitString n → BitString m} (nonneg : 0 ≤ ε)
    (hF : ∀ i, good i → Ignores X d ε (F i)) :
    Close ((X.pr fun x => ¬good (seed x)) + K * (2 ^ m * ε)) (X.map fun x => F (seed x) x) (unif _) :=
  close_of_pr_le fun E => by simpa only [Law.ex_const, Law.pr_map] using h.pr_le nonneg hF fun _ => E

end LowDegreeChoice

/-- With only one seed, this is a form of the XOR lemma. -/
theorem Ignores.close_unif {F : BitString n → BitString m} (h : Ignores X d ε F) (nonneg : 0 ≤ ε) :
    Close (2 ^ m * ε) (X.map F) (unif _) := by
  have trivial_choice : MapDegreeLE (fun (_ : BitString n) => (0 : BitString 0)) d := fun _ => .const 0
  simpa using trivial_choice.lowDegreeChoice.close_unif (good := fun _ => True) nonneg fun _ _ => h

end AffineExtractors
