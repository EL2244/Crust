import ShiftConjugacy.Words.Weights
/-!
# A matrix near I is a word of small weight

This is Lemma 7.3, without its rate. Gaussian elimination with pivots near 1 leaves a diagonal matrix, and Whitehead's
identity writes diag(u, 1/u) in four letters of size about √|u - 1|. To avoid constants, everything is said about
families of matrices that tend to I.
-/
namespace ShiftConjugacy.Rounding
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} {l : Filter α}

/-! ## Convergence of matrices -/

section normed
variable {R : Type} [NormedCommRing R] [NormOneClass R] {f g : α → Matrix ι ι R⟦X⟧} {A B : Matrix ι ι R⟦X⟧}

/-- Within r^n of the identity. -/
def NearOne (n : ℕ) (A : Matrix ι ι R⟦X⟧) : Prop := ∀ i j, NormLE (A i j - (1 : Matrix ι ι R⟦X⟧) i j) (r ^ n)

/-- Convergence of matrices. -/
def MatrixConverges (l : Filter α) (f : α → Matrix ι ι R⟦X⟧) (A : Matrix ι ι R⟦X⟧) : Prop :=
  ∀ i j, Converges l (fun n => f n i j) (A i j)

theorem near_one (n : ℕ) : NearOne n (1 : Matrix ι ι R⟦X⟧) := fun i j => by
  rw [sub_self]; exact normLE_zero (r_pow_pos n).le

theorem converges_ite (p : Prop) [Decidable p] {f g : α → R⟦X⟧} {x y : R⟦X⟧} (hf : Converges l f x)
    (hg : Converges l g y) : Converges l (fun n => if p then f n else g n) (if p then x else y) := by
  split_ifs <;> assumption

theorem matrixConverges_const (h : MatrixIn 𝒪 A) : MatrixConverges l (fun _ => A) A :=
  fun i j => converges_const (h i j)

theorem MatrixConverges.mul (hf : MatrixConverges l f A) (hg : MatrixConverges l g B) :
    MatrixConverges l (fun n => f n * g n) (A * B) := fun i j => by
  simp only [Matrix.mul_apply]
  exact converges_sum fun k _ => (hf i k).mul (hg k j)

theorem MatrixConverges.mul_one (hf : MatrixConverges l f 1) (hg : MatrixConverges l g 1) :
    MatrixConverges l (fun n => f n * g n) 1 := by
  simpa only [_root_.mul_one] using hf.mul hg

theorem MatrixConverges.det (hf : MatrixConverges l f A) : Converges l (fun n => (f n).det) A.det := by
  simp only [det_apply']
  exact converges_sum fun σ _ => (converges_const (intCast_mem _ _)).mul (converges_prod fun i _ => hf _ _)

theorem MatrixConverges.adj (hf : MatrixConverges l f A) : MatrixConverges l (fun n => adjugate (f n)) (adjugate A) :=
  fun i j => by
  simp only [adjugate_apply]
  refine MatrixConverges.det fun a b => ?_
  simp only [updateRow_apply]
  exact converges_ite _ (converges_const (VectorIn.single (one_mem _) b)) (hf a b)

theorem matrixConverges_letter (i j : ι) {z : α → R⟦X⟧} (h : Converges l z 0) :
    MatrixConverges l (fun n => 𝐞 i j (z n)) 1 := by
  rw [← transvection_zero (i := i) (j := j)]
  intro a b
  simp only [letter_apply]
  exact (converges_const (by mem)).add (converges_ite _ h (converges_const (zero_mem _)))

theorem MatrixConverges.near (hf : MatrixConverges l f 1) (k : ℕ) : ∀ᶠ n in l, NearOne k (f n) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (hf i j).near _ (r_pow_pos k)

theorem matrixConverges_of_nearOne {f : ℕ → Matrix ι ι R⟦X⟧} (h : ∀ n, NearOne n (f n)) : MatrixConverges atTop f 1 :=
  fun i j => ⟨MatrixIn.one i j, fun _ hε => (r_pow_small hε).mono fun n hn => (h n i j).mono hn.le⟩

/-- The map (A, B, D) ↦ A B adj D is continuous at the identity. -/
theorem near_triple (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ m, ∀ A B D : Matrix ι ι R⟦X⟧, NearOne m A → NearOne m B → NearOne m D → NearOne n (A * B * adjugate D) := by
  by_contra! h
  choose A B D hA hB hD h using h
  have hd := (matrixConverges_of_nearOne hD).adj
  rw [adjugate_one] at hd
  obtain ⟨m, hm⟩ :=
    ((((matrixConverges_of_nearOne hA).mul_one (matrixConverges_of_nearOne hB)).mul_one hd).near n).exists
  exact h m hm

end normed

/-- A series near 1 has an inverse near 1. -/
theorem converges_inverse {u : α → Series} (h : Converges l u 1) :
    ∃ v : α → Series, Converges l v 1 ∧ ∀ᶠ n in l, u n * v n = 1 := by
  have geometric : ∀ᶠ n in l, u n * geomSeries (1 - u n) = 1 ∧ NormLE (geomSeries (1 - u n)) 2 := by
    filter_upwards [h.near (1 / 2) (by norm_num)] with n hn
    have half : NormLE (1 - u n) (1 / 2) := hn.neg.cast (by ring) le_rfl
    have const := half.const (by norm_num)
    exact ⟨by linear_combination mul_geomSeries const, (half.geomSeries const (by norm_num)).mono (by norm_num)⟩
  refine ⟨fun n => geomSeries (1 - u n), ⟨one_mem _, fun ε hε => ?_⟩, geometric.mono fun _ h => h.1⟩
  filter_upwards [geometric, h.near _ (half_pos hε)] with n ⟨inverse, bounded⟩ near
  exact (bounded.mul near).neg.cast (by linear_combination inverse) (by linarith)

/-! ## Families whose weights tend to 0 -/

variable {u v : ℝ} {A B : SeriesMatrix ι} {i j : ι}

/-- The limit of a word of at most this weight. -/
def LimitOfWeight (A : SeriesMatrix ι) (u : ℝ) : Prop := ∃ P, WeightLE P u ∧ P.map 𝒮.lim = A

theorem LimitOfWeight.cast (h : LimitOfWeight A u) (e : B = A) (huv : u ≤ v) : LimitOfWeight B v :=
  h.imp fun _ h => ⟨WeightLE.mono h.1 huv, h.2.trans e.symm⟩

theorem LimitOfWeight.mul (h : LimitOfWeight A u) (h' : LimitOfWeight B v) : LimitOfWeight (A * B) (u + v) := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨Q, hQ, rfl⟩ := h'
  exact ⟨_, WeightLE.mul hP hQ, Matrix.map_mul⟩

theorem limitOfWeight_letter {z : Series} (h : i ≠ j) (hz : NormLE z u) : LimitOfWeight (𝐞 i j z) u := by
  obtain ⟨a, rfl⟩ := 𝒮.exists_lift hz.mem
  exact ⟨_, WeightLE.letter h hz, letter_map _⟩

/-- The weights tend to 0. -/
def WeightVanishes (l : Filter α) (f : α → SeriesMatrix ι) : Prop := ∀ η, 0 < η → ∀ᶠ n in l, LimitOfWeight (f n) η

variable {f g : α → SeriesMatrix ι}

theorem weightVanishes_one : WeightVanishes l fun _ => (1 : SeriesMatrix ι) :=
  fun _ h => .of_forall fun _ => ⟨1, .one h.le, map_one_matrix _⟩

theorem WeightVanishes.congr (h : WeightVanishes l f) (e : ∀ᶠ n in l, g n = f n) : WeightVanishes l g := fun η hη =>
  ((h η hη).and e).mono fun _ h => h.1.cast h.2 le_rfl

theorem WeightVanishes.mul (h : WeightVanishes l f) (h' : WeightVanishes l g) : WeightVanishes l fun n => f n * g n :=
  fun η hη => ((h _ (half_pos hη)).and (h' _ (half_pos hη))).mono fun _ h => (h.1.mul h.2).cast rfl (by linarith)

theorem weightVanishes_letter {z : α → Series} (h : i ≠ j) (hz : Converges l z 0) :
    WeightVanishes l fun n => 𝐞 i j (z n) := fun η hη =>
  (hz.normLE (normLE_zero le_rfl) hη).mono fun _ => limitOfWeight_letter h

/-! ## Diagonal matrices -/

/-- Whitehead's identity for diag(u, 1/u), where u = 1 + ab. -/
theorem whitehead {R : Type} [CommRing R] (h : i ≠ j) {a b u v : R} (h1 : u - 1 = a * b) (h2 : u * v = 1) :
    (diagonal fun k => (if k = i then u else 1) * if k = j then v else 1) =
      𝐞 j i (-(b * v)) * (𝐞 i j a * (𝐞 j i b * 𝐞 i j (-(a * v)))) := by
  refine Matrix.ext fun k m => ?_
  simp only [letter_mul_apply, letter_apply, diagonal_apply, h, h.symm, ite_true, ite_false, true_and, false_and]
  grind

/-- A series u within r^(2m) of 1 is 1 + t^m b with |b| ≤ r^m, so the four letters of diag(u, 1/u) are small. -/
theorem weightVanishes_pair (i j : ι) {u v : α → Series} (hu : Converges l u 1) (hv : Converges l v 1)
    (e : ∀ᶠ n in l, u n * v n = 1) :
    WeightVanishes l fun n => diagonal fun k => (if k = i then u n else 1) * if k = j then v n else 1 := by
  by_cases h : i = j
  · refine weightVanishes_one.congr (e.mono fun n hn => ?_)
    rw [← diagonal_one, h]; congr 1; funext k; split_ifs; exacts [hn, mul_one 1]
  intro η hη
  obtain ⟨m, hm⟩ := (r_pow_small (ε := η / 6) (by linarith)).exists
  filter_upwards [e, hu.dvd m, hu.near _ (mul_pos (r_pow_pos m) (r_pow_pos m)), hv.normLE normLE_one one_lt_two]
    with n inverse ⟨b, factor⟩ near bounded
  rw [factor] at near
  have ha := normLE_X_pow (R := ℤ) m
  have hb : NormLE b (r ^ m) := near.unshift.mono (mul_div_cancel_right₀ _ (r_pow_pos m).ne').le
  have letters := (limitOfWeight_letter (Ne.symm h) (hb.mul bounded).neg).mul <| (limitOfWeight_letter h ha).mul <|
    (limitOfWeight_letter (Ne.symm h) hb).mul (limitOfWeight_letter h (ha.mul bounded).neg)
  exact letters.cast (whitehead h factor inverse) (by linarith)

/-- A diagonal matrix of determinant 1 is a product of pairs diag(u, 1/u), with every 1/u at the place `o`. -/
theorem weightVanishes_diagonal (o : ι) {d : α → ι → Series} (hd : ∀ i, Converges l (fun n => d n i) 1)
    (det : ∀ᶠ n in l, ∏ i, d n i = 1) : WeightVanishes l fun n => diagonal (d n) := by
  choose v hv e using fun i => converges_inverse (hd i)
  have pairs (s : Finset ι) : WeightVanishes l fun n =>
      diagonal fun k => (if k ∈ s then d n k else 1) * if k = o then ∏ i ∈ s, v i n else 1 := by
    induction s using Finset.induction_on with
    | empty => exact weightVanishes_one.congr (.of_forall fun n => by simp)
    | insert i s hi ih =>
      refine ((weightVanishes_pair i o (hd i) (hv i) (e i)).mul ih).congr (.of_forall fun n => ?_)
      rw [diagonal_mul_diagonal, prod_insert hi]
      congr 1; funext k; simp only [Finset.mem_insert]; grind
  refine (pairs univ).congr ?_
  filter_upwards [det, eventually_all.2 e] with n det inverse
  have : ∏ i, d n i * v i n = 1 := prod_eq_one fun i _ => inverse i
  rw [prod_mul_distrib, det, one_mul] at this
  simp [this]

/-! ## Gaussian elimination -/

/-- A counterexample to the lemma: matrices of determinant 1 that tend to I, and whose weights do not tend to 0. -/
structure Heavy (l : Filter α) (f : α → SeriesMatrix ι) : Prop where
  conv : MatrixConverges l f 1
  det : ∀ n, (f n).det = 1
  heavy : ¬ WeightVanishes l f

/-- Subtracting a small multiple of row `j` from row `i` clears the entry (i, j) of a counterexample. -/
theorem Heavy.clear_entry (h : Heavy l f) (hij : i ≠ j) : ∃ g : α → SeriesMatrix ι, Heavy l g ∧
    ∀ᶠ n in l, g n i j = 0 ∧ ∀ k m, k ≠ i ∨ f n j m = 0 → g n k m = f n k m := by
  obtain ⟨v, hv, pivot⟩ := converges_inverse (u := fun n => f n j j) (by simpa using h.conv j j)
  have small : Converges l (fun n => f n i j * v n) 0 := by simpa [hij] using (h.conv i j).mul hv
  refine ⟨fun n => 𝐞 i j (-(f n i j * v n)) * f n, ⟨?_, fun n => ?_, fun light => h.heavy ?_⟩,
    pivot.mono fun n inverse => ⟨?_, ?_⟩⟩
  · exact (matrixConverges_letter i j (by simpa using small.neg)).mul_one h.conv
  · rw [det_mul, det_transvection_of_ne _ _ hij, h.det, mul_one]
  · exact ((weightVanishes_letter hij small).mul light).congr
      (.of_forall fun n => by simp [← mul_assoc, transvection_mul_transvection_same _ _ hij])
  · simp only [letter_mul_apply, ite_true]; linear_combination -f n i j * inverse
  · rintro k m (h | h) <;> simp [letter_mul_apply, h]

/-- If the columns in `s` are clear off the diagonal, they stay so while we clear the rows `u` of another column. -/
theorem Heavy.clear_column (h : Heavy l f) {s : Finset ι} (hj : j ∉ s)
    (cleared : ∀ᶠ n in l, ∀ k m, k ≠ m → m ∈ s → f n k m = 0) (u : Finset ι) :
    ∃ g : α → SeriesMatrix ι, Heavy l g ∧ ∀ᶠ n in l, ∀ k m, k ≠ m → m = j ∧ k ∈ u ∨ m ∈ s → g n k m = 0 := by
  induction u using Finset.induction_on with
  | empty => exact ⟨f, h, by simpa using cleared⟩
  | insert i u hi ih =>
    obtain ⟨g, hg, before⟩ := ih
    simp only [Finset.mem_insert]
    by_cases hij : i = j
    · exact ⟨g, hg, before.mono fun n before k m ne _ => before k m ne (by grind)⟩
    obtain ⟨g', hg', after⟩ := hg.clear_entry hij
    refine ⟨g', hg', (before.and after).mono fun n ⟨before, entry, unchanged⟩ k m ne => ?_⟩
    rintro (⟨rfl, rfl | hk⟩ | hm)
    · exact entry
    · rw [unchanged k m (.inl (by rintro rfl; exact hi hk)), before k m ne (.inl ⟨rfl, hk⟩)]
    · rw [unchanged k m (.inr (before j m (by rintro rfl; exact hj hm) (.inr hm))), before k m ne (.inr hm)]

theorem Heavy.clear_columns (h : Heavy l f) (s : Finset ι) :
    ∃ g : α → SeriesMatrix ι, Heavy l g ∧ ∀ᶠ n in l, ∀ k m, k ≠ m → m ∈ s → g n k m = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f, h, by simp⟩
  | insert j s hj ih =>
    obtain ⟨g, hg, cleared⟩ := ih
    simpa using hg.clear_column hj cleared univ

/-- **Lemma 7.3.** A matrix of determinant 1 near I is the limit of a word of small weight. Otherwise elimination would
give a diagonal counterexample. -/
theorem small_word (o : ι) {η : ℝ} (hη : 0 < η) :
    ∃ n, ∀ A : SeriesMatrix ι, A.det = 1 → NearOne n A → LimitOfWeight A η := by
  by_contra! h
  choose f det near heavy using h
  obtain ⟨g, hg, cleared⟩ :=
    Heavy.clear_columns ⟨matrixConverges_of_nearOne near, det, fun h => (h η hη).exists.elim heavy⟩ univ
  have diag : ∀ᶠ n in atTop, g n = diagonal fun i => g n i i := cleared.mono fun n hn => Matrix.ext fun i j => by
    rw [diagonal_apply]; split_ifs with h
    · rw [h]
    · exact hn i j h (mem_univ _)
  exact hg.heavy ((weightVanishes_diagonal o (d := fun n i => g n i i) (fun i => by simpa using hg.conv i i)
    (diag.mono fun n hn => by rw [← det_diagonal, ← hn, hg.det])).congr diag)

end
end ShiftConjugacy.Rounding
