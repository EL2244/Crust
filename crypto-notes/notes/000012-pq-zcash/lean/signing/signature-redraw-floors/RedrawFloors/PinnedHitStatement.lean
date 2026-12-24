import RedrawFloors.RedrawBasics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-! ## Statement of `MomentBound` -/

/-- Expectation under the product law. -/
def piE {κ Y : Type} [Fintype κ] [Fintype Y] (ν : κ → Law Y) (F : (κ → Y) → ℝ) : ℝ :=
  (Law.pi ν).E F

/-- z on I, y elsewhere. -/
def patch {ι Y : Type} (I : Finset ι) (z y : ι → Y) : ι → Y := fun i => if i ∈ I then z i else y i

/-- A partition of Acc into pieces: B y is the piece holding y, I y its fixed set, z = y on I y. -/
structure Pieces {ι Y : Type} (Acc : Finset (ι → Y)) (B : (ι → Y) → Finset (ι → Y))
    (I : (ι → Y) → Finset ι) : Prop where
  mem : ∀ y ∈ Acc, y ∈ B y
  sub : ∀ y ∈ Acc, B y ⊆ Acc
  same : ∀ y ∈ Acc, ∀ y' ∈ B y, B y' = B y ∧ I y' = I y
  fixed : ∀ y ∈ Acc, ∀ y' ∈ B y, ∀ i ∈ I y, y' i = y i

/-- `MomentBound`: two parts, and the moment bound used by the forger.
In the second part, w (i, k) is the k-th draw at coordinate i (draws at coordinates in I are not used). -/
def MomentBound : Prop :=
  ∀ (ι Y : Type) [Fintype ι] [Fintype Y] (μ : ι → Law Y) (Acc : Finset (ι → Y)) (γ : ℝ),
    (∀ y ∈ Acc, 0 < (Law.pi μ).p y) → 0 < γ →
    ∃ B I, Pieces Acc B I ∧
      (∀ s : ℕ, piE μ (fun y => ind (y ∈ Acc ∧ s < (I y).card)) < (2 : ℝ) ^ (-(γ * (s + 1)))) ∧
      (∀ y ∈ Acc, ∀ m : ℕ, 1 ≤ m →
        1 - Fintype.card ι * (2 : ℝ) ^ γ / m ≤
          piE (fun p : ι × Fin m => μ p.1) fun w =>
            ind (∃ c : ι → Fin m, patch (I y) y (fun i => w (i, c i)) ∈ B y)) ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ (2 : ℝ) ^ (γ - 1) →
        piE μ (fun y => ind (y ∈ Acc) * a ^ (I y).card) ≤ 2)

/-! ## Proof -/

variable {ι Y κ K : Type} [Fintype ι] [Fintype Y] [Fintype κ] [Fintype K]

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

def cyl (μ : ι → Law Y) (T : Finset ι) (u : ι → Y) : ℝ := ∏ i ∈ T, (μ i).p (u i)

lemma cyl_nonneg (μ : ι → Law Y) (T : Finset ι) (u : ι → Y) : 0 ≤ cyl μ T u :=
  prod_nonneg fun i _ => (μ i).nonneg _

lemma E_cyl (μ : ι → Law Y) (T : Finset ι) (u : ι → Y) :
    (Law.pi μ).E (fun y => ind (∀ i ∈ T, y i = u i)) = cyl μ T u := by
  have e : ∀ y : ι → Y, (Law.pi μ).p y * ind (∀ i ∈ T, y i = u i)
      = ∏ i, (μ i).p (y i) * (if i ∈ T then (if y i = u i then 1 else 0) else 1) := by
    intro y
    rw [prod_mul_distrib]
    congr 1
    by_cases h : ∀ i ∈ T, y i = u i
    · rw [ind_pos h, prod_eq_one]
      intro i _; split_ifs with h1 h2
      · rfl
      · exact absurd (h i h1) h2
      · rfl
    · rw [ind_neg h]
      push Not at h
      obtain ⟨i, h1, h2⟩ := h
      rw [prod_eq_zero (mem_univ i)]; simp [h1, h2]
  simp only [Law.E, e]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    fun i y => (μ i).p y * (if i ∈ T then (if y = u i then (1 : ℝ) else 0) else 1)]
  rw [cyl, ← inter_eq_right.2 (subset_univ T), ← prod_ite_mem, univ_inter]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp [Law.sum_one]

lemma E_cyl_mul (μ : ι → Law Y) (T : Finset ι) (u : ι → Y) (H : (ι → Y) → ℝ) :
    (Law.pi μ).E (fun y => ind (∀ i ∈ T, y i = u i) * H y)
      = cyl μ T u * (Law.pi μ).E fun y => H (patch T u y) := by
  rw [pi_stop μ (fun _ => T) (fun _ _ _ => rfl), ← E_cyl, ← Law.E_mul']
  congr 1; ext y
  rw [← Law.E_mul]
  congr 1; ext y'
  by_cases h : ∀ i ∈ T, y i = u i
  · rw [ind_pos h, ind_pos (fun i hi => by simp [hi, h i hi])]
    congr 2; ext i; unfold patch; split_ifs with hi
    · exact h i hi
    · rfl
  · rw [ind_neg h, ind_neg (fun h' => h fun i hi => by simpa [hi] using h' i hi)]; simp

def mass (μ : ι → Law Y) (A : Finset (ι → Y)) : ℝ := (Law.pi μ).E fun y => ind (y ∈ A)
def cut (A : Finset (ι → Y)) (T : Finset ι) (u : ι → Y) : Finset (ι → Y) :=
  A.filter fun y => ∀ i ∈ T, y i = u i

lemma mass_nonneg (μ : ι → Law Y) (A : Finset (ι → Y)) : 0 ≤ mass μ A :=
  Law.E_nonneg _ fun _ => ind_nonneg _

def Dense (μ : ι → Law Y) (G : ℝ) (B : Finset (ι → Y)) (I : Finset ι) : Prop :=
  ∀ (T : Finset ι) (u : ι → Y), Disjoint I T → mass μ (cut B T u) ≤ G ^ T.card * cyl μ T u * mass μ B

lemma one_piece (μ : ι → Law Y) {G : ℝ} (hG : 1 ≤ G) (R : Finset (ι → Y)) (hR : R.Nonempty) :
    ∃ I z, (cut R I z).Nonempty ∧ Dense μ G (cut R I z) I ∧
      (I.Nonempty → G ^ I.card * mass μ R < 1) := by
  obtain ⟨y0, hy0⟩ := hR
  have hG0 : 0 ≤ G := by linarith
  obtain ⟨⟨I, z⟩, hI, hmax⟩ := exists_max_image
    (univ.filter fun p : Finset ι × (ι → Y) =>
      p.1 = ∅ ∨ G ^ p.1.card * cyl μ p.1 p.2 * mass μ R < mass μ (cut R p.1 p.2))
    (fun p => p.1.card) ⟨(∅, y0), by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hI hmax
  have c0 := cyl_nonneg μ I z
  have m0 := mass_nonneg μ R
  refine ⟨I, z, ?_, ?_, ?_⟩
  · rcases hI with rfl | h
    · exact ⟨y0, by simp [cut, hy0]⟩
    · rw [nonempty_iff_ne_empty]; intro he
      rw [he] at h
      have : mass μ ∅ = 0 := by simp [mass, ind]
      have : 0 ≤ G ^ I.card * cyl μ I z * mass μ R := by positivity
      linarith
  · intro T u hd
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [cut, cyl]
    by_contra hc
    push Not at hc
    have hw : G ^ I.card * cyl μ I z * mass μ R ≤ mass μ (cut R I z) := by
      rcases hI with rfl | h
      · simp [cut, cyl]
      · exact h.le
    have hTI : ∀ i ∈ T, i ∉ I := fun i hi h => disjoint_left.1 hd h hi
    have e1 : cut R (I ∪ T) (patch I z u) = cut (cut R I z) T u := by
      ext y; simp only [cut, mem_filter, mem_union, patch]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun i hi => by simpa [hi] using h2 i (Or.inl hi)⟩,
          fun i hi => by simpa [hTI i hi] using h2 i (Or.inr hi)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun i hi => ?_⟩
        rcases hi with hi | hi
        · simp [hi, h2 i hi]
        · simp [hTI i hi, h3 i hi]
    have e2 : cyl μ (I ∪ T) (patch I z u) = cyl μ I z * cyl μ T u := by
      unfold cyl
      rw [prod_union hd]
      congr 1
      · exact prod_congr rfl fun i hi => by simp [patch, hi]
      · exact prod_congr rfl fun i hi => by simp [patch, hTI i hi]
    have := hmax (I ∪ T, patch I z u) (Or.inr (by
      simp only [e1, e2, card_union_of_disjoint hd, pow_add]
      have c1 := cyl_nonneg μ T u
      have := mul_le_mul_of_nonneg_left hw (show 0 ≤ G ^ T.card * cyl μ T u by positivity)
      linarith))
    simp only [card_union_of_disjoint hd] at this
    have := hT.card_pos
    omega
  · intro hne
    rcases hI with rfl | h
    · simp at hne
    have : mass μ (cut R I z) ≤ cyl μ I z := by
      rw [← E_cyl]; exact Law.E_mono _ fun y => ind_mono fun h => (mem_filter.1 h).2
    by_contra hc
    push Not at hc
    nlinarith

lemma partition (μ : ι → Law Y) {G : ℝ} (hG : 1 ≤ G) (R : Finset (ι → Y)) :
    ∃ B I, Pieces R B I ∧ (∀ y ∈ R, Dense μ G (B y) (I y)) ∧
      ∀ s : ℕ, G ^ (s + 1) * (Law.pi μ).E (fun y => ind (y ∈ R ∧ s < (I y).card)) < 1 := by
  induction R using Finset.strongInduction with
  | H R ih =>
  rcases R.eq_empty_or_nonempty with rfl | hR
  · exact ⟨fun _ => ∅, fun _ => ∅, ⟨by simp, by simp, by simp, by simp⟩, by simp, by simp [ind]⟩
  obtain ⟨I0, z, hne, hd, hh⟩ := one_piece μ hG R hR
  have hsub : cut R I0 z ⊆ R := filter_subset _ _
  obtain ⟨B, I, hp, hdn, ha⟩ := ih (R \ cut R I0 z) (sdiff_ssubset hsub hne)
  refine ⟨fun y => if y ∈ cut R I0 z then cut R I0 z else B y,
    fun y => if y ∈ cut R I0 z then I0 else I y, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy; split_ifs with h
    · exact h
    · exact hp.mem y (mem_sdiff.2 ⟨hy, h⟩)
  · intro y hy; split_ifs with h
    · exact hsub
    · exact (hp.sub y (mem_sdiff.2 ⟨hy, h⟩)).trans sdiff_subset
  · intro y hy y' hy'
    by_cases h : y ∈ cut R I0 z
    · simp only [h, if_true] at hy' ⊢; simp [hy']
    · simp only [h, if_false] at hy' ⊢
      have h' := (mem_sdiff.1 (hp.sub y (mem_sdiff.2 ⟨hy, h⟩) hy')).2
      simp only [h', if_false]
      exact hp.same y (mem_sdiff.2 ⟨hy, h⟩) y' hy'
  · intro y hy y' hy' i hi
    by_cases h : y ∈ cut R I0 z
    · simp only [h, if_true] at hy' hi
      rw [(mem_filter.1 hy').2 i hi, (mem_filter.1 h).2 i hi]
    · simp only [h, if_false] at hy' hi
      exact hp.fixed y (mem_sdiff.2 ⟨hy, h⟩) y' hy' i hi
  · intro y hy; dsimp only; split_ifs with h
    · exact hd
    · exact hdn y (mem_sdiff.2 ⟨hy, h⟩)
  · intro s
    by_cases hs : s < I0.card
    · refine lt_of_le_of_lt ?_ (hh (card_pos.1 (by omega)))
      exact mul_le_mul (pow_le_pow_right₀ hG hs) (Law.E_mono _ fun y => ind_mono fun h => h.1)
        (Law.E_nonneg _ fun _ => ind_nonneg _) (by positivity)
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Law.E_mono _ fun y => ind_mono fun h => ?_) (by positivity)) (ha s)
      by_cases h' : y ∈ cut R I0 z
      · simp only [h', if_true] at h; exact absurd h.2 hs
      · simp only [h', if_false] at h; exact ⟨mem_sdiff.2 ⟨h.1, h'⟩, h.2⟩

lemma marg (μ : ι → Law Y) (π : κ → ι) (e : ι → κ) (he : ∀ i, π (e i) = i) (F : (ι → Y) → ℝ) :
    (Law.pi fun k => μ (π k)).E (fun w => F fun i => w (e i)) = (Law.pi μ).E F := by
  have e1 : ∀ w : κ → Y, (F fun i => w (e i))
      = ∑ u : ι → Y, F u * ind (∀ k ∈ univ.image e, w k = u (π k)) := by
    intro w
    rw [sum_eq_single (fun i => w (e i))]
    · rw [ind_pos, mul_one]; simp [he]
    · intro u _ hu
      rw [ind_neg, mul_zero]
      intro h; apply hu; ext i
      rw [h (e i) (by simp), he]
    · simp
  simp only [e1, Law.E_sum, Law.E_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [E_cyl (fun k => μ (π k)) (univ.image e) (fun k => u (π k)), mul_comm, cyl,
    prod_image (fun a _ b _ h => by rw [← he a, h, he])]
  simp [he, Law.pi]

lemma margEmbed (μ : ι → Law Y) (π : κ → ι) (e e' : ι → κ) (he : ∀ i, π (e i) = i)
    (he' : ∀ i, π (e' i) = i) (F : (ι → Y) → ℝ) :
    (Law.pi fun k => μ (π k)).E (fun w => (F fun i => w (e i)) * F fun i => w (e' i))
      = (Law.pi μ).E fun y => F y *
          (Law.pi μ).E fun y' => F (patch (univ.filter fun i => e i = e' i) y y') := by
  rw [pi_stop _ (fun _ => univ.image e) (fun _ _ _ => rfl), ← marg μ π e he]
  congr 1; ext w
  rw [← marg μ π e' he', ← Law.E_mul]
  congr 1; ext w'
  congr 2
  · ext i; simp
  · ext i
    by_cases h : e i = e' i
    · simp [patch, ← h]
    · have : e' i ∉ univ.image e := by
        simp only [mem_image, mem_univ, true_and, not_exists]
        intro j hj; apply h
        have : j = i := by rw [← he j, hj, he']
        rw [← hj, this]
      simp only [patch, mem_filter, h, and_false, if_false, this]

lemma pos_coord {μ : ι → Law Y} {y : ι → Y} (h : (Law.pi μ).p y ≠ 0) (T : Finset ι) :
    0 < cyl μ T y :=
  prod_pos fun i _ => lt_of_le_of_ne ((μ i).nonneg _)
    (prod_ne_zero_iff.1 h i (mem_univ i)).symm

lemma hit (μ : ι → Law Y) {G : ℝ} (hG : 1 ≤ G) (B : Finset (ι → Y)) (I : Finset ι) (z : ι → Y)
    (hz : z ∈ B) (hp : 0 < (Law.pi μ).p z) (hfix : ∀ y ∈ B, ∀ i ∈ I, y i = z i)
    (hd : Dense μ G B I) [Nonempty K] (π : κ → ι) (e : ι → K → κ) (he : ∀ i k, π (e i k) = i)
    (hinj : ∀ i k k', e i k = e i k' → k = k') :
    1 - Fintype.card ι * G / Fintype.card K ≤ (Law.pi fun k => μ (π k)).E fun w =>
      ind (∃ c : ι → K, patch I z (fun i => w (e i (c i))) ∈ B) := by
  set F : (ι → Y) → ℝ := fun y => ind (patch I z y ∈ B) with hF
  set b := (Law.pi μ).E F with hb
  have cI := pos_coord hp.ne' I
  have mB : mass μ B = cyl μ I z * b := by
    rw [hb, hF, ← E_cyl_mul μ I z fun y => ind (y ∈ B), mass]
    congr 1; ext y; rw [← ind_and]; congr 1
    exact propext ⟨fun h => ⟨hfix y h, h⟩, fun h => h.2⟩
  have mB0 : 0 < mass μ B := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun y => (Law.pi μ).p y * ind (y ∈ B))
      (fun y _ => mul_nonneg ((Law.pi μ).nonneg y) (ind_nonneg _)) (mem_univ z))
    simpa [ind_pos hz] using hp
  have b0 : 0 < b := by rw [mB] at mB0; exact (mul_pos_iff_of_pos_left cI).1 mB0
  have cond : ∀ (T : Finset ι) (y : ι → Y), (Law.pi μ).p y ≠ 0 →
      ((Law.pi μ).E fun y' => F (patch T y y')) ≤ G ^ T.card * b := by
    intro T y hy
    have cT := pos_coord hy (T \ I)
    have h1 := hd (T \ I) y disjoint_sdiff
    have h2 : mass μ (cut B (T \ I) y)
        = cyl μ I z * (cyl μ (T \ I) y * (Law.pi μ).E fun y' => F (patch T y y')) := by
      have a1 : (fun y' => F (patch T y y')) = fun y' => F (patch (T \ I) y y') := by
        ext y'; simp only [hF]; congr 2; ext i
        by_cases hi : i ∈ I <;> simp [patch, hi]
      have a2 : (fun y' => ind (∀ i ∈ T \ I, y' i = y i) * F y')
          = fun y' => (fun t => ind (t ∈ cut B (T \ I) y)) (patch I z y') := by
        ext y'; simp only [hF, ← ind_and, cut, mem_filter]; congr 1
        have : (∀ i ∈ T \ I, y' i = y i) ↔ ∀ i ∈ T \ I, patch I z y' i = y i :=
          forall₂_congr fun i hi => by simp [patch, (mem_sdiff.1 hi).2]
        rw [this, and_comm]
      rw [a1, ← E_cyl_mul, a2, ← E_cyl_mul μ I z (fun t => ind (t ∈ cut B (T \ I) y)), mass]
      congr 1; ext t; rw [← ind_and]; congr 1
      exact propext ⟨fun h => ⟨hfix t (mem_filter.1 h).1, h⟩, fun h => h.2⟩
    rw [h2, mB] at h1
    have h3 : ((Law.pi μ).E fun y' => F (patch T y y')) ≤ G ^ (T \ I).card * b := by
      refine le_of_mul_le_mul_left ?_ (mul_pos cI cT); linarith
    exact h3.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hG (card_le_card sdiff_subset)) b0.le)
  have pair : ∀ c c' : ι → K, (Law.pi fun k => μ (π k)).E
      (fun w => (F fun i => w (e i (c i))) * F fun i => w (e i (c' i)))
        ≤ b ^ 2 * ∏ i, if c i = c' i then G else 1 := by
    intro c c'
    rw [margEmbed μ π _ _ (fun i => he i _) (fun i => he i _), prod_ite, prod_const, prod_const_one]
    have : (univ.filter fun i => e i (c i) = e i (c' i)) = univ.filter fun i => c i = c' i :=
      filter_congr fun i _ => ⟨hinj i _ _, fun h => by rw [h]⟩
    rw [this]
    set T := univ.filter fun i => c i = c' i
    have : b ^ 2 * (G ^ T.card * 1) = (Law.pi μ).E fun y => F y * (G ^ T.card * b) := by
      rw [Law.E_mul']; ring
    rw [this]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : (Law.pi μ).p y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (cond T y hy) (ind_nonneg _)) ((Law.pi μ).nonneg y)
  set m : ℝ := (Fintype.card K : ℝ) with hm
  set n := Fintype.card ι with hn
  have m0 : 0 < m := by rw [hm]; exact_mod_cast Fintype.card_pos
  have cnt : ∀ c : ι → K, ∑ c' : ι → K, ∏ i, (if c i = c' i then G else 1) ≤ (m + G) ^ n := by
    intro c
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
      fun i k => if c i = k then G else 1]
    rw [hn, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => by split_ifs <;> linarith) fun i _ => ?_
    have : m + G = ∑ k : K, (1 + if c i = k then G else 0) := by simp [sum_add_distrib, hm]
    rw [this]
    exact sum_le_sum fun k _ => by split_ifs <;> linarith
  set Z : (κ → Y) → ℝ := fun w => ∑ c : ι → K, F fun i => w (e i (c i)) with hZ
  have cardc : ((univ : Finset (ι → K)).card : ℝ) = m ^ n := by simp [hm, hn]
  have EZ : (Law.pi fun k => μ (π k)).E Z = m ^ n * b := by
    rw [hZ, Law.E_sum, sum_congr rfl fun c _ => marg μ π _ (fun i => he i (c i)) F, sum_const,
      nsmul_eq_mul, cardc]
  have EZ2 : (Law.pi fun k => μ (π k)).E (fun w => Z w * Z w) ≤ m ^ n * (b ^ 2 * (m + G) ^ n) := by
    simp only [hZ, sum_mul_sum, Law.E_sum]
    rw [← cardc, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun c _ => ?_
    refine (sum_le_sum fun c' _ => pair c c').trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (cnt c) (by positivity)
  have G0 : 0 < G := by linarith
  set t := 1 / (b * (m + G) ^ n) with ht
  have pt : ∀ w, 2 * t * Z w - t ^ 2 * (Z w * Z w)
      ≤ ind (∃ c : ι → K, patch I z (fun i => w (e i (c i))) ∈ B) := by
    intro w
    by_cases h : ∃ c : ι → K, patch I z (fun i => w (e i (c i))) ∈ B
    · rw [ind_pos h]; nlinarith [sq_nonneg (t * Z w - 1)]
    · have : Z w = 0 := sum_eq_zero fun c _ => ind_neg fun h' => h ⟨c, h'⟩
      rw [ind_neg h, this]; simp
  refine le_trans ?_ (Law.E_mono _ pt)
  rw [Law.E_sub, Law.E_mul, Law.E_mul, EZ]
  have k1 := mul_le_mul_of_nonneg_left EZ2 (sq_nonneg t)
  have k2 : 2 * t * (m ^ n * b) - t ^ 2 * (m ^ n * (b ^ 2 * (m + G) ^ n)) = (m / (m + G)) ^ n := by
    rw [ht, div_pow m]; field_simp; ring
  have k3 := one_add_mul_le_pow (a := -(G / (m + G))) (by
    have : G / (m + G) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith) n
  have k4 : 1 + -(G / (m + G)) = m / (m + G) := by field_simp; ring
  have k5 : n * (G / (m + G)) ≤ n * G / m := by
    rw [mul_div_assoc]; gcongr; linarith
  rw [k4] at k3
  linarith

lemma moment (L : Law κ) (A : κ → Prop) (N : κ → ℕ) {G a : ℝ} (ha : 0 ≤ a) (haG : a ≤ G / 2)
    (h : ∀ s : ℕ, G ^ (s + 1) * L.E (fun y => ind (A y ∧ s < N y)) < 1) :
    L.E (fun y => ind (A y) * a ^ N y) ≤ 2 := by
  have e : ∀ y, ind (A y) * a ^ N y
      = ∑ k ∈ range (univ.sup N + 1), a ^ k * ind (A y ∧ N y = k) := by
    intro y
    rw [sum_eq_single (N y)]
    · simp [mul_comm]
    · intro k _ hk; rw [ind_neg fun h => hk h.2.symm, mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le (le_sup (mem_univ y)))) h
  simp only [e, Law.E_sum, Law.E_mul]
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_geometric_two_le (univ.sup N + 1))
  have n0 : 0 ≤ L.E fun y => ind (A y ∧ N y = k) := L.E_nonneg fun _ => ind_nonneg _
  have G0 : 0 ≤ G := by linarith
  have : G ^ k * L.E (fun y => ind (A y ∧ N y = k)) ≤ 1 := by
    cases k with
    | zero => simpa using L.E_le fun _ => ind_le_one _
    | succ s =>
      exact le_trans (mul_le_mul_of_nonneg_left
        (L.E_mono fun y => ind_mono fun h => ⟨h.1, by omega⟩) (by positivity)) (h s).le
  have h2 : a ^ k ≤ (1 / 2) ^ k * G ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ha (by linarith) k
  have h3 := mul_le_mul_of_nonneg_right h2 n0
  have h4 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)
  linarith

theorem moment_bound : MomentBound := by
  intro ι Y _ _ μ Acc γ hpos hγ
  have hG : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) hγ.le
  obtain ⟨B, I, hp, hd, ha⟩ := partition μ hG Acc
  refine ⟨B, I, hp, fun s => ?_, fun y hy m hm => ?_, fun a h0 h1 => ?_⟩
  · have : (2 : ℝ) ^ (-(γ * (s + 1))) = 1 / (2 ^ γ) ^ (s + 1) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), one_div, ← Real.rpow_natCast]
      push_cast; rfl
    rw [this, lt_div_iff₀ (by positivity), mul_comm]; exact ha s
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have := hit (K := Fin m) (κ := ι × Fin m) μ hG (B y) (I y) y (hp.mem y hy) (hpos y hy)
      (hp.fixed y hy) (hd y hy) Prod.fst Prod.mk (fun _ _ => rfl) (fun _ _ _ h => (Prod.mk.inj h).2)
    rw [Fintype.card_fin] at this
    exact this
  · rw [Real.rpow_sub_one (by norm_num)] at h1
    exact moment _ _ _ h0 h1 ha

end PlainSigFloors
