import Shared.Probability.Birthday
import QuantumEvenMansour.Embedding.Geometry
import QuantumEvenMansour.Embedding.Harmonic
import QuantumEvenMansour.Embedding.Wave

/-! # The Gram matrix on harmonic vectors

Let T send a table to its normalized indicator, and let D send it to its wave. The inner product of two indicators depends
on the entries of one table that lie *outside* the rows and columns of the other. On harmonic vectors, adding constants
to rows and columns turns these into the few entries that lie *inside*. This gives a sparse matrix G with T†T = G.
The same device gives D = T G. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)

/-- The inner product of the indicators of two compatible tables of sizes `s` and `t` with `j` entries in common. -/
def overlap (N s t j : ℕ) : ℝ := √(N.descFactorial s) * √(N.descFactorial t) / N.descFactorial (s + t - j)

theorem overlap_nonneg (N s t j : ℕ) : 0 ≤ overlap N s t j := by unfold overlap; positivity

theorem overlap_self {N t j k : ℕ} (le : t ≤ N) (sum : j + k = t) : overlap N t t j = 1 / (N - t).descFactorial k := by
  have : (N.descFactorial t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 le).ne'
  rw [overlap, Real.mul_self_sqrt (Nat.cast_nonneg _), ← Nat.descFactorial_mul_descFactorial (by omega : t ≤ t + t - j),
    show t + t - j - t = k by omega, Nat.cast_mul, mul_comm, ← div_div, div_self this]

variable {X : Type} [Fintype X] [DecidableEq X] {o : Option (Bool × X)} {t : ℕ} {h : Table X → ℝ} {I I' : Table X}

/-! ## A family of matrices that agree on harmonic vectors -/

/-- Keeps some entries `S` of `I`, and weighs the other entries of `I'` by `m`. -/
def kernel (o : Option (Bool × X)) (c : ℕ → ℝ) (m : X × X → ℝ) (I I' : Table X) : ℝ :=
  ∑ S ∈ (I ∩ I').powerset with Pinned o S, c #S * ∏ e ∈ I' \ S, m e

theorem sum_kernel_shift (hh : h ∈ harmonic o t) (c : ℕ → ℝ) (I : Table X) {m m' : X × X → ℝ} (row column : X → ℝ)
    (shift : ∀ e, m' e = m e + row e.1 + column e.2) :
    ∑ I', h I' * kernel o c m' I I' = ∑ I', h I' * kernel o c m I I' := by
  have regroup (m : X × X → ℝ) :
      ∑ I', h I' * kernel o c m I I' = ∑ S ∈ I.powerset with Pinned o S, c #S * evaluate h S m := by
    simp only [kernel, evaluate, mul_sum, mul_ite, mul_zero, ← sum_filter, mul_left_comm (h _)]
    refine sum_comm' fun I' S => ?_
    simp only [mem_univ, mem_filter, mem_powerset, subset_inter_iff]
    tauto
  rw [regroup, regroup]
  exact sum_congr rfl fun S hS => by rw [evaluate_shift hh (mem_filter.1 hS).2 row column shift]

theorem kernel_of_vanishing (c : ℕ → ℝ) {m : X × X → ℝ} (zero : ∀ e ∈ I, m e = 0) :
    kernel o c m I I' = if Pinned o (I ∩ I') then c #(I ∩ I') * ∏ e ∈ I' \ I, m e else 0 := by
  rw [kernel, sum_filter, sum_eq_single_of_mem (I ∩ I') (mem_powerset_self _), sdiff_inter_self_right]
  intro S hS ne
  obtain ⟨e, he, out⟩ := not_subset.1 fun sub => ne (Subset.antisymm (mem_powerset.1 hS) sub)
  rw [prod_eq_zero (mem_sdiff.2 ⟨(mem_inter.1 he).2, out⟩) (zero e (mem_inter.1 he).1), mul_zero, ite_self]

/-- The entries with both points recorded. -/
def inside (I : Table X) (e : X × X) : ℝ := if ∀ b, side b e ∈ ends b I then 1 else 0

/-- The entries with neither point recorded. -/
def outside (I : Table X) (e : X × X) : ℝ := if ∀ b, side b e ∉ ends b I then 1 else 0

/-- The entries with only the output recorded, counted negatively. -/
def across (I : Table X) (e : X × X) : ℝ := if e.1 ∉ ends false I ∧ e.2 ∈ ends true I then -1 else 0

theorem sum_kernel_outside (hh : h ∈ harmonic o t) (c : ℕ → ℝ) (I : Table X) :
    ∑ I', h I' * kernel o c (outside I) I I' = ∑ I', h I' * kernel o c (inside I) I I' :=
  sum_kernel_shift hh c I (fun u => if u ∈ ends false I then 0 else 1)
    (fun v => if v ∈ ends true I then -1 else 0) fun e => by
    by_cases h1 : e.1 ∈ ends false I <;> by_cases h2 : e.2 ∈ ends true I <;> simp [outside, inside, side, h1, h2]

theorem sum_kernel_across (hh : h ∈ harmonic o t) (c : ℕ → ℝ) (I : Table X) :
    ∑ I', h I' * kernel o c (across I) I I' = ∑ I', h I' * kernel o c (inside I) I I' :=
  sum_kernel_shift hh c I (fun _ => 0) (fun v => if v ∈ ends true I then -1 else 0) fun e => by
    by_cases h1 : e.1 ∈ ends false I <;> by_cases h2 : e.2 ∈ ends true I <;> simp [across, inside, side, h1, h2]

/-! ## The matrix G -/

/-- It joins only tables that record the same points. -/
def gram (o : Option (Bool × X)) (t : ℕ) (I I' : Table X) : ℝ :=
  if I ∈ level o t ∧ I' ∈ level o t ∧ ∀ b, ends b I' = ends b I then
    ∑ S ∈ (I ∩ I').powerset with Pinned o S, overlap (card X) t t #S
  else 0

/-- The vector G h. -/
def gramOp (o : Option (Bool × X)) (t : ℕ) (h : Table X → ℝ) (I : Table X) : ℝ := ∑ I', h I' * gram o t I I'

theorem gram_eq_zero (out : I ∉ level o t) (I' : Table X) : gram o t I I' = 0 := ite_eq_right fun h => out h.1

theorem gramOp_eq_zero (out : I ∉ level o t) : gramOp o t h I = 0 := by simp [gramOp, gram_eq_zero out]

theorem kernel_inside (hI : IsMatching I) (pinned : Pinned o I) (le : #I ≤ t) (hI' : I' ∈ level o t) :
    kernel o (overlap (card X) #I t) (inside I) I I' = gram o t I I' := by
  obtain ⟨matching, size, -⟩ := mem_level.1 hI'
  have product (S) (hS : S ∈ {S ∈ (I ∩ I').powerset | Pinned o S}) :
      ∏ e ∈ I' \ S, inside I e = if ∀ b, ends b I' = ends b I then 1 else 0 := by
    have sub : S ⊆ I := (mem_powerset.1 (mem_filter.1 hS).1).trans inter_subset_left
    suffices (∀ e ∈ I' \ S, ∀ b, side b e ∈ ends b I) ↔ ∀ b, ends b I' = ends b I by
      by_cases same : ∀ b, ends b I' = ends b I
      · rw [ite_eq_left same]
        exact prod_eq_one fun e he => ite_eq_left (this.2 same e he)
      · simp only [inside, prod_boole, this, same, ite_false]
    refine ⟨fun all b => eq_of_subset_of_card_le (fun y hy => ?_) ?_,
      fun same e he b => same b ▸ side_mem_ends b (mem_sdiff.1 he).1⟩
    · obtain ⟨e, he, rfl⟩ := mem_ends.1 hy
      by_cases kept : e ∈ S
      · exact side_mem_ends b (sub kept)
      · exact all e (mem_sdiff.2 ⟨he, kept⟩) b
    · rwa [card_ends hI, card_ends matching, size]
  rw [kernel, gram]
  by_cases same : ∀ b, ends b I' = ends b I
  · have equal : #I = t := by rw [← card_ends hI true, ← same, card_ends matching, size]
    rw [ite_eq_left ⟨mem_level.2 ⟨hI, equal, pinned⟩, hI', same⟩]
    exact sum_congr rfl fun S hS => by rw [product S hS, ite_eq_left same, mul_one, equal]
  · rw [ite_eq_right fun h => same h.2.2]
    exact sum_eq_zero fun S hS => by rw [product S hS, ite_eq_right same, mul_zero]

/-! ## T†T = G -/

/-- The normalized indicator of the permutations that contain `I`. -/
def ind (I : Table X) (P : Perm X) : ℝ := if Extends P I then √((card X).descFactorial #I) else 0

theorem ind_eq_zero (h : ¬IsMatching I) : ind I = 0 := funext fun _ => ite_eq_right (mt isMatching_of_extends h)

theorem inner_ind_ind (hI : IsMatching I) (hI' : IsMatching I') (pinned : Pinned o I) (pinned' : Pinned o I') :
    ⟪ind I, ind I'⟫ = kernel o (overlap (card X) #I #I') (outside I) I I' := by
  have both : ⟪ind I, ind I'⟫ =
      √((card X).descFactorial #I) * √((card X).descFactorial #I') * (unif (Perm X)).pr fun P => Extends P (I ∪ I') := by
    rw [inner_eq_expect, pr_eq_expect, mul_expect]
    refine expect_congr rfl fun P _ => ?_
    rw [ind, ind, ite_zero_mul_ite_zero, mul_ite, mul_one, mul_zero]
    exact if_congr forall_mem_union.symm rfl rfl
  have product : ∏ e ∈ I' \ I, outside I e = if IsMatching (I ∪ I') then 1 else 0 := by
    simp only [outside, prod_boole, ← isMatching_union hI hI']
  rw [both, kernel_of_vanishing (m := outside I) _ fun e he => ite_eq_right fun h => h true (side_mem_ends true he), product]
  by_cases compatible : IsMatching (I ∪ I')
  · have common : Pinned o (I ∩ I') := fun x hx => by
      obtain ⟨y, hy⟩ := pinned x hx
      obtain ⟨y', hy'⟩ := pinned' x hx
      have same := eq_of_side compatible x.1 (mem_union_left _ hy) (mem_union_right _ hy') (by simp only [side_entry])
      exact ⟨y', mem_inter.2 ⟨same ▸ hy, hy'⟩⟩
    have chance : ((unif (Perm X)).pr fun P => Extends P (I ∪ I')) = 1 / (card X).descFactorial #(I ∪ I') :=
      pr_perm_forall_mem_eq (I ∪ I') (x := Prod.fst) (y := Prod.snd)
        (fun _ ha _ hb => eq_of_side (b := false) compatible ha hb) fun _ ha _ hb => eq_of_side (b := true) compatible ha hb
    rw [ite_eq_left common, ite_eq_left compatible, chance, card_union, overlap]
    ring
  · rw [Law.pr_eq_zero _ fun P => mt isMatching_of_extends compatible, ite_eq_right compatible]
    simp

theorem inner_ind_combine (hh : h ∈ harmonic o t) (pinned : Pinned o I) (le : #I ≤ t) :
    ⟪ind I, combine ind h⟫ = gramOp o t h I := by
  by_cases hI : IsMatching I
  swap
  · rw [ind_eq_zero hI, wInner_zero_left, gramOp_eq_zero fun mem => hI (mem_level.1 mem).1]
  calc ⟪ind I, combine ind h⟫ = ∑ I', h I' * kernel o (overlap (card X) #I t) (outside I) I I' := by
        rw [inner_comm, combine_inner]
        refine sum_harmonic_congr hh fun I' hI' => ?_
        obtain ⟨matching, size, pinned'⟩ := mem_level.1 hI'
        rw [inner_comm, inner_ind_ind hI matching pinned pinned', size]
    _ = ∑ I', h I' * kernel o (overlap (card X) #I t) (inside I) I I' := sum_kernel_outside hh _ I
    _ = gramOp o t h I := sum_harmonic_congr hh fun _ => kernel_inside hI pinned le

/-! ## D = T G -/

/-- Only one term of this sum is nonzero: that of the entries of `P` with the same outputs as `I`. -/
theorem wave_eq_sum (le : t ≤ card X) (hI : I ∈ level none t) (P : Perm X) :
    wave I P = ∑ J ∈ level none t, kernel none (overlap (card X) t t) (across J) J I * ind J P := by
  obtain ⟨matching, size, -⟩ := mem_level.1 hI
  have value (J : Table X) : kernel none (overlap (card X) t t) (across J) J I = overlap (card X) t t #(J ∩ I) *
      if ∀ e ∈ I \ J, e.1 ∉ ends false J ∧ e.2 ∈ ends true J then (-1) ^ #(I \ J) else 0 := by
    rw [kernel_of_vanishing (m := across J) _ fun e he => ite_eq_right fun h => h.1 (side_mem_ends false he),
      ite_eq_left (pinned_none _)]
    simp only [across, prod_ite_zero, prod_const]
  obtain ⟨K, hK⟩ : ∃ K : Table X, K = I.image fun e => (P.symm e.2, e.2) := ⟨_, rfl⟩
  have memK {e} (he : e ∈ I) : (P.symm e.2, e.2) ∈ K := hK ▸ mem_image_of_mem _ he
  have has : Extends P K := hK ▸ forall_mem_image.2 fun e _ => P.apply_symm_apply e.2
  have sizeK : #K = t := by
    rw [hK, ← size]
    exact card_image_of_injOn fun a ha b hb h => eq_of_side (b := true) matching ha hb (Prod.mk.inj h).2
  have lacking : I \ K = {e ∈ I | P e.1 ≠ e.2} := by
    rw [sdiff_eq_filter]
    exact filter_congr fun e he => not_congr ⟨has e, fun h => by simpa [P.symm_apply_eq.2 h.symm] using memK he⟩
  rw [sum_eq_single_of_mem K (mem_level.2 ⟨isMatching_of_extends has, sizeK, pinned_none _⟩)]
  · have fits : (∀ e ∈ I \ K, e.1 ∉ ends false K ∧ e.2 ∈ ends true K) ↔ Fits I P := by
      rw [lacking]
      refine ⟨fun all => ⟨matching, fun e he e' he' joined => ?_⟩, fun fits e he => ?_⟩
      · refine eq_of_side (b := true) matching he he' (not_not.1 fun ne => ?_)
        exact (all e (mem_filter.2 ⟨he, fun h => ne (h.symm.trans joined)⟩)).1
          (mem_ends.2 ⟨_, memK he', P.symm_apply_eq.2 joined.symm⟩)
      · obtain ⟨he, lacks⟩ := mem_filter.1 he
        refine ⟨fun mem => ?_, mem_ends.2 ⟨_, memK he, rfl⟩⟩
        obtain ⟨a, ha, same⟩ := mem_ends.1 mem
        obtain ⟨e', he', rfl⟩ := mem_image.1 (hK ▸ ha)
        have joined : P e.1 = e'.2 := (P.symm_apply_eq.1 same).symm
        exact lacks (joined.trans (congrArg Prod.snd (fits.2 e he e' he' joined)).symm)
    rw [value, if_congr fits rfl rfl, wave_eq, ind, ite_eq_left has, sizeK, size,
      overlap_self le (k := #(I \ K)) (by rw [inter_comm, add_comm, card_sdiff_add_card_inter, size]), lacking, amp, missing]
    split_ifs <;> ring
  · intro J hJ ne
    by_contra nonzero
    have hasJ : Extends P J := (ite_ne_right_iff.1 (right_ne_zero_of_mul nonzero)).1
    have all := (ite_ne_right_iff.1 (right_ne_zero_of_mul (value J ▸ left_ne_zero_of_mul nonzero))).1
    refine ne (eq_of_subset_of_card_le (hK ▸ image_subset_iff.2 fun e he => ?_) (by rw [sizeK, (mem_level.1 hJ).2.1])).symm
    obtain ⟨a, ha, (same : a.2 = e.2)⟩ := mem_ends.1 (show e.2 ∈ ends true J from
      if mem : e ∈ J then side_mem_ends true mem else (all e (mem_sdiff.2 ⟨he, mem⟩)).2)
    rwa [← same, P.symm_apply_eq.2 (hasJ a ha).symm]

theorem combine_wave (le : t ≤ card X) (hh : h ∈ harmonic none t) : combine wave h = combine ind (gramOp none t h) := by
  funext P
  rw [combine_apply, combine_apply]
  calc ∑ I, h I * wave I P
      = ∑ J ∈ level none t, (∑ I, h I * kernel none (overlap (card X) t t) (across J) J I) * ind J P := by
        rw [sum_harmonic_congr hh fun I hI => wave_eq_sum le hI P]
        simp only [mul_sum, sum_mul, mul_assoc]
        exact sum_comm
    _ = ∑ J ∈ level none t, gramOp none t h J * ind J P := by
        refine sum_congr rfl fun J hJ => ?_
        obtain ⟨matching, rfl, pinned⟩ := mem_level.1 hJ
        rw [sum_kernel_across hh, sum_harmonic_congr hh fun _ => kernel_inside matching pinned le_rfl, gramOp]
    _ = ∑ J, gramOp none t h J * ind J P := sum_subset (subset_univ _) fun J _ out => by rw [gramOp_eq_zero out, zero_mul]

end QuantumEvenMansour.Waves
