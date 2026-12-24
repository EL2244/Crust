import EKEX.Geometry.Planes
import EKEX.Geometry.Containment

/-! # A symmetric function of a code cannot ignore any coordinate

Let a function of a random code be symmetric in many coordinates. Each of them that joins the coordinates on which a random
isometry acts takes away a fixed share of the variance, until the variance is negligible.

Let `a k` be the variance that is left when `k` of the symmetric coordinates are fixed. By Bessel's inequality the number
`k (1 - a (k - 1) / a k)` can hardly decrease with `k`. So either it is at least about `d` at the end, or it was below `d` all
along. In the second case `a k` grows only like `k.choose d`, from a point where it is all but zero, since few coordinates
say nothing about a random code. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] [DecidableEq I] {H c d k b e : ℕ} {S B M : Finset I} {i i' : I}
  {f : Code p I → ℝ}

/-- Exchanging two coordinates in `A` does not change `f`. -/
def SymmetricIn (A : Finset I) (f : Code p I → ℝ) : Prop := ∀ i ∈ A, ∀ j ∈ A, ∀ Y : Code p I, f (Y.restrict (Equiv.swap i j)) = f Y

omit [Fintype I] in
theorem SymmetricIn.mono (s : SymmetricIn S f) (le : B ⊆ S) : SymmetricIn B f := fun i a j b => s i (le a) j (le b)

/-- The variance that is left after averaging over the isometries of the coordinates outside `S`. -/
def remaining (H : ℕ) (f : Code p I → ℝ) (S : Finset I) : ℝ := (randomCode p I H).variance (average (space p S) f)

theorem remaining_compl (B : Finset I) : remaining H f Bᶜ = (randomCode p I H).variance (averageOn B f) := by
  rw [averageOn, dual_space]; rfl

/-- Exchanging a coordinate that matters with one that does not changes the function as much as it can. -/
theorem le_ex_sub_swap_sq (large : #S + (6 + e) ≤ Fintype.card I) (n : i ∉ S) (n' : i' ∉ insert i S)
    (inv : Invariant (space p (insert i S)) f) :
    2 * (1 - 1.03 / (p * 6 ^ e)) * ((randomCode p I H).variance f - remaining H f S) ≤
      (randomCode p I H).ex fun Y => (f Y - f (Y.restrict (Equiv.swap i i'))) ^ 2 := by
  have stable := stable_randomCode (space p S) H
  have a : Fixes (space p S) (.ofPerm (Equiv.swap i i')) := fixes_ofPerm fun j m =>
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact n m) (by rintro rfl; exact n' (mem_insert_of_mem m))
  rw [remaining, ← stable.ex_sub_average_sq]
  obtain ⟨h, eq⟩ : ∃ h : Code p I → ℝ, ∀ Y, h Y = f Y - average (space p S) f Y := ⟨_, fun _ => rfl⟩
  have b := stable.near_orthogonal (f := h) (x := Pi.single i 1) (e := e) (by have := room_space (p := p) S; omega)
    (by rw [dual_space]; exact single_mem_space (mem_compl.2 n) 1) (single_notMem_space n)
    (fun g k Y => by rw [eq, eq, inv g (space_insert (p := p) i S ▸ k), invariant_average _ f g (k.mono le_sup_left)])
    (fun Y => by rw [funext eq, average_sub, average_average le_rfl, sub_self]) a.inv (by
      rw [← space_insert, ← mem_smul, Isom.ofPerm_smul_code, mem_restrict_equiv]
      exact fun m => by simpa using mem_space.1 m i' n')
  rw [inv_inv] at b
  rw [Law.ex_congr _ (φ := fun Y : Code p I => (f Y - f (Y.restrict (Equiv.swap i i'))) ^ 2)
    (ψ := fun Y => h Y ^ 2 - 2 * (h Y * h ((.ofPerm (Equiv.swap i i') : Isom p I) • Y)) +
      h ((.ofPerm (Equiv.swap i i') : Isom p I) • Y) ^ 2) fun Y => by
      rw [eq, eq, invariant_average _ f _ a, Isom.ofPerm_smul_code]; ring,
    Law.ex_add, Law.ex_sub, Law.ex_const_mul, stable _ a fun Y => h Y ^ 2]
  simp only [← eq]; linarith

theorem average_erase_swap (symm : SymmetricIn (S \ M) f) (m : i ∈ S \ M) (m' : i' ∈ S \ M) (Y : Code p I) :
    average (space p (S.erase i)) f (Y.restrict (Equiv.swap i' i)) = average (space p (S.erase i')) f Y := by
  have := average_conj (.ofPerm (Equiv.swap i' i)) (space p (S.erase i')) f Y
  simp only [Isom.ofPerm_smul_code, symm i' m' i m] at this
  refine Eq.trans (congrArg (average · f _) ?_) this
  ext x
  rw [mem_restrict_equiv, mem_space, mem_space, ← (Equiv.swap i' i).forall_congr_right]
  refine forall_congr' fun j => imp_congr (not_congr ?_) Iff.rfl
  simp only [mem_sdiff] at m m'
  simp only [mem_erase, Equiv.swap_apply_def]; clear * - m m'; grind

theorem remaining_erase (symm : SymmetricIn (S \ M) f) (m : i ∈ S \ M) (m' : i' ∈ S \ M) :
    remaining H f (S.erase i') = remaining H f (S.erase i) := by
  rw [remaining, ← funext (average_erase_swap symm m m')]
  exact (stable_randomCode ⊥ H).variance (fixes_bot (.ofPerm (Equiv.swap i' i))) _

/-- The recursion: what one coordinate adds among `k - 1`, it nearly adds among `k`. -/
theorem share_step {θ : ℝ} (large : #S + (4 + e) ≤ Fintype.card I) (symm : SymmetricIn (S \ M) f) (m : i ∈ S \ M)
    (two : 2 ≤ #(S \ M)) (pos : 0 < remaining H f (S.erase i))
    (before : ∀ a ∈ S \ M, ∀ a' ∈ (S \ M).erase a, θ * remaining H f (S.erase i) ≤
      (#(S \ M) - 1) * (remaining H f (S.erase i) - remaining H f ((S.erase a).erase a'))) :
    (1 - 1.03 / (p * 6 ^ e)) * θ * remaining H f S ≤ #(S \ M) * (remaining H f S - remaining H f (S.erase i)) := by
  have β : (0 : ℝ) ≤ 1 - 1.03 / (p * 6 ^ e) := sub_nonneg.2 (div_le_one_of_le₀ (le_trans (by linarith [p_large (p := p)])
    (le_mul_of_one_le_right (p_pos (p := p)).le (one_le_pow₀ (by norm_num)))) (by positivity))
  have k1 : (0 : ℝ) < #(S \ M) - 1 := sub_pos.2 (by exact_mod_cast two)
  have b : #(S \ M) * remaining H f (S.erase i) ^ 2 ≤
      (#(S \ M) - (1 - 1.03 / (p * 6 ^ e)) * θ) * remaining H f (S.erase i) * remaining H f S := by
    refine bessel (u := fun a Y => average (space p (S.erase a)) f Y - (randomCode p I H).ex (average (space p (S.erase a)) f))
      ⟨i, m⟩ (fun a l => ?_) fun a l => ?_
    · rw [← Law.covariance, Law.covariance_comm, ← (stable_randomCode _ H).covariance_average (invariant_average _ _),
        average_average (space_mono (erase_subset a S)), Law.covariance_self]
      exact remaining_erase symm m l
    have pair (a') (l' : a' ∈ (S \ M).erase a) :
        (randomCode p I H).covariance (average (space p (S.erase a)) f) (average (space p (S.erase a')) f) ≤
          remaining H f (S.erase i) - (1 - 1.03 / (p * 6 ^ e)) * (θ * remaining H f (S.erase i) / (#(S \ M) - 1)) := by
      obtain ⟨ne, k⟩ := mem_erase.1 l'
      have inside : a' ∈ S.erase a := mem_erase.2 ⟨ne, (mem_sdiff.1 k).1⟩
      have x := le_ex_sub_swap_sq (H := H) (e := e) (f := average (space p (S.erase a)) f) (i' := a)
        (by have := card_erase_add_one inside; have := card_erase_add_one (mem_sdiff.1 l).1; omega) (notMem_erase a' (S.erase a))
        (by rw [insert_erase inside]; exact notMem_erase a S) (by rw [insert_erase inside]; exact invariant_average _ _)
      have y := (randomCode p I H).variance_eq fun Y => average (space p (S.erase a)) f Y - average (space p (S.erase a')) f Y
      rw [Law.ex_sub, (stable_randomCode _ H).ex_average, (stable_randomCode _ H).ex_average, sub_self] at y
      have z : ((randomCode p I H).variance fun Y => average (space p (S.erase a)) f Y - average (space p (S.erase a')) f Y) =
          remaining H f (S.erase a) + remaining H f (S.erase a') -
            2 * (randomCode p I H).covariance (average (space p (S.erase a)) f) (average (space p (S.erase a')) f) := by
        simp only [remaining, Law.variance, Law.covariance, ← Law.ex_const_mul, ← Law.ex_add]
        rw [← Law.ex_sub]; exact Law.ex_congr _ fun Y => by rw [Law.ex_sub]; ring
      simp only [average_erase_swap symm l k] at x
      rw [remaining, average_average (space_mono (erase_subset _ _)), ← remaining, ← remaining, remaining_erase symm m l] at x
      rw [remaining_erase symm m l, remaining_erase symm m k] at z
      linarith only [x, y, z, mul_le_mul_of_nonneg_left ((div_le_iff₀' k1).2 (before a l a' l')) β]
    rw [← add_sum_erase _ _ l, ← Law.covariance, Law.covariance_self, ← remaining, remaining_erase symm m l]
    refine (add_le_add le_rfl (sum_le_sum pair)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem l, Nat.cast_sub (by omega), Nat.cast_one]
    generalize (1 - 1.03 / ((p : ℝ) * 6 ^ e)) = r
    field_simp; ring
  exact le_of_mul_le_mul_left (by linarith only [b]) pos

omit [DecidableEq I] in
/-- Few coordinates say nothing about a random code. -/
theorem remaining_le (even : 2 * H ≤ Fintype.card I) (long : 130 ≤ Fintype.card I) (bounded : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1)
    (S : Finset I) : remaining H f S ≤ 1.05 * (p ^ #S / p ^ H) := by
  classical
  refine le_trans ?_ (dim_space (p := p) S ▸ pr_not_detects even long (space p S))
  obtain ⟨X, same⟩ : ∃ X, ∀ Y, SelfOrthogonal H Y → Detects Y (space p S) → average (space p S) f Y = average (space p S) f X := by
    by_cases ex : ∃ X, SelfOrthogonal H X ∧ Detects X (space p S)
    case neg => exact ⟨⊥, fun Y s d => absurd ⟨Y, s, d⟩ ex⟩
    obtain ⟨X, s, d⟩ := ex
    exact ⟨X, fun Y t k => let ⟨g, a, e⟩ := witt_of_detects s t d k; e ▸ invariant_average _ f g a X⟩
  rw [Law.pr_eq]
  refine (Law.variance_le_ex_sub_sq _ _ (average (space p S) f X)).trans (Law.ex_mono_support _ fun Y m => ?_)
  have x := average_mem (W := space p S) bounded X; have y := average_mem (W := space p S) bounded Y
  split
  · exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  · next k => rw [same Y ((mem_support_randomCode even).1 m) (not_not.1 k)]; simp

/-- For codes of dimension `H` and at most `c` symmetric coordinates, each coordinate takes away a share `d / c` of the
variance as long as that exceeds `2 ^ (-b)`. The number `k` is auxiliary; `d + d / p` is a good choice. -/
def Decays (p c H d k b : ℕ) : Prop :=
  d ≤ k ∧ k ≤ c ∧ 2 ^ (b + 1) * p ^ (k + 2) * c.descFactorial d ≤ p ^ H * k.descFactorial d

instance (p c H d k b : ℕ) : Decidable (Decays p c H d k b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Either the variance is negligible, or each symmetric coordinate takes away its share. -/
theorem small_or_share (even : 2 * H ≤ Fintype.card I) (long : 130 ≤ Fintype.card I) (bounded : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1)
    (few : #M ≤ 2) (dk : d ≤ k) (large : #S + (8 + e) ≤ Fintype.card I) (symm : SymmetricIn (S \ M) f) :
    remaining H f S * k.descFactorial d ≤ 2 * (p ^ (k + 2) / p ^ H) * (max #(S \ M) k).descFactorial d ∨
      k < #(S \ M) ∧ ∀ i ∈ S \ M,
        d * (1 - 0.00003 / 6 ^ e) * remaining H f S ≤ #(S \ M) * (remaining H f S - remaining H f (S.erase i)) := by
  have q := p_large (p := p)
  induction hn : #(S \ M) using Nat.strong_induction_on generalizing S e with | _ n ih
  rcases le_or_gt n k with le | lt
  · rw [max_eq_right le]
    refine .inl (mul_le_mul_of_nonneg_right ((remaining_le even long bounded S).trans (mul_le_mul (by norm_num)
      (div_le_div_of_nonneg_right (p_pow_le ?_) (by positivity)) (by positivity) zero_le_two)) (Nat.cast_nonneg _))
    have := le_card_sdiff M S; omega
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have earlier (a) (m : a ∈ S \ M) := ih n (by omega) (S := S.erase a) (e := e + 1)
    (by have := card_erase_add_one (mem_sdiff.1 m).1; omega) (symm.mono (sdiff_subset_sdiff (erase_subset a S) le_rfl))
    (by rw [erase_sdiff_comm, card_erase_of_mem m, hn]; rfl)
  rw [max_eq_left (by omega)] at earlier ⊢
  refine or_iff_not_imp_left.2 fun big => ⟨lt, fun i m => ?_⟩
  have R0 : 0 ≤ remaining H f S := Law.variance_nonneg ..
  have y0 : (0 : ℝ) ≤ 1 / 6 ^ e := by positivity
  by_cases small : remaining H f (S.erase i) * k.descFactorial d ≤ 2 * (p ^ (k + 2) / p ^ H) * n.descFactorial d
  · -- The variance has just outgrown the binomial coefficients.
    have K0 : (0 : ℝ) < k.descFactorial d := Nat.cast_pos.2 (Nat.descFactorial_pos.2 dk)
    have ratio := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_descFactorial n d)
    push_cast [Nat.cast_sub (show d ≤ n + 1 by omega)] at ratio ⊢
    have nd : (0 : ℝ) ≤ n + 1 - d := sub_nonneg.2 (by exact_mod_cast (by omega : d ≤ n + 1))
    have : (n + 1) * remaining H f (S.erase i) ≤ (n + 1 - d) * remaining H f S := le_of_mul_le_mul_right (by
      linarith only [mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ n + 1 by positivity),
        mul_le_mul_of_nonneg_left (not_le.1 big).le nd, congrArg (2 * ((p : ℝ) ^ (k + 2) / p ^ H) * ·) ratio]) K0
    rw [div_eq_mul_one_div]
    linarith only [this, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) y0) R0]
  have later (a) (l : a ∈ S \ M) := (earlier a l).resolve_left (remaining_erase symm m l ▸ small)
  have step := share_step (H := H) (e := e + 4) (θ := d * (1 - 0.00003 / 6 ^ (e + 1))) (by omega) symm m
    (by have := (later i m).1; omega) ((Law.variance_nonneg ..).lt_of_ne' fun z => small (by
      rw [show remaining H f (S.erase i) = 0 from z, zero_mul]; positivity))
    fun a l a' l' => by simpa [hn, remaining_erase symm m l] using (later a l).2 a' (by rwa [erase_sdiff_comm])
  rw [hn] at step
  refine le_trans (mul_le_mul_of_nonneg_right ?_ R0) step
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  have β : (1.03 : ℝ) / (p * 6 ^ (e + 4)) ≤ 1.03 / (37 * 6 ^ (e + 4)) := by gcongr
  have : (0 : ℝ) ≤ 1.03 / (p * 6 ^ (e + 4)) * (0.00003 / 6 ^ (e + 1)) := by positivity
  have u : (1.03 : ℝ) / (37 * 6 ^ (e + 4)) + 0.00003 / 6 ^ (e + 1) = (1.03 / 47952 + 0.000005) * (1 / 6 ^ e) := by
    rw [pow_add, pow_add]; field_simp; norm_num
  rw [div_eq_mul_one_div]
  linarith only [β, this, u, y0]

/-- One more coordinate takes away a share `d / c` of the variance, unless the variance is negligible. -/
theorem Decays.step (D : Decays p c H d k b) (even : 2 * H ≤ Fintype.card I) (long : 130 ≤ Fintype.card I)
    (bounded : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (few : #M ≤ 2) (large : 8 ≤ #B) (count : #(Bᶜ \ M) ≤ c) (symm : SymmetricIn (Bᶜ \ M) f)
    (m : i ∈ Bᶜ \ M) :
    (randomCode p I H).variance (averageOn B f) ≤ 1 / 2 ^ b ∨ (randomCode p I H).variance (averageOn (insert i B) f) ≤
      (1 - 0.99997 * d / c) * (randomCode p I H).variance (averageOn B f) := by
  have q := p_pos (p := p)
  rw [← remaining_compl, ← remaining_compl, compl_insert]
  refine (small_or_share (e := 0) even long bounded few D.1 (by have := card_compl_add_card B; omega) symm).imp
    (fun small => ?_) fun ⟨lt, share⟩ => ?_
  · refine le_of_mul_le_mul_right (small.trans ?_) (Nat.cast_pos.2 (Nat.descFactorial_pos.2 D.1))
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.descFactorial_le d (max_le count D.2.1))) (by positivity)).trans ?_
    have := (Nat.cast_le (α := ℝ)).2 D.2.2
    push_cast at this
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ 2] at this; linarith
  · have share := share i m
    have c0 : (0 : ℝ) < c := Nat.cast_pos.2 (by omega)
    have mono : remaining H f (Bᶜ.erase i) ≤ remaining H f Bᶜ :=
      (stable_randomCode _ H).variance_average_mono (space_mono (erase_subset _ _)) f
    rw [pow_zero] at share
    rw [one_sub_div c0.ne', div_mul_eq_mul_div, le_div_iff₀ c0]
    linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 count) (sub_nonneg.2 mono)]

/-- **Decay of the variance.** It falls geometrically with the number of coordinates `B'` that join `B`. -/
theorem Decays.variance_le (D : Decays p c H d k b) (even : 2 * H ≤ Fintype.card I) (long : 130 ≤ Fintype.card I)
    (bounded : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (few : #M ≤ 2) (large : 8 ≤ #B) (count : #(Bᶜ \ M) ≤ c) (symm : SymmetricIn (Bᶜ \ M) f)
    {B' : Finset I} (sub : B' ⊆ Bᶜ \ M) :
    (randomCode p I H).variance (averageOn (B ∪ B') f) ≤
      max (1 / 2 ^ b) ((1 - 0.99997 * (d : ℝ) / c) ^ #B' * (randomCode p I H).variance (averageOn B f)) := by
  induction B' using Finset.induction_on with
  | empty => simp
  | insert i B' n ih =>
    obtain ⟨m, sub⟩ := insert_subset_iff.1 sub
    have less : (B ∪ B')ᶜ \ M ⊆ Bᶜ \ M := sdiff_subset_sdiff (compl_subset_compl.2 subset_union_left) le_rfl
    have mono := (stable_randomCode _ H).variance_average_mono (dual_le_dual (space_mono (p := p) (subset_insert i (B ∪ B')))) f
    rw [union_insert, card_insert_of_notMem n, le_max_iff]
    rcases le_max_iff.1 (ih sub) with small | ih
    · exact .inl (mono.trans small)
    refine (D.step (i := i) even long bounded few (large.trans (card_le_card subset_union_left)) ((card_le_card less).trans count)
      (symm.mono less) (by simpa [n] using m)).imp mono.trans fun step => step.trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (div_le_one_of_le₀ ?_ (Nat.cast_nonneg c)))
    linarith [(Nat.cast_le (α := ℝ)).2 (D.1.trans D.2.1), Nat.cast_nonneg (α := ℝ) d]

end EKEX.Geometry
