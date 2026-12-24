import PermutedCodes.Tower.Constants

/-!
# The rational points of the tower

Call `c ∈ K` *split* if its trace `c ^ ℓ + c` is not zero. The right-hand side of the tower's equation is the norm of `c`
divided by its trace, so it is a nonzero element of the subfield. It is therefore the trace of exactly `ℓ` elements, all of
them split again. So each of the `ℓ ^ 2 - ℓ` split elements starts `ℓ ^ r` solutions of the equations of level `r`.

These solutions give `ℓ ^ r` distinct zeros of the function `x₀ - c`. Since that is its degree, they are all rational.
-/

noncomputable section

namespace PermutedCodes.Tower

open Finset Classical

variable {K : Type} [Field K] [Fintype K] {ℓ r : ℕ} {b c : K}

/-- The solutions of the equations of level `r` that start with `c`. -/
def paths (ℓ r : ℕ) (c : K) : Finset (Fin (r + 1) → K) :=
  {a | a 0 = c ∧ ∀ i : Fin r, Follows ℓ (a i.castSucc) (a i.succ)}

variable (K) in
/-- The positions of the code: the solutions of the equations of level `r` that start with a split element. -/
abbrev Point (ℓ r : ℕ) := {a : Fin (r + 1) → K // a 0 ^ ℓ + a 0 ≠ 0 ∧ ∀ i : Fin r, Follows ℓ (a i.castSucc) (a i.succ)}

theorem paths_succ : paths ℓ (r + 1) c = (({b | Follows ℓ c b} : Finset K).biUnion (paths ℓ r)).image (Fin.cons c) := by
  ext a
  induction a using Fin.consCases with | _ a₀ a
  simp +contextual [paths, Fin.forall_fin_succ (n := r), Fin.cons_inj, eq_comm (a := c), and_comm]

/-! ## Counting the points -/

section Counting

variable (hK : IsSquareField K ℓ)
include hK

omit [Field K] in
private theorem ell_pos : 0 < ℓ := two_pos.trans_le hK.two_le

private theorem conj_conj (c : K) : (c ^ ℓ) ^ ℓ = c := by
  rw [← pow_mul, ← sq, ← hK.card, FiniteField.pow_card]

/-- Every element of the subfield is the trace of `ℓ` elements, since `ℓ` fibers of size at most `ℓ` cover `K`. -/
theorem card_trace_eq {u : K} (hu : u ^ ℓ = u) : #{b : K | b ^ ℓ + b = u} = ℓ := by
  have := hK.charP
  have small (u : K) : #{b : K | b ^ ℓ + b = u} ≤ ℓ := by
    obtain empty | ⟨c, hc⟩ := eq_empty_or_nonempty ({b : K | b ^ ℓ + b = u} : Finset K)
    · simp [empty]
    refine (card_le_card_of_injOn (· + c) (fun b hb => ?_) fun _ _ _ _ => add_right_cancel).trans hK.card_kernel.le
    simp only [mem_coe, mem_filter, mem_univ, true_and, hK.add_pow (F := K)] at hb hc ⊢
    linear_combination hb + hc + CharTwo.add_self_eq_zero u
  have total := card_eq_sum_card_fiberwise (s := univ) (t := {u : K | u ^ ℓ + u = 0}) (f := fun b : K => b ^ ℓ + b)
    fun b _ => by simp [hK.add_pow (F := K), conj_conj hK, add_comm b, CharTwo.add_self_eq_zero]
  refine (small u).eq_of_not_lt fun lt => ?_
  have := sum_lt_sum (s := {u : K | u ^ ℓ + u = 0}) (fun u _ => small u) ⟨u, by simp [hu, CharTwo.add_self_eq_zero], lt⟩
  simp [← total, hK.card_kernel, hK.card, sq] at this

theorem follows_iff_trace_eq (hc : c ^ ℓ + c ≠ 0) : Follows ℓ c b ↔ b ^ ℓ + b = c ^ ℓ * c / (c ^ ℓ + c) := by
  have c0 : c ≠ 0 := fun h => hc (by simp [h, (ell_pos hK).ne'])
  rw [eq_div_iff hc, Follows, ← mul_left_inj' c0, mul_assoc, add_mul _ 1, ← pow_succ,
    Nat.sub_add_cancel (ell_pos hK), one_mul]

theorem split_of_follows (hc : c ^ ℓ + c ≠ 0) (h : Follows ℓ c b) : b ^ ℓ + b ≠ 0 := fun hb => by
  have c0 : c = 0 := by simpa [Follows, hb, (ell_pos hK).ne'] using h.symm
  simp [c0, (ell_pos hK).ne'] at hc

theorem card_followers (hc : c ^ ℓ + c ≠ 0) : #{b : K | Follows ℓ c b} = ℓ := by
  simp only [follows_iff_trace_eq hK hc]
  exact card_trace_eq hK (by rw [div_pow, mul_pow, hK.add_pow (F := K), conj_conj hK, mul_comm, add_comm])

theorem card_paths (hc : c ^ ℓ + c ≠ 0) : #(paths ℓ r c) = ℓ ^ r := by
  induction r generalizing c with
  | zero => exact card_eq_one.2 ⟨fun _ => c, by ext; simp [paths, funext_iff]⟩
  | succ r ih =>
    rw [paths_succ, card_image_of_injective _ fun _ _ h => (Fin.cons_inj.1 h).2, card_biUnion,
      sum_congr rfl fun b hb => ih (split_of_follows hK hc (mem_filter.1 hb).2), sum_const, card_followers hK hc,
      smul_eq_mul, pow_succ']
    exact fun b _ b' _ ne => disjoint_left.2 fun a h h' => ne ((mem_filter.1 h).2.1.symm.trans (mem_filter.1 h').2.1)

theorem card_point : Nat.card (Point K ℓ r) = (ℓ ^ 2 - ℓ) * ℓ ^ r := by
  have split : #{c : K | c ^ ℓ + c ≠ 0} = ℓ ^ 2 - ℓ := by
    rw [filter_not, ← compl_eq_univ_sdiff, card_compl, hK.card_kernel, hK.card]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← split, ← smul_eq_mul, ← sum_const,
    card_eq_sum_card_fiberwise (f := (· 0)) (t := {c : K | c ^ ℓ + c ≠ 0}) fun a ha => by simp_all]
  refine sum_congr rfl fun c hc => (congrArg card ?_).trans (card_paths hK (mem_filter.1 hc).2)
  ext a
  by_cases h : a 0 = c <;> simp_all [paths]

end Counting

/-! ## Their places -/

namespace Level

variable (X : Level K ℓ r)

/-- The coordinate functions `x₀, …, x_r`. -/
def coords (i : Fin (r + 1)) : X.F := X.x i

/-- A place at which the coordinates take the values `a`, if there is one. -/
def placeAt (a : Fin (r + 1) → K) : Place K X.F :=
  if h : ∃ P : Place K X.F, ∀ i, P.HasValue (X.coords i) (a i) then h.choose else X.infinity

omit [Fintype K] in
theorem hasValue_placeAt {a : Fin (r + 1) → K} (ha : ∀ i : Fin r, Follows ℓ (a i.castSucc) (a i.succ)) (i : Fin (r + 1)) :
    (X.placeAt a).HasValue (X.coords i) (a i) := by
  obtain ⟨P, hP⟩ := X.exists_place (fun i => if h : i < r + 1 then a ⟨i, h⟩ else 0) fun i hi => by
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    exact ha ⟨i, hi⟩
  have h : ∃ P : Place K X.F, ∀ i, P.HasValue (X.coords i) (a i) :=
    ⟨P, fun i => by simpa only [coords, dite_eq_left i.2] using hP i i.is_le⟩
  rw [placeAt, dite_eq_left h]
  exact h.choose_spec i

omit [Fintype K] in
theorem placeAt_injOn : Set.InjOn X.placeAt {a | ∀ i : Fin r, Follows ℓ (a i.castSucc) (a i.succ)} :=
  fun _ ha _ hb h => funext fun i => (X.hasValue_placeAt ha i).unique (h ▸ X.hasValue_placeAt hb i)

theorem not_hasValue_infinity (hK : IsSquareField K ℓ) (c : K) : ¬ X.infinity.HasValue (X.coords 0) c := fun h => by
  have : 0 ≤ X.infinity.ord (X.x 0) := (X.infinity.mem_atLeast_of_nonpos le_rfl).1 h.regular
  have pos : (0 : ℤ) < ℓ ^ (r - 0) := by have := ell_pos hK; positivity
  rw [X.ord_infinity 0 r.zero_le] at this
  omega

theorem placeAt_ne_infinity (hK : IsSquareField K ℓ) (a : Point K ℓ r) : X.placeAt a ≠ X.infinity :=
  fun h => X.not_hasValue_infinity hK _ (h ▸ X.hasValue_placeAt a.2.2 0)

/-- The places of the points are rational. -/
theorem degree_placeAt (hK : IsSquareField K ℓ) (a : Point K ℓ r) : (X.placeAt a).degree = 1 := by
  let S := (paths ℓ r (a.1 0)).image X.placeAt
  have card : #S = ℓ ^ r :=
    (card_image_of_injOn (X.placeAt_injOn.mono fun _ h => (mem_filter.1 h).2.2)).trans (card_paths hK a.2.1)
  have mem : X.x 0 - algebraMap K X.F (a.1 0) ∈ riemannRoch (poles K (X.x 0) - ∑ P ∈ S, Finsupp.single P 1) := by
    refine mem_riemannRoch.2 fun P => ?_
    simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq', poles_apply]
    split_ifs with hP
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hP
      have ⟨start, follows⟩ := (mem_filter.1 hb).2
      exact Place.mem_of_le (start ▸ X.hasValue_placeAt follows 0 : Place.HasValue _ _ _) (by omega)
    · exact Submodule.sub_mem _ (P.mem_of_le_ord (by omega)) (Place.mem_of_le (P.const_mem _) (by omega))
  refine ((X.placeAt a).degree_pos.nat_succ_le.eq_of_not_lt fun lt => ?_).symm
  have many : ∑ _P ∈ S, (1 : ℤ) < ∑ P ∈ S, (P.degree : ℤ) :=
    sum_lt_sum (fun P _ => mod_cast P.degree_pos) ⟨_, mem_image_of_mem _ (by simp [paths, a.2.2]), mod_cast lt⟩
  have zero := eq_zero_of_deg_neg mem (by simpa [X.poles_first, X.degree_infinity, card] using many)
  exact X.not_hasValue_infinity hK (a.1 0) ((Place.mem_atLeast _).2 fun h => absurd zero h)

end Level

end PermutedCodes.Tower
