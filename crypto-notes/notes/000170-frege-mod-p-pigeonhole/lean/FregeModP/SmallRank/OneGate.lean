import FregeModP.SmallRank.Ranks
/-!
# Approximating one gate (Section 7.1)

Razborov and Smolensky replace "no input is true" by "`t` random linear forms in the inputs all vanish". The only
possible mistake is to miss a true input. Varying the `t` coefficients of that input gives p^t disjoint errors, so by
Lemma 7.3 the average error has a p^-t share of the dimension.
-/
noncomputable section
namespace FregeModP
open Finset Submodule Classical
variable {p j t Δ : ℕ} {Ω : Type} (E : Equations p Ω)

/-- A Boolean function, with its values read in F_p. -/
def bit (p : ℕ) (g : Ω → Bool) : Ω → ZMod p := indicator p (g · = true)

@[simp] theorem bit_apply (g : Ω → Bool) (ω : Ω) : bit p g ω = if g ω then 1 else 0 := indicator_apply ..

theorem bit_not (g : Ω → Bool) : bit p (fun ω => !g ω) = 1 - bit p g := funext fun ω => by cases h : g ω <;> simp [h]

/-- The space ∑ B_Δ g, where `g` runs over `G`. -/
def Equations.multiples (Δ : ℕ) (G : Set (Ω → ZMod p)) : Submodule (ZMod p) (Ω → ZMod p) := E.B Δ * span (ZMod p) G

theorem Equations.mem_multiples {G : Set (Ω → ZMod p)} {h g : Ω → ZMod p} (hh : h ∈ E.B Δ) (hg : g ∈ G) :
    h * g ∈ E.multiples Δ G :=
  Submodule.mul_mem_mul hh (subset_span hg)

/-- To multiply a combination by `f` it is enough to multiply its terms. -/
theorem Equations.mul_multiples {G : Set (Ω → ZMod p)} {M : Submodule (ZMod p) (Ω → ZMod p)} {f x : Ω → ZMod p}
    (hx : x ∈ E.multiples Δ G) (terms : ∀ h ∈ E.B Δ, ∀ g ∈ G, f * (h * g) ∈ M) : f * x ∈ M := by
  rw [multiples, ← span_eq (E.B Δ), span_mul_span] at hx
  refine (span_le (p := M.comap (LinearMap.mulLeft (ZMod p) f))).2 ?_ hx
  rintro _ ⟨h, hh, g, hg, rfl⟩
  exact terms h hh g hg

/-- The linear form L_i in the inputs `Γ`, with the coefficients `r`. -/
def linearForm (Γ : Finset (Ω → Bool)) (r : (Ω → Bool) → Fin t → ZMod p) (i : Fin t) : Ω → ZMod p :=
  ∑ g ∈ Γ, r g i • bit p g

/-- The function Z says that all `t` linear forms vanish. -/
def formsVanish (Γ : Finset (Ω → Bool)) (r : (Ω → Bool) → Fin t → ZMod p) : Ω → Bool :=
  fun ω => decide (∀ i, linearForm Γ r i ω = 0)

variable {Γ : Finset (Ω → Bool)} (r : (Ω → Bool) → Fin t → ZMod p)

/-- Where the input `g` is true, at most one change `y` of its coefficients makes all the forms vanish. -/
theorem formsVanish_unique [Fintype Ω] {g : Ω → Bool} (hg : g ∈ Γ) {ω : Ω} (true_input : g ω = true)
    {y : Fin t → ZMod p} (vanish : formsVanish Γ (Pi.single g y + r) ω = true) : y = fun i => -linearForm Γ r i ω := by
  funext i
  have := of_decide_eq_true vanish i
  simp only [linearForm, Pi.add_apply, add_smul, sum_add_distrib] at this
  rw [sum_eq_single_of_mem g hg fun g' _ ne => by simp [ne]] at this
  exact eq_neg_of_add_eq_zero_left (by simpa [linearForm, true_input] using this)

/-- Linearity of expectation. If each cost is small on average along some shifts, then at some point their sum is
small. -/
theorem exists_small_sum {R Y α : Type} [AddCommGroup R] [Fintype R] [Fintype Y] (s : Finset α) (cost : α → R → ℕ)
    (shift : α → Y → R) {N : ℕ} (small : ∀ a ∈ s, ∀ r, ∑ y, cost a (shift a y + r) ≤ N) :
    ∃ r, Fintype.card Y * ∑ a ∈ s, cost a r ≤ #s * N := by
  have total : ∑ r, Fintype.card Y * ∑ a ∈ s, cost a r ≤ ∑ _r : R, #s * N := calc
    _ = ∑ a ∈ s, ∑ _y : Y, ∑ r, cost a r := by simp [mul_sum, sum_comm (s := s)]
    _ = ∑ a ∈ s, ∑ r, ∑ y, cost a (shift a y + r) := sum_congr rfl fun a _ => by
      rw [sum_comm (γ := R)]
      exact sum_congr rfl fun y _ => (Equiv.sum_comp (Equiv.addLeft (shift a y)) (cost a)).symm
    _ ≤ ∑ _a ∈ s, ∑ _r : R, N := sum_le_sum fun a ha => sum_le_sum fun r _ => small a ha r
    _ = _ := by simp [mul_left_comm]
  obtain ⟨r, -, hr⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨r, hr⟩

variable [E.Filtered] (degree : ∀ g ∈ Γ, bit p g ∈ E.B j)
include degree

theorem linearForm_mem (i : Fin t) : linearForm Γ r i ∈ E.B j := sum_mem fun g hg => smul_mem _ _ (degree g hg)

variable [Fact p.Prime]

omit degree in
theorem bit_formsVanish : bit p (formsVanish Γ r) = ∏ i, (1 - linearForm Γ r i ^ (p - 1)) := by
  simp only [← indicator_vanishes, prod_indicator]
  exact indicator_congr (by simp [formsVanish])

theorem formsVanish_mem : bit p (formsVanish Γ r) ∈ E.B ((p - 1) * t * j) := by
  rw [bit_formsVanish]
  refine E.mono_B (E.prod_mem fun i _ => E.one_sub_mem (E.pow_mem (linearForm_mem E r degree i) _)) (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin]
  ring

/-- Expanding the product shows that 1 - Z is a combination of the inputs. -/
theorem one_sub_formsVanish (hΔ : (p - 1) * t * j ≤ Δ) : 1 - bit p (formsVanish Γ r) ∈ E.multiples Δ (bit p '' Γ) := by
  obtain ⟨e, he⟩ : ∃ e, p - 1 = e + 1 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  rw [bit_formsVanish, he]
  have form := linearForm_mem E r degree
  induction (univ : Finset (Fin t)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have few : #s + 1 ≤ t := by simpa [hi] using card_le_univ (insert i s)
    have cofactor : (∏ i ∈ s, (1 - linearForm Γ r i ^ (e + 1))) * linearForm Γ r i ^ e ∈ E.B Δ :=
      E.mul_mem (E.prod_mem fun i _ => E.one_sub_mem (E.pow_mem (form i) _)) (E.pow_mem (form i) e) <| by
        have := Nat.mul_le_mul_right ((e + 1) * j) few
        rw [he] at hΔ
        linarith [j.zero_le]
    have term (h) (hh : h ∈ E.B Δ) : h * linearForm Γ r i ∈ E.multiples Δ (bit p '' Γ) := by
      simp only [linearForm, mul_sum, mul_smul_comm]
      exact sum_mem fun g hg => smul_mem _ _ (E.mem_multiples hh ⟨g, hg, rfl⟩)
    rw [prod_insert hi]
    exact mem_of_eq (add_mem ih (term _ cofactor)) (by ring)

/-- **Lemma 7.4.** The negation of a disjunction has an approximation `Z` of low degree, whose error functions g Z
have on average a p^-t share of the dimension. -/
theorem one_gate [Fintype Ω] (k : ℕ) (hj : j ≤ Δ) (hΔ : (p - 1) * t * j ≤ Δ) :
    ∃ Z : Ω → Bool, bit p Z ∈ E.B ((p - 1) * t * j) ∧ 1 - bit p Z ∈ E.multiples Δ (bit p '' Γ) ∧
      p ^ t * ∑ g ∈ Γ, E.mulRank (bit p g * bit p Z) k (k + 4 * Δ) ≤ #Γ * E.dim (k + 2 * Δ) := by
  have average (g) (hg : g ∈ Γ) (r : (Ω → Bool) → Fin t → ZMod p) :
      ∑ y, E.mulRank (bit p g * bit p (formsVanish Γ (Pi.single g y + r))) k (k + 4 * Δ) ≤ E.dim (k + 2 * Δ) := by
    have := E.disjoint_events (j := 2 * Δ) (fun y ω => g ω = true ∧ formsVanish Γ (Pi.single g y + r) ω = true)
      (fun y => mem_of_eq (E.mul_mem (degree g hg) (formsVanish_mem E (Pi.single g y + r) degree) (by omega))
        (indicator_and _ _))
      (fun y y' ω h h' => (formsVanish_unique r hg h.1 h.2).trans (formsVanish_unique r hg h'.1 h'.2).symm) k
    simpa only [indicator_and, bit, show 2 * (2 * Δ) = 4 * Δ by ring] using this
  obtain ⟨r, small⟩ := exists_small_sum Γ
    (fun g (r : (Ω → Bool) → Fin t → ZMod p) => E.mulRank (bit p g * bit p (formsVanish Γ r)) k (k + 4 * Δ))
    (fun g y => Pi.single g y) average
  exact ⟨formsVanish Γ r, formsVanish_mem E r degree, one_sub_formsVanish E r degree hΔ, by simpa using small⟩

omit degree in
/-- Lemma 7.4 for the gates of all layers up to `d` at once. Each set of inputs is approximated in the lowest layer
that its degree allows. -/
theorem all_gates [Fintype Ω] {c d : ℕ} (k : ℕ) (ht : 1 ≤ t) :
    let τ := (p - 1) * t
    let Δ := c * τ ^ (d + 1)
    ∃ Z : Finset (Ω → Bool) → Ω → Bool, ∀ i ≤ d, ∀ Γ, (∀ g ∈ Γ, bit p g ∈ E.B (c * τ ^ i)) →
      bit p (Z Γ) ∈ E.B (c * τ ^ (i + 1)) ∧ 1 - bit p (Z Γ) ∈ E.multiples Δ (bit p '' Γ) ∧
      p ^ t * ∑ g ∈ Γ, E.mulRank (bit p g * bit p (Z Γ)) k (k + 4 * Δ) ≤ #Γ * E.dim (k + 2 * Δ) := by
  intro τ Δ
  have grows {i i'} (h : i ≤ i') : c * τ ^ i ≤ c * τ ^ i' := Nat.mul_le_mul_left c <|
    Nat.pow_le_pow_right (Nat.mul_pos (by have := (Fact.out : p.Prime).two_le; omega) ht) h
  have next (i) : (p - 1) * t * (c * τ ^ i) = c * τ ^ (i + 1) := by ring
  choose! Z hZ using fun i (hi : i ≤ d) (Γ : Finset (Ω → Bool)) (degree : ∀ g ∈ Γ, bit p g ∈ E.B (c * τ ^ i)) =>
    one_gate (t := t) (Δ := Δ) E degree k (grows (by omega)) ((next i).trans_le (grows (by omega)))
  let layers (Γ : Finset (Ω → Bool)) := {i | ∀ g ∈ Γ, bit p g ∈ E.B (c * τ ^ i)}
  refine ⟨fun Γ => Z (sInf (layers Γ)) Γ, fun i hi Γ degree => ?_⟩
  have lowest : sInf (layers Γ) ≤ i := Nat.sInf_le degree
  exact (hZ _ (lowest.trans hi) Γ (Nat.sInf_mem (s := layers Γ) ⟨i, degree⟩)).imp_left
    fun h => E.mono_B h ((next _).trans_le (grows (by omega)))

end FregeModP
