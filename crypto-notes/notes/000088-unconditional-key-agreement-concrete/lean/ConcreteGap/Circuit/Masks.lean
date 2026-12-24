import ConcreteGap.Circuit.Field
import ConcreteGap.Extraction.Masks

/-!
# The circuit for the masks

A bit of a mask is a polynomial of degree about `log θ` in the binary digits of the bucket's number, because squaring is
linear. So all masks follow from a few coefficients, at about `log θ` gates for each bit. The coefficients are sums of bits of
the seed, and are put together from tables of subset sums.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext
open scoped fwdDiff

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

section Degree
variable {R R' : Type} [CommRing R] [CommRing R'] {f g : ℕ → R} {j k w : ℕ}

/-- `f` is a polynomial of degree below `k` in `w` binary digits. The difference `Δ_[2 ^ l] f` is the change of `f` when the
digit `l` is set. -/
def DegreeBelow : (k w : ℕ) → (ℕ → R) → Prop
  | 0, w, f => ∀ x < 2 ^ w, f x = 0
  | k + 1, w, f => ∀ l < w, DegreeBelow k l (Δ_[2 ^ l] f)

theorem DegreeBelow.of_zero (zero : ∀ x < 2 ^ w, f x = 0) : DegreeBelow k w f := by
  induction k generalizing w f with
  | zero => exact zero
  | succ k ih =>
    refine fun l hl => ih fun x hx => ?_
    have := Nat.pow_le_pow_right two_pos hl
    rw [Nat.pow_succ] at this
    rw [fwdDiff, zero _ (by omega), zero _ (by omega), sub_self]

theorem DegreeBelow.const (c : R) : DegreeBelow (k + 1) w fun _ => c := fun _ _ => .of_zero fun _ _ => sub_self c

theorem DegreeBelow.mono {l : ℕ} (h : DegreeBelow j w f) (hj : j ≤ k) (hl : l ≤ w) : DegreeBelow k l f := by
  induction j generalizing k w l f with
  | zero => exact .of_zero fun x hx => h x (hx.trans_le (Nat.pow_le_pow_right two_pos hl))
  | succ j ih =>
    obtain _ | k := k
    · omega
    · exact fun i hi => ih (h i (by omega)) (by omega) le_rfl

theorem DegreeBelow.add (hf : DegreeBelow k w f) (hg : DegreeBelow k w g) : DegreeBelow k w fun x => f x + g x := by
  induction k generalizing w f g with
  | zero => exact fun x hx => by simp [hf x hx, hg x hx]
  | succ k ih => exact fun l hl => by convert ih (hf l hl) (hg l hl) using 2; simp only [fwdDiff]; ring

theorem DegreeBelow.map (hf : DegreeBelow k w f) {φ : R → R'} (add : ∀ x y, φ (x + y) = φ x + φ y) :
    DegreeBelow k w fun x => φ (f x) := by
  induction k generalizing w f with
  | zero => exact fun x hx => by simpa [hf x hx] using add 0 0
  | succ k ih => exact fun l hl => by convert ih (hf l hl) using 2; simp [fwdDiff, sub_eq_iff_eq_add, ← add]

/-- Degrees add up in a product. -/
theorem DegreeBelow.mul (hf : DegreeBelow j w f) (hg : DegreeBelow k w g) : DegreeBelow (j + k - 1) w fun x => f x * g x := by
  induction w using Nat.strong_induction_on generalizing j k f g with | _ w ih => ?_
  obtain _ | j := j
  · exact .of_zero fun x hx => by simp [hf x hx]
  obtain _ | k := k
  · exact .of_zero fun x hx => by simp [hg x hx]
  rw [show j + 1 + (k + 1) - 1 = j + k + 1 by omega]
  intro l hl
  convert (((ih l hl (hf l hl) (hg.mono le_rfl hl.le)).mono (k := j + k) (by omega) le_rfl).add
    ((ih l hl (hf.mono le_rfl hl.le) (hg l hl)).mono (by omega) le_rfl)).add
      ((ih l hl (hf l hl) (hg l hl)).mono (by omega) le_rfl) using 2
  simp only [fwdDiff]; ring

/-- In characteristic two squaring is additive, so a power `f ^ h` of an affine `f` has degree at most `log₂ (h + 1)`. -/
theorem DegreeBelow.pow (two : (2 : R) = 0) (linear : DegreeBelow 2 w f) {h : ℕ} (small : h + 1 < 2 ^ k) :
    DegreeBelow k w fun x => f x ^ h := by
  induction h using Nat.strong_induction_on generalizing k with | _ h ih => ?_
  obtain _ | k := k
  · omega
  have square (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by linear_combination x * y * two
  rcases Nat.eq_zero_or_pos h with rfl | pos
  · simpa only [pow_zero] using const 1
  obtain ⟨i, rfl | rfl⟩ : ∃ i, h = i * 2 ∨ h = i * 2 + 1 := ⟨h / 2, by omega⟩
  · simpa only [pow_mul] using (ih i (by omega) (k := k + 1) (by omega)).map (φ := (· ^ 2)) square
  · simpa only [pow_succ _ (i * 2), pow_mul] using
      (((ih i (by omega) (k := k) (by omega)).map (φ := (· ^ 2)) square).mul linear).mono (k := k + 1) (by omega) le_rfl

end Degree

/-- A bit of a mask has degree at most `log θ` in the digits of the bucket's number. -/
theorem degreeBelow_mask (W : Modulus) {θ k : ℕ} (small : θ < 2 ^ (k + 1)) (ℓ w i : ℕ) (π : ℕ → F2) :
    DegreeBelow (k + 1) w fun β => mask W θ ℓ π β i := by
  have linear : DegreeBelow 2 w W.ofDigits := fun l _ l' hl' x hx => by
    have step (x) (hx : x < 2 ^ l) : Δ_[2 ^ l] W.ofDigits x = W.ofBits fun i => if i = l then 1 else 0 := by
      rw [fwdDiff, add_comm]
      exact sub_eq_of_eq_add' ((congrArg W.ofBits (funext (binDigit_two_pow_add hx))).trans (W.ofBits_add _ _))
    have := Nat.pow_le_pow_right two_pos hl'
    rw [Nat.pow_succ] at this
    rw [fwdDiff, step _ (by omega), step _ (by omega), sub_self]
  refine (DegreeBelow.const _).add (.map (φ := (W.toBits · i)) ?_ fun _ _ => W.toBits_add ..)
  suffices ∀ n ≤ θ - 1, DegreeBelow (k + 1) w fun β =>
    ∑ h ∈ range n, W.ofBits (skip (ℓ + h * W.degree) π) * W.ofDigits β ^ (h + 1) from this _ le_rfl
  intro n hn
  induction n with
  | zero => exact .const _
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (by omega)).add ((linear.pow W.two_eq_zero (by omega)).map (mul_add _))

/-- A mask is linear in the seed. -/
theorem mask_eq_sum (W : Modulus) {θ ℓ n i : ℕ} (hn : ℓ + (θ - 1) * W.degree ≤ n) (hi : i < ℓ) (π : ℕ → F2) (β : ℕ) :
    ∑ k ∈ range n, π k * mask W θ ℓ (Pi.single k 1) β i = mask W θ ℓ π β i := by
  let φ : (ℕ → F2) →+ F2 := .mk' (mask W θ ℓ · β i) fun _ _ => mask_add ..
  refine .trans (sum_congr rfl fun k _ => ?_) ((map_sum φ (fun k => Pi.single k (π k)) (range n)).symm.trans
    (mask_congr (fun k hk => by simp [Finset.sum_apply, Pi.single_apply, hk.trans_le hn]) β hi))
  rcases F2.eq_zero_or_one (π k) with h | h <;> rw [h]
  exacts [by simp, one_mul _]

/-- The number of sets of at most `k` among `w` digits, in a form that the kernel evaluates quickly. -/
def monomials (w k : ℕ) : ℕ := ∑ i ∈ range (k + 1), w.descFactorial i / i.factorial

theorem monomials_succ (w k : ℕ) : monomials w (k + 1) = 1 + ∑ l ∈ range w, monomials l k := by
  simp only [monomials, ← Nat.choose_eq_descFactorial_div_factorial]
  induction w with
  | zero => simp [sum_range_succ' _ (k + 1)]
  | succ w ih =>
    rw [sum_range_succ _ w, ← add_assoc, ← ih, sum_range_succ' _ (k + 1), sum_range_succ' _ (k + 1)]
    simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]; ring

/-- All values of a combination of known polynomials `g i` of degree `k`, with the coefficients `π i`. These are given in `n`
groups of fourteen, by all their subset sums. -/
theorem Vec.combination (k : ℕ) {n w B : α → ℕ} {π : α → ℕ → F2} {g : α → ℕ → ℕ → F2}
    (sums : Mat e Γ free n (fun _ => 2 ^ 14) fun a c x => ∑ l ∈ range 14, π a (c * 14 + l) * binDigit x l)
    (low : ∀ a, Γ.live a → 2 ^ w a ≤ B a ∧ ∀ i < n a * 14, DegreeBelow (k + 1) (w a) (g a i)) (hn : PTime e n) (hw : PTime e w)
    (hB : PTime e B) {table : α → ℕ → ℕ → F2} (htable : PTime (counted (counted e)) fun p => table p.1.1 p.1.2 p.2)
    (known : ∀ a, Γ.live a → ∀ i < n a * 14, ∀ x < 2 ^ w a, table a i x = g a i x) :
    Vec e Γ (fun a => n a * monomials (w a) k + k * 2 ^ w a) (fun a => 2 ^ w a)
      fun a x => ∑ i ∈ range (n a * 14), π a i * g a i x := by
  induction k using Nat.strong_induction_on generalizing α ι with | _ k ih => ?_
  have hindex : PTime (counted e) fun p => num fun l : Fin 14 => table p.1 (p.2 * 14 + l) 0 :=
    PTime.finiteCases (I := Fin 14 → F2) (δ := fun _ _ => ℕ) (f := fun _ x => num x) (by ptime) fun _ => .const _
  have start : Bit e Γ n fun a => ∑ i ∈ range (n a * 14), π a i * g a i 0 :=
    .as (Bit.sum n (sums.get (fun p => (p.2, num fun l : Fin 14 => table p.1 (p.2 * 14 + l) 0))
      (fun _ live => ⟨live.2, num_lt _⟩) (PTime.var.pair hindex))) fun a live _ _ => by
        rw [sum_range_mul]
        exact sum_congr rfl fun c hc => sum_congr rfl fun l hl => congrArg _
          ((congrFun (bin_num fun l : Fin 14 => table a (c * 14 + l) 0) ⟨l, mem_range.1 hl⟩).trans
            (known a live _ (mul_add_lt (mem_range.1 hc) (mem_range.1 hl)) 0 (Nat.two_pow_pos _)))
  obtain _ | k := k
  · refine Makes.reindex start (fun _ _ => ()) (.const _) (by simp [monomials]) fun a live x hx =>
      ⟨trivial, sum_congr rfl fun i hi => congrArg _ ?_⟩
    have constant := (low a live).2 i (mem_range.1 hi)
    generalize w a = m at constant hx
    induction m generalizing x with
    | zero => rw [Nat.lt_one_iff.1 hx]
    | succ m ih =>
      rcases lt_or_ge x (2 ^ m) with h | h
      · exact ih x (constant.mono le_rfl m.le_succ) h
      · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h
        exact (ih y (constant.mono le_rfl m.le_succ) (by omega)).trans
          (sub_eq_zero.1 (constant m m.lt_succ_self y (by omega))).symm
  have hstep : PTime (counted e) fun p => min (2 ^ p.2) (B p.1) := (PTime.const 2).min_pow .var hB.weaken
  have room (p) (live : (Γ.loop w).live p) : 2 ^ p.2 * 2 ≤ 2 ^ w p.1 ∧ 2 ^ w p.1 ≤ B p.1 :=
    ⟨Nat.pow_le_pow_right two_pos live.2, (low _ live.1).1⟩
  refine .mono (Vec.byDifferences w B _ start (ih k k.lt_succ_self (e := counted e) (Γ := Γ.loop w) (π := fun p => π p.1)
    (g := fun p i => Δ_[2 ^ p.2] (g p.1 i)) (table := fun p i x => table p.1 i (x + min (2 ^ p.2) (B p.1)) - table p.1 i x)
    sums.within (fun p live => ⟨by have := room p live; omega, fun i hi => (low _ live.1).2 i hi _ live.2⟩)
    hn.weaken .var hB.weaken (by ptime) fun p live i hi x hx => ?_) fun a live => ⟨(low a live).1, rfl, fun l _ x _ => ?_⟩)
      fun a _ => ?_
  · have := room p live
    rw [min_eq_left (by omega), known _ live.1 i hi _ (by omega), known _ live.1 i hi _ (by omega), fwdDiff]
  · simp [fwdDiff, mul_sub, add_comm x]
  · have := Nat.mul_le_mul_left k (Nat.geomSum_lt (s := range (w a)) le_rfl fun _ => mem_range.1).le
    simp only [monomials_succ, sum_add_distrib, ← mul_sum]
    linarith

/-- The gates for `N` masks of `ℓ` bits. Pairwise independent masks are computed one by one. -/
def maskCost (W : Modulus) (θ ℓ N : ℕ) : ℕ :=
  if θ = 2 then N * (mulCost W + ℓ) else
    let groups := (ℓ + (θ - 1) * W.degree) / 14 + 1
    groups * 2 ^ 14 + ℓ * (groups * monomials (N.log2 + 1) θ.log2 + θ.log2 * 2 ^ (N.log2 + 1))

/-- Pairwise independent masks cost one product each. -/
theorem Mat.pairwiseMasks {W : α → Modulus} {ℓ N : α → ℕ} {π : α → ℕ → F2} (printed : PrintedModulus e W)
    (seed : Vec e Γ free (fun a => ℓ a + (2 - 1) * (W a).degree) π) (hℓ : PTime e ℓ) (hN : PTime e N) :
    Mat e Γ (fun a => maskCost (W a) 2 (ℓ a) (N a)) N ℓ fun a => mask (W a) 2 (ℓ a) (π a) := by
  have hdegree := printed.degree
  refine .as (Mat.of N ℓ (let_bits product := Element.mul printed.weaken (Element.ofBits (seed.slice _ fun p i => ℓ p.1 + i))
    (y := fun p => (W p.1).ofDigits p.2)
    (Element.ofBits (.as (Vec.of (fun p => (W p.1).degree) (Bit.const fun p => if p.1.2.testBit p.2 then 1 else 0))));
      Vec.of (fun p => ℓ p.1) (Bit.add (seed.get fun p => p.2)
        (Bit.ite (fun p => p.2 < (W p.1.1).degree) (product.get fun p => p.2) Bit.zero))))
    (fun a _ k _ => congrArg (_ + ·) ?_) (by simp [maskCost])
  rw [ite_eq_left_iff.2 fun h => (Modulus.toBits_of_le _ _ (not_lt.1 h)).symm]
  simp; rfl

theorem two_pow_log2_succ_le (N : ℕ) : 2 ^ (N.log2 + 1) ≤ 2 * N + 2 := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  · have := Nat.log2_self_le h; omega

/-- **All masks of a stage**, in a fixed field. -/
theorem Mat.masks {W : Modulus} {θ ℓ : ℕ} {N : α → ℕ} {π : α → ℕ → F2} (many : θ ≠ 2)
    (seed : Vec e Γ free (fun _ => ℓ + (θ - 1) * W.degree) π) (few : ∀ a, N a ≤ 2 ^ W.degree) (hN : PTime e N) :
    Mat e Γ (fun a => maskCost W θ ℓ (N a)) N (fun _ => ℓ) fun a => mask W θ ℓ (π a) := by
  simp only [maskCost, ite_eq_right many]
  generalize length : ℓ + (θ - 1) * W.degree = n at seed
  let π' (a i) := if i < n then π a i else 0
  have size (a) := two_pow_log2_succ_le (N a)
  -- Only finitely many coefficients occur, so the printer can carry a table of them.
  let table : List (List (List F2)) := (List.range ℓ).map fun i => (List.range ((n / 14 + 1) * 14)).map fun k =>
    (List.range (2 * 2 ^ W.degree + 2)).map fun β => mask W θ ℓ (Pi.single k 1) β i
  refine .as (let_bits sums := Mat.of (fun _ => n / 14 + 1) (fun _ => 2 ^ 14) (Vec.affine (fun _ => 14) (fun _ => 2 ^ 14)
      (fun p x => ∑ l ∈ range 14, π' p.1 (p.2 * 14 + l) * binDigit x l) Bit.zero
      (Bit.ite (fun p => p.1.2 * 14 + p.2 < n) (seed.get fun p => p.1.2 * 14 + p.2) Bit.zero)
      fun p _ => ⟨le_rfl, by simp [binDigit], fun l hl x hx => by
        simp only [binDigit_two_pow_add hx, mul_add, sum_add_distrib]; simp [hl]; rfl⟩);
    Makes.reindex (t := fun a => ℓ * ((n / 14 + 1) * monomials ((N a).log2 + 1) θ.log2 + θ.log2 * 2 ^ ((N a).log2 + 1)))
      (D' := fun a (k : ℕ × ℕ) => k.1 < N a ∧ k.2 < ℓ) (z := fun a k => mask W θ ℓ (π a) k.1 k.2)
      (Makes.each (fun _ => ℓ) (Vec.combination θ.log2 (w := fun p => (N p.1).log2 + 1) (B := fun p => 2 * N p.1 + 2)
        (π := fun p => π' p.1) (g := fun p k β => mask W θ ℓ (Pi.single k 1) β p.2)
        (table := fun p k β => ((table.getD p.2 []).getD k []).getD β 0) sums.within
        (fun p _ => ⟨size p.1, fun k _ => degreeBelow_mask W Nat.lt_log2_self _ _ _ _⟩) (.const _) (by ptime) (by ptime)
        (by clear_value table; ptime) fun p live k hk β hβ => by
          have : β < 2 * 2 ^ W.degree + 2 := by have := size p.1; have := few p.1; omega
          simp [table, show p.2 < ℓ from live.2, hk, this]) (.const _))
      (fun _ k => (k.2, k.1)) (by ptime) (by count) fun a _ k hk => ⟨⟨hk.2, hk.1.trans Nat.lt_log2_self⟩,
        (mask_eq_sum W (by omega) hk.2 _ _).trans (mask_congr (fun i hi => ite_eq_left (length ▸ hi)) _ hk.2)⟩)

end ConcreteGap.Circuit
