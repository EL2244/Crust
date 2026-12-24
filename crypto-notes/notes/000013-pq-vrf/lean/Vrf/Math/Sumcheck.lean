import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
/-! # Multilinear extensions and sumcheck rounds

The variables are any finite type `ι` (such as `Fin m`), taken in any order. A summand is a function `F` on points that has
degree at most `d` in each variable (`DegEach`). `part a S F x` sums it over the bits of the variables in `S`, with weights
`a`: `eqW r` for the eq-weighted sumcheck and `oneW` for the plain one. The other variables are read from `x`. -/
noncomputable section
namespace Vrf.Math.Sumcheck
open Function Polynomial Finset

section Ring
variable {K ι : Type} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- A bit in the ring. -/
def bit (b : Bool) : K := if b then 1 else 0
/-- A vertex of the cube as a point. -/
def vertex (i : ι → Bool) : ι → K := fun k => bit (i k)
/-- The factor of eq for one variable. -/
def eq1 (r : K) (b : Bool) : K := if b then r else 1 - r
/-- The interpolation weight eq(r, i). -/
def eqw (r : ι → K) (i : ι → Bool) : K := ∏ k, eq1 (r k) (i k)
/-- The multilinear extension of the table `f` at `r`. -/
def mle (f : (ι → Bool) → K) (r : ι → K) : K := ∑ i, eqw r i * f i
/-- Weights of the eq-weighted and of the plain sumcheck. -/
def eqW (r : ι → K) : ι → Bool → K := fun k => eq1 (r k)
def oneW : ι → Bool → K := fun _ _ => 1
/-- The point with the bits of `i` on `S` and the coordinates of `x` elsewhere. -/
def mix (S : Finset ι) (x : ι → K) (i : ι → Bool) : ι → K := fun k => if k ∈ S then bit (i k) else x k
/-- The weighted sum of `F` over the bits of the variables in `S`. Only the `i` that vanish outside `S` count. -/
def part (a : ι → Bool → K) (S : Finset ι) (F : (ι → K) → K) (x : ι → K) : K :=
  ∑ i : ι → Bool, (∏ k, if k ∈ S then a k (i k) else 1 - bit (i k)) * F (mix S x i)
/-- The true polynomial of the round for variable `j`, with the variables `S` still to come. -/
def round (a : ι → Bool → K) (S : Finset ι) (F : (ι → K) → K) (x : ι → K) (j : ι) : K → K :=
  fun T => part a S F (update x j T)
/-- The variables from the `j`-th on. -/
def later (m j : ℕ) : Finset (Fin m) := univ.filter fun k => j ≤ k.val

/-- `g` is a polynomial function of degree at most `d`. -/
def IsPoly (d : ℕ) (g : K → K) : Prop := ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, g t = p.eval t
/-- `F` has degree at most `d` in each variable. -/
def DegEach (d : ℕ) (F : (ι → K) → K) : Prop := ∀ x j, IsPoly d fun t => F (update x j t)
open Classical in
/-- A polynomial for `g`, whose coefficients the honest prover sends. It is unique if `d < |K|` (`poly_unique`). -/
def poly (d : ℕ) (g : K → K) : K[X] := if h : IsPoly d g then h.choose else 0
/-- `P` holds for all but at most `d` values. -/
def AllBut {α : Type} (d : ℕ) (P : α → Prop) : Prop := ∃ s : Finset α, s.card ≤ d ∧ ∀ t ∉ s, P t
/-- `F` with the variables in `S` fixed as in `x` is not the zero function. -/
def Alive (S : Finset ι) (F : (ι → K) → K) (x : ι → K) : Prop := ∃ y, (∀ k ∈ S, y k = x k) ∧ F y ≠ 0

/-- The verifier's new claim in an eq-weighted round of degree 2 and characteristic 2: `c₀ = c + r (c₁ + c₂)`. The claim and
the messages may lie in any algebra, such as polynomials in hidden values. -/
def eqStep {A : Type} [CommRing A] [Algebra K A] (r : K) (c c₁ c₂ : A) (t : K) : A :=
  (c + r • (c₁ + c₂)) + t • (c₁ + t • c₂)
/-- The same in a plain round: `c₁ = p + c₂`. -/
def plainStep {A : Type} [CommRing A] [Algebra K A] (p c₀ c₂ : A) (t : K) : A := c₀ + t • ((p + c₂) + t • c₂)
/-- At any degree and characteristic: the prover sends `c₁ … c_d`, and `c₀ = c - r Σ cₖ`. -/
def eqStepD {d : ℕ} (r c : K) (m : Fin d → K) (t : K) : K := (c - r * ∑ k, m k) + ∑ k, m k * t ^ (k.val + 1)
/-- The prover sends `c₀` and `c₂ … c_(d+1)`, and `c₁ = p - 2 c₀ - Σ cₖ`. -/
def plainStepD {d : ℕ} (p c₀ : K) (m : Fin d → K) (t : K) : K :=
  c₀ + (p - 2 * c₀ - ∑ k, m k) * t + ∑ k, m k * t ^ (k.val + 2)

@[simp] theorem bit_true : (bit true : K) = 1 := rfl
@[simp] theorem bit_false : (bit false : K) = 0 := rfl
@[simp] theorem eq1_true (r : K) : eq1 r true = r := rfl
@[simp] theorem eq1_false (r : K) : eq1 r false = 1 - r := rfl

/-! ## All but a few values -/
theorem AllBut.mono {α : Type} {d e : ℕ} {P Q : α → Prop} (h : AllBut d P) (hd : d ≤ e) (hp : ∀ t, P t → Q t) :
    AllBut e Q := let ⟨s, c, p⟩ := h; ⟨s, c.trans hd, fun t ht => hp t (p t ht)⟩
theorem AllBut.of_all {α : Type} {d : ℕ} {P : α → Prop} (h : ∀ t, P t) : AllBut d P := ⟨∅, by simp, fun t _ => h t⟩
theorem AllBut.and {α : Type} {d e : ℕ} {P Q : α → Prop} (h : AllBut d P) (g : AllBut e Q) :
    AllBut (d + e) fun t => P t ∧ Q t := by
  classical
  obtain ⟨s, c, p⟩ := h; obtain ⟨u, c', q⟩ := g
  exact ⟨s ∪ u, (card_union_le _ _).trans (Nat.add_le_add c c'), fun t ht =>
    ⟨p t fun h => ht (mem_union_left _ h), q t fun h => ht (mem_union_right _ h)⟩⟩
open Classical in
theorem AllBut.card_le {α : Type} [Fintype α] {d : ℕ} {P : α → Prop} (h : AllBut d P) :
    (univ.filter fun t => ¬ P t).card ≤ d := by
  obtain ⟨s, c, p⟩ := h
  exact (card_le_card fun t ht => by by_contra n; exact (mem_filter.1 ht).2 (p t n)).trans c

/-! ## Degrees -/
theorem IsPoly.mono {d e : ℕ} {g : K → K} (h : IsPoly d g) (hd : d ≤ e) : IsPoly e g :=
  let ⟨p, c, v⟩ := h; ⟨p, c.trans hd, v⟩
theorem IsPoly.const (d : ℕ) (c : K) : IsPoly d fun _ => c := ⟨C c, by simp, by simp⟩
theorem IsPoly.id : IsPoly 1 fun t : K => t := ⟨X, natDegree_X_le, by simp⟩
theorem IsPoly.add {d : ℕ} {g h : K → K} (a : IsPoly d g) (b : IsPoly d h) : IsPoly d fun t => g t + h t := by
  obtain ⟨p, c, v⟩ := a; obtain ⟨q, c', v'⟩ := b
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le c c'), fun t => by simp [v, v']⟩
theorem IsPoly.sub {d : ℕ} {g h : K → K} (a : IsPoly d g) (b : IsPoly d h) : IsPoly d fun t => g t - h t := by
  obtain ⟨p, c, v⟩ := a; obtain ⟨q, c', v'⟩ := b
  exact ⟨p - q, (natDegree_sub_le _ _).trans (max_le c c'), fun t => by simp [v, v']⟩
theorem IsPoly.mul {d e : ℕ} {g h : K → K} (a : IsPoly d g) (b : IsPoly e h) : IsPoly (d + e) fun t => g t * h t := by
  obtain ⟨p, c, v⟩ := a; obtain ⟨q, c', v'⟩ := b
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add c c'), fun t => by simp [v, v']⟩
theorem IsPoly.smul {d : ℕ} {g : K → K} (c : K) (a : IsPoly d g) : IsPoly d fun t => c * g t := by
  simpa using (IsPoly.const 0 c).mul a
theorem IsPoly.pow (n : ℕ) : IsPoly n fun t : K => t ^ n := ⟨X ^ n, natDegree_X_pow_le n, by simp⟩
theorem IsPoly.sum {β : Type} {d : ℕ} (s : Finset β) {g : β → K → K} (h : ∀ b ∈ s, IsPoly d (g b)) :
    IsPoly d fun t => ∑ b ∈ s, g b t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPoly.const d (0 : K)
  | insert b s hb ih =>
    simp only [sum_insert hb]
    exact (h b (mem_insert_self _ _)).add (ih fun c hc => h c (mem_insert_of_mem hc))
theorem poly_deg (d : ℕ) (g : K → K) : (poly d g).natDegree ≤ d := by
  unfold poly; split_ifs with h
  exacts [h.choose_spec.1, by simp]
theorem IsPoly.eval {d : ℕ} {g : K → K} (h : IsPoly d g) (t : K) : g t = (poly d g).eval t := by
  unfold poly; rw [dif_pos h]; exact h.choose_spec.2 t
theorem IsPoly.eval_sum {d : ℕ} {g : K → K} (h : IsPoly d g) (t : K) :
    g t = ∑ k ∈ range (d + 1), (poly d g).coeff k * t ^ k := by
  rw [h.eval, eval_eq_sum_range' (Nat.lt_succ_of_le (poly_deg d g))]
theorem IsPoly.eval_two {g : K → K} (h : IsPoly 2 g) (t : K) :
    g t = (poly 2 g).coeff 0 + t * ((poly 2 g).coeff 1 + t * (poly 2 g).coeff 2) := by
  rw [h.eval_sum]; simp [sum_range_succ]; ring
theorem IsPoly.eval_one {g : K → K} (h : IsPoly 1 g) (t : K) : g t = (1 - t) * g 0 + t * g 1 := by
  rw [h.eval_sum t, h.eval_sum 0, h.eval_sum 1]; simp [sum_range_succ]; ring

omit [Fintype ι] in
theorem DegEach.mono {d e : ℕ} {F : (ι → K) → K} (h : DegEach d F) (hd : d ≤ e) : DegEach e F :=
  fun x j => (h x j).mono hd
omit [Fintype ι] in
theorem DegEach.const (d : ℕ) (c : K) : DegEach d fun _ : ι → K => c := fun _ _ => IsPoly.const d c
omit [Fintype ι] in
theorem DegEach.add {d : ℕ} {F G : (ι → K) → K} (a : DegEach d F) (b : DegEach d G) : DegEach d fun x => F x + G x :=
  fun x j => (a x j).add (b x j)
omit [Fintype ι] in
theorem DegEach.mul {d e : ℕ} {F G : (ι → K) → K} (a : DegEach d F) (b : DegEach e G) :
    DegEach (d + e) fun x => F x * G x := fun x j => (a x j).mul (b x j)
omit [Fintype ι] in
theorem DegEach.smul {d : ℕ} {F : (ι → K) → K} (c : K) (a : DegEach d F) : DegEach d fun x => c * F x :=
  fun x j => (a x j).smul c
omit [Fintype ι] in
theorem DegEach.sum {β : Type} {d : ℕ} (s : Finset β) {F : β → (ι → K) → K} (h : ∀ b ∈ s, DegEach d (F b)) :
    DegEach d fun x => ∑ b ∈ s, F b x := fun x j => IsPoly.sum s fun b hb => h b hb x j
theorem eqw_update (x : ι → K) (j : ι) (t : K) (i : ι → Bool) :
    eqw (update x j t) i = eq1 t (i j) * ∏ k ∈ univ.erase j, eq1 (x k) (i k) := by
  rw [eqw, ← mul_prod_erase _ _ (mem_univ j), update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
theorem degEach_eqw (i : ι → Bool) : DegEach 1 fun x : ι → K => eqw x i := fun x j => by
  simp only [eqw_update]
  have : IsPoly 1 fun t : K => eq1 t (i j) := by
    cases i j
    · exact (IsPoly.const 1 1).sub IsPoly.id
    · exact IsPoly.id
  exact this.mul (IsPoly.const 0 _)
/-- An extension has degree at most 1 in each variable. -/
theorem degEach_mle (f : (ι → Bool) → K) : DegEach 1 (mle f) :=
  DegEach.sum univ fun i _ => (degEach_eqw i).mul (DegEach.const 0 (f i))

/-! ## Extensions -/
omit [DecidableEq ι] in
theorem eqw_vertex [DecidableEq (ι → Bool)] (i j : ι → Bool) : eqw (vertex i : ι → K) j = if i = j then 1 else 0 := by
  unfold eqw vertex
  split_ifs with h
  · subst h; exact prod_eq_one fun k _ => by cases i k <;> simp
  · obtain ⟨k, hk⟩ := ne_iff.1 h
    exact prod_eq_zero (mem_univ k) (by revert hk; cases i k <;> cases j k <;> simp)
/-- The extension agrees with the table on the cube. -/
theorem mle_vertex (f : (ι → Bool) → K) (i : ι → Bool) : mle f (vertex i) = f i := by simp [mle, eqw_vertex]
theorem sum_eqw (r : ι → K) : ∑ i, eqw r i = 1 := by
  unfold eqw
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp
theorem mle_const (c : K) (r : ι → K) : mle (fun _ => c) r = c := by rw [mle, ← sum_mul, sum_eqw, one_mul]
theorem mle_add (f g : (ι → Bool) → K) (r : ι → K) : mle (fun i => f i + g i) r = mle f r + mle g r := by
  simp [mle, mul_add, sum_add_distrib]
theorem mle_mul (c : K) (f : (ι → Bool) → K) (r : ι → K) : mle (fun i => c * f i) r = c * mle f r := by
  simp [mle, mul_sum, mul_left_comm]
theorem mle_sum {β : Type} (s : Finset β) (f : β → (ι → Bool) → K) (r : ι → K) :
    mle (fun i => ∑ b ∈ s, f b i) r = ∑ b ∈ s, mle (f b) r := by
  simp only [mle, mul_sum]; exact sum_comm

/-! ## Partial sums -/
theorem sum_split (j : ι) (g : (ι → Bool) → K) :
    ∑ i, g i = ∑ i : ι → Bool, (1 - bit (i j)) * (g (update i j false) + g (update i j true)) := by
  have e : ∑ i : ι → Bool, bit (i j) * g i = ∑ i : ι → Bool, (1 - bit (i j)) * g (update i j true) := by
    refine Fintype.sum_bijective (fun i => update i j (!i j)) (Involutive.bijective fun i => by simp) _ _ fun i => ?_
    cases h : i j
    · simp
    · have : update i j true = i := by rw [← h, update_eq_self]
      simp [this]
  have e' : ∀ i : ι → Bool, (1 - bit (i j)) * g (update i j false) = (1 - bit (i j)) * g i := fun i => by
    cases h : i j
    · rw [← h, update_eq_self]
    · simp
  simp only [mul_add, sum_add_distrib, e', ← e]
  rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
/-- Before the first round the whole cube is summed. -/
theorem part_univ (a : ι → Bool → K) (F : (ι → K) → K) (x : ι → K) :
    part a univ F x = ∑ i : ι → Bool, (∏ k, a k (i k)) * F (vertex i) := by
  simp only [part, mem_univ, if_true]; congr
  funext i; congr; funext k; simp [mix, vertex]
theorem part_univ_eq (r : ι → K) (F : (ι → K) → K) (x : ι → K) :
    part (eqW r) univ F x = mle (fun i => F (vertex i)) r := part_univ _ _ _
theorem part_univ_one (F : (ι → K) → K) (x : ι → K) : part oneW univ F x = ∑ i : ι → Bool, F (vertex i) := by
  simp [part_univ, oneW]
/-- After the last round the claim is the value at the point. -/
theorem part_empty (a : ι → Bool → K) (F : (ι → K) → K) (x : ι → K) : part a ∅ F x = F x := by
  have : ∀ i, mix ∅ x i = x := fun i => by funext k; simp [mix]
  simp only [part, notMem_empty, if_false, this]
  rw [← sum_mul, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ b => (1 - bit b : K)]
  simp only [Fintype.sum_bool, bit_true, bit_false, sub_self, sub_zero, zero_add, prod_const_one, one_mul]
theorem part_congr {a b : ι → Bool → K} {S : Finset ι} (F : (ι → K) → K) {x y : ι → K}
    (ha : ∀ k ∈ S, a k = b k) (hx : ∀ k ∉ S, x k = y k) : part a S F x = part b S F y := by
  refine sum_congr rfl fun i _ => ?_
  congr 1
  · exact prod_congr rfl fun k _ => by split_ifs with h <;> simp [ha k, h]
  · congr 1; funext k; unfold mix; split_ifs with h <;> simp [hx k, h]
/-- The claim before a round is the weighted sum of the round's polynomial at 0 and 1. -/
theorem part_insert (a : ι → Bool → K) {S : Finset ι} (F : (ι → K) → K) (x : ι → K) {j : ι} (hj : j ∉ S) :
    part a (insert j S) F x = a j false * round a S F x j 0 + a j true * round a S F x j 1 := by
  have key : ∀ (i : ι → Bool) (b : Bool), (1 - bit (i j)) *
      ((∏ k, if k ∈ insert j S then a k (update i j b k) else 1 - bit (update i j b k)) *
        F (mix (insert j S) x (update i j b))) =
      a j b * ((∏ k, if k ∈ S then a k (i k) else 1 - bit (i k)) * F (mix S (update x j (bit b)) i)) := fun i b => by
    have m : mix (insert j S) x (update i j b) = mix S (update x j (bit b)) i := by
      funext k; by_cases h : k = j
      · subst h; simp [mix, hj]
      · simp [mix, h]
    rw [m, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j)]
    have : ∏ k ∈ univ.erase j, (if k ∈ insert j S then a k (update i j b k) else 1 - bit (update i j b k)) =
        ∏ k ∈ univ.erase j, (if k ∈ S then a k (i k) else 1 - bit (i k)) :=
      prod_congr rfl fun k hk => by simp [ne_of_mem_erase hk]
    rw [this]; simp [hj]; ring
  rw [part, sum_split j]
  simp only [mul_add, key, sum_add_distrib, round, part, mul_sum, bit_true, bit_false]
/-- The round's polynomial has the degree of the summand. -/
theorem DegEach.round {d : ℕ} {F : (ι → K) → K} (h : DegEach d F) (a : ι → Bool → K) {S : Finset ι} (x : ι → K) {j : ι}
    (hj : j ∉ S) : IsPoly d (round a S F x j) := by
  refine IsPoly.sum univ fun i _ => IsPoly.smul _ ?_
  have : ∀ t, mix S (update x j t) i = update (mix S x i) j t := fun t => by
    funext k; by_cases e : k = j
    · subst e; simp [mix, hj]
    · simp [mix, e]
  simpa only [this] using h (mix S x i) j
theorem later_zero (m : ℕ) : later m 0 = univ := by simp [later]
theorem later_end {m j : ℕ} (h : m ≤ j) : later m j = ∅ := by
  ext k; simp [later]; omega
theorem later_succ {m : ℕ} (j : Fin m) : later m j = insert j (later m (j + 1)) := by
  ext k; simp [later, Fin.ext_iff]; omega
theorem not_mem_later {m : ℕ} (j : Fin m) : j ∉ later m (j + 1) := by simp [later]

/-! ## Honest rounds -/
theorem eqStepD_poly {d : ℕ} (r c : K) (m : Fin d → K) : IsPoly d (eqStepD r c m) :=
  (IsPoly.const d _).add (IsPoly.sum univ fun k _ => ((IsPoly.pow _).smul _).mono k.2)
theorem eqStepD_fits {d : ℕ} (r c : K) (m : Fin d → K) : (1 - r) * eqStepD r c m 0 + r * eqStepD r c m 1 = c := by
  simp [eqStepD]; ring
theorem plainStepD_poly {d : ℕ} (p c₀ : K) (m : Fin d → K) : IsPoly (d + 1) (plainStepD p c₀ m) :=
  ((IsPoly.const _ _).add ((IsPoly.id.smul _).mono (by omega))).add
    (IsPoly.sum univ fun k _ => ((IsPoly.pow _).smul _).mono (by omega))
theorem plainStepD_fits {d : ℕ} (p c₀ : K) (m : Fin d → K) : plainStepD p c₀ m 0 + plainStepD p c₀ m 1 = p := by
  simp [plainStepD]; ring
/-- With a true claim, the true coefficients give the true value. -/
theorem eqStepD_honest {d : ℕ} {g : K → K} (h : IsPoly d g) (r t : K) :
    eqStepD r ((1 - r) * g 0 + r * g 1) (fun k : Fin d => (poly d g).coeff (k + 1)) t = g t := by
  rw [h.eval_sum t, h.eval_sum 0, h.eval_sum 1]
  simp [eqStepD, sum_range_succ', Finset.sum_range]; ring
theorem plainStepD_honest {d : ℕ} {g : K → K} (h : IsPoly (d + 1) g) (t : K) :
    plainStepD (g 0 + g 1) ((poly (d + 1) g).coeff 0) (fun k : Fin d => (poly (d + 1) g).coeff (k + 2)) t = g t := by
  rw [h.eval_sum t, h.eval_sum 0, h.eval_sum 1]
  simp [plainStepD, Finset.sum_range]; simp [Fin.sum_univ_succ, add_assoc]; ring
theorem eqStep_poly (r c c₁ c₂ : K) : IsPoly 2 (eqStep r c c₁ c₂) :=
  (IsPoly.const 2 _).add (IsPoly.id.mul ((IsPoly.const 1 c₁).add (IsPoly.id.mul (IsPoly.const 0 c₂))))
theorem plainStep_poly (p c₀ c₂ : K) : IsPoly 2 (plainStep p c₀ c₂) :=
  (IsPoly.const 2 _).add (IsPoly.id.mul ((IsPoly.const 1 _).add (IsPoly.id.mul (IsPoly.const 0 c₂))))
variable [CharP K 2]
theorem eqStep_fits (r c c₁ c₂ : K) : (1 - r) * eqStep r c c₁ c₂ (0 : K) + r * eqStep r c c₁ c₂ (1 : K) = c := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  simp [eqStep]; linear_combination (r * (c₁ + c₂)) * this
theorem plainStep_fits (p c₀ c₂ : K) : plainStep p c₀ c₂ (0 : K) + plainStep p c₀ c₂ (1 : K) = p := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  simp [plainStep]; linear_combination (c₀ + c₂) * this
theorem eqStep_honest {g : K → K} (h : IsPoly 2 g) (r t : K) :
    eqStep r ((1 - r) * g 0 + r * g 1) ((poly 2 g).coeff 1) ((poly 2 g).coeff 2) t = g t := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [h.eval_two t, h.eval_two 0, h.eval_two 1]
  simp [eqStep]; linear_combination (r * ((poly 2 g).coeff 1 + (poly 2 g).coeff 2)) * this
theorem plainStep_honest {g : K → K} (h : IsPoly 2 g) (t : K) :
    plainStep (g 0 + g 1) ((poly 2 g).coeff 0) ((poly 2 g).coeff 2) t = g t := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [h.eval_two t, h.eval_two 0, h.eval_two 1]
  simp [plainStep]; linear_combination (t * ((poly 2 g).coeff 0 + (poly 2 g).coeff 2)) * this
end Ring

section Field
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
/-- A polynomial function that is not zero has at most `d` roots. -/
theorem IsPoly.allBut {d : ℕ} {g : K → K} (h : IsPoly d g) {u : K} (hu : g u ≠ 0) : AllBut d fun t => g t ≠ 0 := by
  classical
  obtain ⟨p, c, v⟩ := h
  have : p ≠ 0 := fun e => hu (by simp [v, e])
  exact ⟨p.roots.toFinset, ((Multiset.toFinset_card_le _).trans (card_roots' p)).trans c, fun t ht e =>
    ht (by simpa [this, v] using e)⟩
theorem IsPoly.allBut_ne {d : ℕ} {g h : K → K} (a : IsPoly d g) (b : IsPoly d h) (n : g ≠ h) :
    AllBut d fun t => g t ≠ h t :=
  let ⟨_, hu⟩ := ne_iff.1 n; ((a.sub b).allBut (sub_ne_zero.2 hu)).mono le_rfl fun _ => sub_ne_zero.1
theorem poly_unique [Fintype K] {d : ℕ} (hd : d < Fintype.card K) {g : K → K} {p : K[X]} (c : p.natDegree ≤ d)
    (v : ∀ t, g t = p.eval t) : poly d g = p :=
  eq_of_natDegree_lt_card_of_eval_eq _ _ injective_id (fun t => by rw [id, ← IsPoly.eval ⟨p, c, v⟩, v])
    (max_lt ((poly_deg d g).trans_lt hd) (c.trans_lt hd))
/-- **A false claim stays false.** The prover's polynomial `g` fits the claim `c`, which is not the partial sum. Then its value
is not the next partial sum, for all but `d` challenges. -/
theorem round_sound {d : ℕ} {F : (ι → K) → K} (h : DegEach d F) (a : ι → Bool → K) {S : Finset ι} (x : ι → K) {j : ι}
    (hj : j ∉ S) {g : K → K} (hg : IsPoly d g) {c : K} (fits : a j false * g 0 + a j true * g 1 = c)
    (no : c ≠ part a (insert j S) F x) : AllBut d fun t => g t ≠ part a S F (update x j t) :=
  hg.allBut_ne (h.round a x hj) fun e => no (by rw [part_insert a F x hj, ← fits, e]; rfl)
theorem eqStepD_sound {d : ℕ} {F : (ι → K) → K} (h : DegEach d F) (r : ι → K) {S : Finset ι} (x : ι → K) {j : ι}
    (hj : j ∉ S) {c : K} (no : c ≠ part (eqW r) (insert j S) F x) (m : Fin d → K) :
    AllBut d fun t => eqStepD (r j) c m t ≠ part (eqW r) S F (update x j t) :=
  round_sound h _ x hj (eqStepD_poly _ _ _) (eqStepD_fits _ _ _) no
theorem plainStepD_sound {d : ℕ} {F : (ι → K) → K} (h : DegEach (d + 1) F) {S : Finset ι} (x : ι → K) {j : ι}
    (hj : j ∉ S) {p : K} (no : p ≠ part oneW (insert j S) F x) (c₀ : K) (m : Fin d → K) :
    AllBut (d + 1) fun t => plainStepD p c₀ m t ≠ part oneW S F (update x j t) :=
  round_sound h _ x hj (plainStepD_poly _ _ _) (by simpa [oneW] using plainStepD_fits p c₀ m) no
theorem eqStep_sound [CharP K 2] {F : (ι → K) → K} (h : DegEach 2 F) (r : ι → K) {S : Finset ι} (x : ι → K) {j : ι}
    (hj : j ∉ S) {c : K} (no : c ≠ part (eqW r) (insert j S) F x) (c₁ c₂ : K) :
    AllBut 2 fun t => eqStep (r j) c c₁ c₂ t ≠ part (eqW r) S F (update x j t) :=
  round_sound h _ x hj (eqStep_poly _ _ _ _) (eqStep_fits _ _ _ _) no
theorem plainStep_sound [CharP K 2] {F : (ι → K) → K} (h : DegEach 2 F) {S : Finset ι} (x : ι → K) {j : ι}
    (hj : j ∉ S) {p : K} (no : p ≠ part oneW (insert j S) F x) (c₀ c₂ : K) :
    AllBut 2 fun t => plainStep p c₀ c₂ t ≠ part oneW S F (update x j t) :=
  round_sound h _ x hj (plainStep_poly _ _ _) (by simpa [oneW] using plainStep_fits p c₀ c₂) no

/-! ## Drawing a point and a combination one element at a time -/
omit [Fintype ι] in
/-- Fixing one more coordinate kills a function that is not zero for at most `d` values. -/
theorem Alive.fix {d : ℕ} {F : (ι → K) → K} (h : DegEach d F) {S : Finset ι} {x : ι → K} (al : Alive S F x) {j : ι}
    (hj : j ∉ S) : AllBut d fun t => Alive (insert j S) F (update x j t) := by
  obtain ⟨y, e, n⟩ := al
  refine ((h y j).allBut (u := y j) (by simpa using n)).mono le_rfl fun t ht => ⟨_, fun k hk => ?_, ht⟩
  by_cases c : k = j
  · subst c; simp
  · simp [c, e k ((mem_insert.1 hk).resolve_left c)]
theorem alive_empty {f : (ι → Bool) → K} {i : ι → Bool} (h : f i ≠ 0) (x : ι → K) : Alive ∅ (mle f) x :=
  ⟨vertex i, by simp, by rwa [mle_vertex]⟩
omit [DecidableEq ι] in
theorem Alive.univ {F : (ι → K) → K} {x : ι → K} (h : Alive univ F x) : F x ≠ 0 := by
  obtain ⟨y, e, n⟩ := h
  rwa [show y = x from funext fun k => e k (mem_univ k)] at n
/-- The same for a vector of extensions: one value at most. -/
theorem alive_vector {β : Type} (f : β → (ι → Bool) → K) {S : Finset ι} {x : ι → K}
    (al : ∃ n, Alive S (mle (f n)) x) {j : ι} (hj : j ∉ S) :
    AllBut 1 fun t => ∃ n, Alive (insert j S) (mle (f n)) (update x j t) :=
  let ⟨n, h⟩ := al; (h.fix (degEach_mle _) hj).mono le_rfl fun _ ht => ⟨n, ht⟩
theorem line_allBut {V : Type} [AddCommGroup V] [Module K V] {u e : V} (h : u ≠ 0 ∨ e ≠ 0) :
    AllBut 1 fun t : K => u + t • e ≠ 0 := by
  classical
  by_cases ex : ∃ t : K, u + t • e = 0
  · obtain ⟨t, ht⟩ := ex
    refine ⟨{t}, by simp, fun s hs z => ?_⟩
    have : (s - t) • e = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel (z.trans ht.symm)
    have he : e = 0 := (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by simpa using hs))
    simp_all
  · exact AllBut.of_all fun t z => ex ⟨t, z⟩
/-- A running sum `u` and errors still to be weighted, not all zero, stay so for all but one weight. -/
theorem combine_allBut {V : Type} [AddCommGroup V] [Module K V] {u e : V} {es : List V}
    (h : u ≠ 0 ∨ ∃ x ∈ e :: es, x ≠ 0) : AllBut 1 fun t : K => u + t • e ≠ 0 ∨ ∃ x ∈ es, x ≠ 0 := by
  by_cases r : ∃ x ∈ es, x ≠ 0
  · exact AllBut.of_all fun _ => .inr r
  · refine (line_allBut (K := K) (u := u) (e := e) ?_).mono le_rfl fun _ => .inl
    rcases h with h | ⟨x, hx, n⟩
    · exact .inl h
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [.inr n, absurd ⟨x, hx, n⟩ r]
end Field
end Vrf.Math.Sumcheck
