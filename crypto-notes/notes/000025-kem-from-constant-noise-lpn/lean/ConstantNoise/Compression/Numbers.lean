import ConstantNoise.Compression.Rank
import ConstantNoise.Compression.Recursion

/-! # Adding up the bounds for the coded leaves

The bound of `dependent_rows` is evaluated in whole numbers, rounded upwards, with 320 binary places. Its free parameter is
given for each leaf by one byte of a certificate. -/

noncomputable section
namespace ConstantNoise.Compression
variable {x y : ℝ} {X Y d : ℕ} {ν : Law ℤ}

/-! ## Rounding upwards -/

def one : ℕ := 2 ^ 320

theorem one_eq : (one : ℝ) = 2 ^ 320 := by rw [one, Nat.cast_pow, Nat.cast_ofNat]

theorem one_pos : (0 : ℝ) < one := by rw [one_eq]; positivity

/-- 0 ≤ x ≤ X / 2^320 -/
def Above (x : ℝ) (X : ℕ) : Prop := 0 ≤ x ∧ x * one ≤ X

def mulUp (X Y : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul X Y) one) 1

/-- A power by repeated squaring, for an exponent of at most this many bits. -/
def powUp (bits : ℕ) : (X e : ℕ) → ℕ :=
  Nat.rec (fun _ _ => one) (fun _ rest X e =>
    bif Nat.beq e 0 then one
    else bif Nat.beq (Nat.mod e 2) 0 then rest (mulUp X X) (Nat.div e 2)
    else mulUp X (rest (mulUp X X) (Nat.div e 2))) bits

theorem div_le_succ (a b : ℕ) : (a / b : ℝ) ≤ (a / b + 1 : ℕ) := by
  simpa only [Nat.floor_div_eq_div, Nat.cast_succ] using (Nat.lt_floor_add_one (a / b : ℝ)).le

theorem sub_le_cast (a b : ℕ) : (a - b : ℝ) ≤ (a - b : ℕ) := by
  rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
  exact le_tsub_add

theorem above_self (X : ℕ) : Above (X / one) X :=
  ⟨div_nonneg (Nat.cast_nonneg X) one_pos.le, (div_mul_cancel₀ _ one_pos.ne').le⟩

theorem above_inverse (X : ℕ) : Above (1 / (X / one)) (one * one / X + 1) :=
  ⟨div_nonneg zero_le_one (above_self X).1, le_trans (by rw [one_div_div, Nat.cast_mul, div_mul_eq_mul_div]) (div_le_succ ..)⟩

theorem Above.one_add (h : Above x X) : Above (1 + x) (one + X) :=
  ⟨add_nonneg zero_le_one h.1, by rw [Nat.cast_add]; linarith [h.2]⟩

theorem Above.sub_one (h : Above x X) (le : 1 ≤ x) : Above (x - 1) (X - one) :=
  ⟨sub_nonneg.2 le, by linarith [h.2, sub_le_cast X one]⟩

theorem Above.mul (hx : Above x X) (hy : Above y Y) : Above (x * y) (mulUp X Y) := by
  refine ⟨mul_nonneg hx.1 hy.1, le_trans ?_ (div_le_succ (X * Y) one)⟩
  rw [le_div_iff₀ one_pos, Nat.cast_mul]
  linarith [mul_le_mul hx.2 hy.2 (mul_nonneg hy.1 one_pos.le) (Nat.cast_nonneg _)]

theorem Above.pow (h : Above x X) {bits e : ℕ} (lt : e < 2 ^ bits) : Above (x ^ e) (powUp bits X e) := by
  induction bits generalizing x X e with
  | zero => rw [show e = 0 by omega]; exact ⟨by simp, by simp [powUp]⟩
  | succ bits ih =>
    have half := ih (h.mul h) (e := e / 2) (by omega)
    rw [← sq, ← pow_mul] at half
    show Above _ (bif Nat.beq e 0 then one
      else bif Nat.beq (e % 2) 0 then powUp bits _ (e / 2) else mulUp X (powUp bits _ (e / 2)))
    simp only [Bool.cond_eq_ite, Nat.beq_eq]
    split_ifs with zero
    · simp [Above, zero]
    · rwa [show 2 * (e / 2) = e by omega] at half
    · simpa only [← pow_succ', show 2 * (e / 2) + 1 = e by omega] using h.mul half

/-- (q^l - 1 - l (q - 1)) / (q - 1)^2 for q = Q / 2^320, given a bound on q^l. -/
def seriesUp (Q l power : ℕ) : ℕ := (power + l * one - (one + l * Q)) * one ^ 2 / Q.dist one ^ 2 + 1

theorem above_pairSeries {Q l power : ℕ} (ne : Q ≠ one) (h : Above ((Q / one) ^ l) power) :
    Above (pairSeries (Q / one) l) (seriesUp Q l power) := by
  have pos := one_pos
  have nonneg := (above_self Q).1
  have value : (Q / one : ℝ) * one = Q := div_mul_cancel₀ _ pos.ne'
  have apart : (Q / one : ℝ) - 1 ≠ 0 := by rwa [sub_ne_zero, Ne, div_eq_one_iff_eq pos.ne', Nat.cast_inj]
  generalize (Q / one : ℝ) = q at h nonneg value apart
  rw [seriesUp]
  refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity, le_trans ?_ (div_le_succ ..)⟩
  have gap : (Q.dist one : ℝ) ^ 2 = (q - 1) ^ 2 * one ^ 2 := by
    rcases le_total Q one with le | le <;> rw [Nat.dist, Nat.sub_eq_zero_of_le le, Nat.cast_add, Nat.cast_sub le, ← value] <;>
      push_cast <;> ring
  have top := sub_le_cast (power + l * one) (one + l * Q)
  simp only [Nat.cast_add, Nat.cast_mul, ← value] at top
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, gap, mul_div_mul_right _ _ (by positivity), le_div_iff₀' (by positivity),
    ← mul_assoc, pairSeries_eq]
  linarith [h.2]

/-! ## One leaf -/

/-- The bound of `dependent_rows` for a = A / 2^47 and σ = 1 - 2846 k / 2^40, or 1 if that lemma does not apply. As the byte
`k` goes from 0 to 255, the parameter x goes from 1 to nearly 2. -/
def leafBound (l μ A k : ℕ) : ℕ :=
  let σ := (2 ^ 40 - 2846 * k) * 2 ^ 280
  let a := A * 2 ^ 273
  let x := powUp 28 (one * one / σ + 1) (2 ^ 20)
  let q := mulUp (one + mulUp a (x - one)) (powUp 28 σ μ)
  if x ≤ 2 * one ∧ q ≠ one ∧ μ ≤ 2 ^ 20 ∧ l + bandColumns μ l ≤ 1040 * 1344 then
    l * (A * 2 ^ 81) + mulUp (mulUp (mulUp a a) (powUp 28 σ (margin μ + μ))) (seriesUp q l (powUp 28 q l))
  else one

theorem le_leafBound {force : Law Bool} {l μ A k : ℕ} (rare : force.pr (· = true) ≤ A / 2 ^ 47) (byte : k < 256) :
    ((unif (Str (1040 * 1344))).ex fun β => (chosenRows fun _ => force).pr (Dependent (bandMatrix (tape β) μ l))) * one ≤
      leafBound l μ A k := by
  have pos := one_pos
  unfold leafBound
  extract_lets σ a x q
  split_ifs with applies
  swap
  · exact mul_le_of_le_one_left pos.le (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
  obtain ⟨le_two, ne, small, long⟩ := applies
  have posσ : (0 : ℝ) < σ / one := div_pos (Nat.cast_pos.2 (by omega)) pos
  have le_one : (σ / one : ℝ) ≤ 1 := (div_le_one pos).2 (Nat.cast_le.2 (by unfold one; omega))
  obtain ⟨ξ, value⟩ : ∃ ξ : ℝ, ξ = 1 / (σ / one) ^ 2 ^ 20 := ⟨_, rfl⟩
  have ha : Above (A / 2 ^ 47) a := ⟨by positivity, by rw [one_eq]; push_cast [a]; linarith⟩
  have hx : Above ξ x := by
    rw [value, ← one_div_pow]
    exact (above_inverse σ).pow (by norm_num)
  have lo : 1 ≤ ξ := value ▸ one_le_one_div (pow_pos posσ _) (pow_le_one₀ posσ.le le_one)
  have hi : ξ ≤ 2 := le_of_mul_le_mul_right (hx.2.trans (by exact_mod_cast le_two)) pos
  have hq : Above ((1 + A / 2 ^ 47 * (ξ - 1)) * (σ / one) ^ μ) q :=
    (ha.mul (hx.sub_one lo)).one_add.mul ((above_self σ).pow (by omega))
  have decay := (above_self σ).pow (bits := 28) (e := margin μ + μ) (by unfold margin; split <;> omega)
  have series := above_pairSeries ne ((above_self q).pow (bits := 28) (e := l) (by omega))
  have bound := dependent_rows long small posσ le_one value hi rare ((le_div_iff₀ pos).2 hq.2)
  refine (mul_le_mul_of_nonneg_right bound pos.le).trans ?_
  rw [add_mul, Nat.cast_add, sq]
  exact add_le_add (by rw [one_eq]; push_cast; linarith only []) (((ha.mul ha).mul decay).mul series).2

/-! ## A subtree -/

/-- The risk for a uniform sequence β. -/
def meanRisk (node : Tree d) (ν : Law ℤ) : ℝ := (unif (Str (1040 * 1344))).ex fun β => risk (tape β) node ν

theorem meanRisk_inner (left right : Tree d) (ν : Law ℤ) :
    meanRisk (.inner left right) ν = meanRisk left (leftLaw ν) + meanRisk right (rightLaw ν) := by
  simp only [meanRisk, risk, Law.ex_add]

def codedLeaves : {d : ℕ} → Tree d → ℕ
  | _, .plain => 0
  | _, .coded _ => 1
  | _, .inner left right => codedLeaves left + codedLeaves right

/-- The sum over the coded leaves. The number `choices` has one byte k for each of them. -/
def treeBound : {d : ℕ} → Tree d → (P choices : ℕ) → ℕ
  | _, .plain, _, _ => 0
  | d, .coded μ, P, choices => leafBound (positions d) μ (forcedMass P) (choices % 256)
  | _, .inner left right, P, choices =>
    treeBound left (children P) choices + treeBound right (rightHalf (children P)) (choices >>> (8 * codedLeaves left))

theorem le_treeBound (node : Tree d) {P : ℕ} (choices : ℕ) (h : Bounds P ν) (range : InRange ν) :
    meanRisk node ν * one ≤ treeBound node P choices := by
  induction node generalizing ν P choices with
  | plain => simp [meanRisk, risk]
  | coded μ =>
    simp only [meanRisk, risk, treeBound]
    exact le_leafBound (h.forced range) (by omega)
  | inner left right ihl ihr =>
    rw [meanRisk_inner, treeBound, add_mul, Nat.cast_add]
    exact add_le_add (ihl _ (h.left range) range.left) (ihr _ (h.right range) range.right)

/-! ## The tree in pieces

The kernel evaluates one subtree at a time, so that it needs little memory. -/

/-- A node of the tree, with the bounds on the law of its scaled biases. -/
structure Site where
  height : ℕ
  node : Tree height
  masses : ℕ

def root : Site := ⟨14, parsedTree, rootMasses⟩

namespace Site

def left : Site → Site
  | ⟨_, .inner left _, P⟩ => ⟨_, left, children P⟩
  | leaf => leaf

def right : Site → Site
  | ⟨_, .inner _ right, P⟩ => ⟨_, right, rightHalf (children P)⟩
  | leaf => leaf

/-- The risk of this subtree is at most `bound` / 2^152. -/
def RiskAtMost (site : Site) (bound : ℕ) : Prop :=
  ∀ ν, Bounds site.masses ν → InRange ν → meanRisk site.node ν ≤ bound / 2 ^ 152

variable {site : Site} {a b : ℕ}

theorem RiskAtMost.check (choices : ℕ) (le : treeBound site.node site.masses choices ≤ a * 2 ^ 168 := by decide +kernel) :
    site.RiskAtMost a := by
  intro ν h range
  replace le := (le_treeBound _ choices h range).trans (Nat.cast_le.2 le)
  rw [one_eq] at le
  push_cast at le
  linarith

theorem RiskAtMost.join (first : site.left.RiskAtMost a) (second : site.right.RiskAtMost b) : site.RiskAtMost (a + b) := by
  intro ν h range
  rw [Nat.cast_add, add_div]
  obtain ⟨_, _ | _ | _, P⟩ := site <;> simp only [left, right, RiskAtMost] at first second h ⊢
  · exact le_add_of_le_of_nonneg (first ν h range) (by positivity)
  · exact le_add_of_le_of_nonneg (first ν h range) (by positivity)
  · rw [meanRisk_inner]
    exact add_le_add (first _ (h.left range) range.left) (second _ (h.right range) range.right)

end Site

end ConstantNoise.Compression
