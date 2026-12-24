import CliqueToHypergraph.Definitions
import Shared.Probability.Basic

/-!
# Independent signs

A sign is a `Bool`, with `true` for +1, so the product of two signs is `a == b`. Every random object in the proof, from
the graph to the forged table, consists of independent signs once their means are known.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

/-! ## Signs as numbers, and clipping -/

/-- The number ±1 that a sign stands for. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl
@[simp] theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp
@[simp] theorem sgn_beq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by cases a <;> cases b <;> simp
@[simp] theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp
@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp
@[simp] theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp

/-- The nearest point of `[-1, 1]`. -/
def clip (x : ℝ) : ℝ := Set.projIcc (-1) 1 (by norm_num) x

theorem abs_clip_le (x : ℝ) : |clip x| ≤ 1 := abs_le.2 (Set.projIcc _ _ _ x).2

theorem clip_of_abs_le {x : ℝ} (h : |x| ≤ 1) : clip x = x := by rw [clip, Set.projIcc_of_mem _ (abs_le.1 h)]

theorem clip_cases (x : ℝ) : x ≤ -1 ∧ clip x = -1 ∨ (-1 ≤ x ∧ x ≤ 1) ∧ clip x = x ∨ 1 ≤ x ∧ clip x = 1 := by
  rw [clip, Set.coe_projIcc]; grind

@[simp] theorem clip_zero : clip 0 = 0 := clip_of_abs_le (by simp)

@[simp] theorem clip_neg (x : ℝ) : clip (-x) = -clip x := by simp only [clip, Set.coe_projIcc]; grind

theorem clip_mono : Monotone clip := Set.monotone_projIcc _

theorem abs_clip_sub_clip_le (x y : ℝ) : |clip x - clip y| ≤ |x - y| := Set.abs_projIcc_sub_projIcc _

/-! ## One random sign -/

/-- A mean outside `[-1, 1]` is clipped. -/
theorem ex_randomSign (m : ℝ) (φ : Bool → ℝ) :
    (randomSign m).ex φ = (1 + clip m) / 2 * φ true + (1 - clip m) / 2 * φ false := by
  have clamp : max 0 (min 1 ((1 + m) / 2)) = (1 + clip m) / 2 := by rw [clip, Set.coe_projIcc]; grind
  obtain ⟨_, _⟩ := abs_le.1 (abs_clip_le m)
  rw [randomSign, coin_eq_clamp, clamp, ex_coin (by linarith) (by linarith)]
  ring

@[simp] theorem ex_randomSign_sgn (m : ℝ) : (randomSign m).ex sgn = clip m := by
  rw [ex_randomSign, sgn_true, sgn_false]; ring

@[simp] theorem randomSign_clip (m : ℝ) : randomSign (clip m) = randomSign m :=
  Law.ext' fun φ => by simp only [ex_randomSign, clip_of_abs_le (abs_clip_le m)]

theorem randomSign_zero : randomSign 0 = unif Bool := by rw [randomSign, add_zero, coin_half]

theorem randomSign_sgn (b : Bool) : randomSign (sgn b) = Law.pure b :=
  Law.ext' fun φ => by rw [ex_randomSign, clip_of_abs_le (abs_sgn b).le]; cases b <;> norm_num

theorem randomSign_one : randomSign 1 = Law.pure true := randomSign_sgn true

/-- A random sign is determined by its mean. -/
theorem randomSign_ex_sgn (μ : Law Bool) : randomSign (μ.ex sgn) = μ := by
  refine Law.ext' fun φ => ?_
  have affine (b : Bool) : φ b = (φ true + φ false) / 2 + (φ true - φ false) / 2 * sgn b := by
    cases b <;> simp only [sgn_true, sgn_false] <;> ring
  rw [ex_randomSign, clip_of_abs_le (μ.abs_ex_le_const fun b => (abs_sgn b).le), μ.ex_congr affine, μ.ex_add,
    μ.ex_const, μ.ex_const_mul]
  ring

/-- A sign with a random mean is a sign with the average mean. -/
theorem bind_randomSign {Ω : Type*} (μ : Law Ω) {m : Ω → ℝ} (hm : ∀ ω ∈ μ.support, |m ω| ≤ 1) :
    (μ.bind fun ω => randomSign (m ω)) = randomSign (μ.ex m) := by
  rw [← randomSign_ex_sgn (μ.bind _), Law.ex_bind]
  exact congrArg _ (μ.ex_congr_support fun ω h => by rw [ex_randomSign_sgn, clip_of_abs_le (hm ω h)])

theorem close_randomSign (m m' : ℝ) : Close (|m - m'| / 2) (randomSign m) (randomSign m') := by
  classical
  intro E
  obtain ⟨_, _⟩ := abs_le.1 (abs_clip_sub_clip_le m m')
  simp only [Law.pr_eq, ex_randomSign]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Many signs -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Independent signs with the means `m i`. -/
def signs (m : ι → ℝ) : Law (ι → Bool) := Law.pi fun i => randomSign (m i)

open Classical in
/-- Independent signs, of mean `θ` at the positions that are `inside` and of mean 0 elsewhere. -/
def planted (θ : ℝ) (inside : ι → Prop) : Law (ι → Bool) := signs fun i => if inside i then θ else 0

theorem planted_eq (θ : ℝ) (inside : ι → Prop) [DecidablePred inside] :
    planted θ inside = signs fun i => if inside i then θ else 0 := by
  unfold planted
  exact congrArg _ (funext fun i => by split_ifs <;> rfl)

theorem signs_zero : (signs fun _ : ι => 0) = unif (ι → Bool) := by
  simp only [signs, randomSign_zero, unif_fun]

theorem signs_sgn (y : ι → Bool) : (signs fun i => sgn (y i)) = Law.pure y := by
  simp only [signs, randomSign_sgn, Law.pi_pure]

theorem ex_signs_sgn (m : ι → ℝ) (i : ι) : ((signs m).ex fun y => sgn (y i)) = clip (m i) :=
  (Law.ex_pi_apply (fun i => randomSign (m i)) i sgn).trans (ex_randomSign_sgn _)

theorem mass_signs_eq_prod {m : ι → ℝ} (hm : ∀ i, |m i| ≤ 1) (y : ι → Bool) :
    (signs m).mass y = ∏ i, (1 + m i * sgn (y i)) / 2 := by
  refine (Law.mass_pi _ y).trans (prod_congr rfl fun i _ => ?_)
  rw [Law.mass_def, Law.pr_eq, ex_randomSign, clip_of_abs_le (hm i)]
  cases y i <;> simp [sub_eq_add_neg]

/-- Reading distinct positions. -/
theorem signs_map_comp (m : ι → ℝ) {e : κ → ι} (he : Function.Injective e) :
    ((signs m).map fun y k => y (e k)) = signs fun k => m (e k) :=
  Law.pi_map_comp _ he

theorem planted_map_comp (θ : ℝ) (inside : ι → Prop) {e : κ → ι} (he : Function.Injective e) :
    ((planted θ inside).map fun y k => y (e k)) = planted θ fun k => inside (e k) :=
  signs_map_comp _ he

/-- Changing the means a little changes the law a little. -/
theorem close_signs (m m' : ι → ℝ) : Close (∑ i, |m i - m' i| / 2) (signs m) (signs m') :=
  Close.pi fun _ => close_randomSign _ _

theorem abs_ex_signs_sub_le (m m' : ι → ℝ) {φ : (ι → Bool) → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :
    |(signs m).ex φ - (signs m').ex φ| ≤ ∑ i, |m i - m' i| := by
  refine ((close_signs m m').abs_ex_sub_le_mul (fun y => (abs_le.1 (hφ y)).1) fun y => (abs_le.1 (hφ y)).2).trans ?_
  rw [← sum_div]
  linarith

/-- Means that are independent random variables may be replaced by their expectations. -/
theorem pi_bind_signs {Ω : ι → Type*} (μ : ∀ i, Law (Ω i)) {m : ∀ i, Ω i → ℝ}
    (hm : ∀ i, ∀ ω ∈ (μ i).support, |m i ω| ≤ 1) :
    ((Law.pi μ).bind fun ω => signs fun i => m i (ω i)) = signs fun i => (μ i).ex (m i) := by
  unfold signs
  rw [← Law.pi_bind μ fun i ω => randomSign (m i ω)]
  exact congrArg _ (funext fun i => bind_randomSign _ (hm i))

/-! ## The planted problems as independent signs -/

theorem withDenseSubhypergraph_eq {n : ℕ} (P : ℕ) (θ : ℝ) (S : Finset (Fin n)) :
    withDenseSubhypergraph P θ S = planted θ fun e : Edge P n => e.1 ⊆ S :=
  (planted_eq _ _).symm

theorem withClique_eq {N : ℕ} (X : Finset (Fin N)) : withClique X = planted 1 fun e : Edge 2 N => e.1 ⊆ X := by
  rw [planted_eq, withClique, unif_fun, ← Law.pi_map (fun _ => unif Bool) fun (e : Edge 2 N) b => b || e.1 ⊆ X]
  refine congrArg _ (funext fun e => ?_)
  by_cases h : e.1 ⊆ X
  · simp only [h, decide_true, Bool.or_true, ite_true, randomSign_one, Law.map_const]
  · simp only [h, decide_false, Bool.or_false, ite_false, randomSign_zero, Law.map_id]

/-! ## Functions of signs -/

/-- The inner product of two functions on uniform signs. -/
def corr (f g : (ι → Bool) → ℝ) : ℝ := (unif (ι → Bool)).ex fun y => f y * g y

/-- The mean square of a function on uniform signs. -/
def normSq (f : (ι → Bool) → ℝ) : ℝ := (unif (ι → Bool)).ex fun y => f y ^ 2

theorem normSq_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ normSq f := Law.ex_nonneg _ _ fun _ => sq_nonneg _

/-- The response of `f` to a set: its mean on signs that lean by `η` towards +1 on the set. -/
def response (η : ℝ) (inside : ι → Prop) (f : (ι → Bool) → ℝ) : ℝ := (planted η inside).ex f

/-- The product of the values of `r` at `t` separate inputs. -/
def copies (t : ℕ) (r : (ι → Bool) → ℝ) (y : Fin t × ι → Bool) : ℝ := ∏ i, r fun v => y (i, v)

omit [Fintype ι] in
theorem abs_copies_le (t : ℕ) {r : (ι → Bool) → ℝ} (hr : ∀ y, |r y| ≤ 1) (y : Fin t × ι → Bool) :
    |copies t r y| ≤ 1 := by
  rw [copies, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hr _

theorem ex_signs_copies (t : ℕ) (r : (ι → Bool) → ℝ) (m : Fin t × ι → ℝ) :
    (signs m).ex (copies t r) = ∏ i, (signs fun v => m (i, v)).ex r := by
  rw [signs, Law.pi_uncurry, Law.ex_map]
  exact Law.ex_pi_prod (fun i => signs fun v => m (i, v)) fun _ => r

theorem response_copies (t : ℕ) (η : ℝ) (inside : ι → Prop) (r : (ι → Bool) → ℝ) :
    response η (fun u : Fin t × ι => inside u.2) (copies t r) = response η inside r ^ t := by
  refine (ex_signs_copies t r _).trans ((prod_const (response η inside r)).trans ?_)
  rw [card_univ, Fintype.card_fin]

end CliqueToHypergraph
