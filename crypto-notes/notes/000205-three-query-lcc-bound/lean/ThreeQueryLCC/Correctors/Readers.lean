import ThreeQueryLCC.Quadratic.Product

/-!
# Reading variables from copies of a state (Section 7.3)

The entries of a corrector's matrix are sums of products `y α * y β`, where each half is itself a product of variables.
We call a list of quantities `y` readable if there are operators `op α β` that have these products as their expected
values in one state, and that are transposed when the halves are exchanged. The operators are large, but
`op α β` and `op α' β'` take the state to nearly orthogonal vectors unless `α` and `α'` have variables in common.

For single variables, we take many copies of the state that lists them, and average `e α * (e β)ᵀ` over the copies. For
products we take tensor products, under which the overlaps multiply. This replaces the orthogonal decomposition in the
proof of Lemma 7.5, at the price of a constant factor.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Matrix Real
open Finset hiding card
open Fintype (card)
open scoped Kronecker

variable {X P P' Ω U : Type} [Fintype U] [Fintype Ω] [DecidableEq Ω] {y y' : X → P → ℝ} {k k' : P → P → ℝ} {L L' : ℝ}

/-- A state for each `x`, and an operator for each pair of halves. -/
structure Reader (X P U : Type) [Fintype U] where
  state : X → U → ℝ
  op : P → P → Matrix U U ℝ
  unit : ∀ x, state x ⬝ᵥ state x = 1
  transpose : ∀ α β, (op α β)ᵀ = op β α

namespace Reader

/-- The expected value of an operator. -/
def mean (O : Reader X P U) (x : X) (α β : P) : ℝ := O.state x ⬝ᵥ O.op α β *ᵥ O.state x

/-- The inner product of the vectors to which two operators take the state. -/
def overlap (O : Reader X P U) (x : X) (α β α' β' : P) : ℝ := O.op α β *ᵥ O.state x ⬝ᵥ O.op α' β' *ᵥ O.state x

/-- Take `l` copies of the state, and sum each operator over the copies. -/
theorem exists_copies (O : Reader X P U) (l : ℕ) : ∃ (U' : Type) (_ : Fintype U') (O' : Reader X P U'),
    log (card U') ≤ l * log (card U) ∧ (∀ x α β, O'.mean x α β = l * O.mean x α β) ∧
      ∀ x α β α' β', O'.overlap x α β α' β' =
        l * O.overlap x α β α' β' + l * (l - 1) * (O.mean x α β * O.mean x α' β') := by
  induction l with
  | zero => exact ⟨Unit, inferInstance, ⟨fun _ _ => 1, 0, by simp [dotProduct], by simp⟩, by simp [mean, overlap]⟩
  | succ l ih =>
    classical
    obtain ⟨U', _, O', size, first, second⟩ := ih
    simp only [mean, overlap] at first second ⊢
    refine ⟨U' × U, inferInstance, ⟨fun x => tensor (O'.state x) (O.state x), fun α β => O'.op α β ⊗ₖ 1 + 1 ⊗ₖ O.op α β,
      fun x => by rw [tensor_dotProduct, O.unit, O'.unit, mul_one], fun α β => ?_⟩,
      (log_card_prod_le size le_rfl).trans_eq (by push_cast; ring), fun x α β => ?_, fun x α β α' β' => ?_⟩
    · simp only [transpose_add, ← kroneckerMap_transpose, transpose_one, O.transpose, O'.transpose]
    all_goals
      simp only [add_mulVec, kronecker_mulVec_tensor, one_mulVec, add_dotProduct, dotProduct_add, tensor_dotProduct,
        dotProduct_comm (_ *ᵥ _) (O.state x), dotProduct_comm (_ *ᵥ _) (O'.state x), O.unit, O'.unit, first, second]
      push_cast
      ring

end Reader

/-- The products `y x α * y x β` can be read from states of dimension at most `exp L`, with overlaps at most
`k α α'`. -/
def Readable (y : X → P → ℝ) (L : ℝ) (k : P → P → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (O : Reader X P U), log (card U) ≤ L ∧ (∀ x α β, O.mean x α β = y x α * y x β) ∧
    ∀ x α β α' β', |O.overlap x α β α' β'| ≤ k α α'

namespace Readable

theorem mono (h : Readable y L k) (hy : ∀ x α, y x α = y' x α) (hL : L ≤ L') (hk : ∀ α α', k α α' ≤ k' α α') :
    Readable y' L' k' :=
  let ⟨U, _, O, size, mean, overlap⟩ := h
  ⟨U, _, O, size.trans hL, by simpa only [hy] using mean, fun _ _ _ _ _ => (overlap ..).trans (hk _ _)⟩

theorem comp (h : Readable y L k) (f : P' → P) : Readable (fun x α => y x (f α)) L fun α α' => k (f α) (f α') :=
  let ⟨U, _, O, size, mean, overlap⟩ := h
  ⟨U, _, ⟨O.state, fun α β => O.op (f α) (f β), O.unit, fun _ _ => O.transpose _ _⟩, size, fun _ _ _ => mean ..,
    fun _ _ _ _ _ => overlap ..⟩

theorem mul (h : Readable y L k) (h' : Readable y' L' k') :
    Readable (fun x α => y x α * y' x α) (L + L') fun α α' => k α α' * k' α α' := by
  obtain ⟨U, _, O, size, mean, overlap⟩ := h
  obtain ⟨U', _, O', size', mean', overlap'⟩ := h'
  refine ⟨U × U', inferInstance, ⟨fun x => tensor (O.state x) (O'.state x), fun α β => O.op α β ⊗ₖ O'.op α β,
    fun x => by rw [tensor_dotProduct, O.unit, O'.unit, mul_one],
    fun α β => by rw [← kroneckerMap_transpose, O.transpose, O'.transpose]⟩,
    log_card_prod_le size size', fun x α β => ?_, fun x α β α' β' => ?_⟩
  · simp only [Reader.mean, kronecker_mulVec_tensor, tensor_dotProduct] at mean mean' ⊢
    rw [mean, mean']
    ring
  · simp only [Reader.overlap, kronecker_mulVec_tensor, tensor_dotProduct, abs_mul]
    exact mul_le_mul (overlap ..) (overlap' ..) (abs_nonneg _) ((abs_nonneg _).trans (overlap x α β α' β'))

theorem prod {r : ℕ} {y : Fin r → X → P → ℝ} {k : Fin r → P → P → ℝ} (h : ∀ s, Readable (y s) L (k s)) :
    Readable (fun x α => ∏ s, y s x α) (r * L) fun α α' => ∏ s, k s α α' := by
  induction r with
  | zero =>
    exact ⟨Unit, inferInstance, ⟨fun _ _ => 1, fun _ _ => 1, by simp [dotProduct], by simp⟩,
      by simp [Reader.mean, Reader.overlap, dotProduct]⟩
  | succ r ih =>
    exact ((h 0).mul (ih fun s => h s.succ)).mono (fun _ _ => by rw [Fin.prod_univ_succ]) (by push_cast; linarith)
      fun _ _ => by rw [Fin.prod_univ_succ]

end Readable

/-- Single variables. The overlap of a variable with itself is about `τ a` if `1 / τ a` copies are spent on it. -/
theorem readable_variables {z : X → Ω → ℝ} {c : ℝ} (hc : 0 < c) (hz : ∀ x a, |z x a| ≤ c) {τ : Ω → ℝ}
    (hτ : ∀ a, 0 < τ a) {l : ℕ} (hl : 1 ≤ l) (enough : ∑ a, 1 / τ a ≤ l) :
    Readable z (l * log (card Ω + 1)) fun a a' => c ^ 4 * ((if a = a' then τ a else 0) + 1) := by
  have hl' : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hl
  obtain ⟨w, pos, square⟩ : ∃ w : Ω → ℝ, (∀ a, 0 < w a) ∧ ∀ a, w a ^ 2 = c ^ 2 * l * τ a :=
    ⟨fun a => √(c ^ 2 * l * τ a), fun a => by have := hτ a; positivity, fun a => sq_sqrt (by have := hτ a; positivity)⟩
  have short (x) : ∑ a, (z x a / w a) ^ 2 ≤ 1 :=
    calc _ ≤ ∑ a, 1 / τ a / l := sum_le_sum fun a _ => by
          have := hτ a
          grw [div_pow, square, ← sq_abs, hz]
          exact le_of_eq (by field_simp)
      _ ≤ 1 := by rwa [← sum_div, div_le_one (by positivity)]
  let u (x : X) (b : Option Ω) : ℝ := b.elim (√(1 - ∑ a, (z x a / w a) ^ 2)) fun a => z x a / w a
  let e (a : Ω) : Option Ω → ℝ := Pi.single (some a) (w a)
  have unit (x) : u x ⬝ᵥ u x = 1 := by
    simp only [dotProduct, Fintype.sum_option, u, Option.elim, ← sq, sq_sqrt (sub_nonneg.2 (short x)), sub_add_cancel]
  have reads (a x) : e a ⬝ᵥ u x = z x a := (single_dotProduct _ _ _).trans (mul_div_cancel₀ _ (pos a).ne')
  have gram (a a') : e a ⬝ᵥ e a' = c ^ 2 * l * if a = a' then τ a else 0 := by
    simp only [e, single_dotProduct, Pi.single_apply, Option.some_inj]
    split_ifs with same
    · rw [← same, ← sq, square]
    · rw [mul_zero, mul_zero]
  have acts (a b x) : vecMulVec (e a) (e b) *ᵥ u x = z x b • e a := by
    rw [vecMulVec_mulVec, reads, op_smul_eq_smul]
  obtain ⟨U, _, O, size, mean, overlap⟩ :=
    Reader.exists_copies ⟨u, fun a b => vecMulVec (e a) (e b), unit, fun _ _ => transpose_vecMulVec _ _⟩ l
  simp only [Reader.mean, Reader.overlap, acts, dotProduct_smul, smul_dotProduct, dotProduct_comm (u _) (e _), reads,
    gram, smul_eq_mul] at mean overlap
  refine ⟨U, _, ⟨O.state, fun a b => (l : ℝ)⁻¹ • O.op a b, O.unit, fun a b => by rw [transpose_smul, O.transpose]⟩,
    by simpa using size, fun x a b => ?_, fun x a b a' b' => ?_⟩
  all_goals
    simp only [Reader.mean, Reader.overlap, smul_mulVec, dotProduct_smul, smul_dotProduct, mean, overlap, smul_eq_mul]
  · field_simp
  · have nonneg : 0 ≤ if a = a' then τ a else 0 := by have := hτ a; positivity
    generalize (if a = a' then τ a else 0) = t at nonneg
    have most : |((l : ℝ) - 1) / l| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_one (by positivity)]
      linarith
    calc _ = |z x b * z x b' * c ^ 2 * t + (l - 1) / l * (z x a * z x b * z x a' * z x b')| := by congr 1; field_simp
      _ ≤ c * c * c ^ 2 * t + 1 * (c * c * c * c) := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_of_nonneg nonneg, abs_of_nonneg (sq_nonneg c)]
        gcongr <;> exact hz _ _
      _ = _ := by ring

/-- The logarithm of the dimension of `3 l` copies of a state of dimension `3 l n`. -/
def readCost (l n : ℝ) : ℝ := 3 * l * log (3 * l * n)

/-- With about `l` copies we can read `l τ` variables at overlap `τ`, as well as the constant `1` at constant overlap.
Each `α` stands for the variable `f α` if it is `used`, and for the constant if it is not. -/
theorem readable_ite {z : X → Ω → ℝ} {c τ l n : ℝ} (hc : 1 ≤ c) (hz : ∀ x a, |z x a| ≤ c) (hτ : 1 ≤ τ) (hτn : τ ≤ n)
    (hl : 1 ≤ l) (enough : card Ω ≤ l * τ) (used : P → Prop) [DecidablePred used] (f : ∀ α, used α → Ω) :
    Readable (fun x α => if h : used α then z x (f α h) else 1) (readCost l n)
      fun α α' => 2 * c ^ 4 * if ∃ h h', f α h = f α' h' then τ else 1 := by
  have copies : ∑ a : Option Ω, 1 / a.elim 1 (fun _ => τ) ≤ ⌈2 * l⌉₊ := by
    have : card Ω / τ ≤ l := (div_le_iff₀ (by positivity)).2 enough
    calc _ = 1 + card Ω / τ := by simp [Fintype.sum_option, div_eq_mul_inv]
      _ ≤ _ := le_trans (by linarith) (Nat.le_ceil _)
  refine ((readable_variables (z := fun x (a : Option Ω) => a.elim 1 (z x)) (one_pos.trans_le hc)
    (by rintro x (_ | a) <;> simp [hc, hz]) (by rintro (_ | a) <;> simp only [Option.elim] <;> positivity)
    (Nat.ceil_pos.2 (by positivity)) copies).comp fun α => if h : used α then some (f α h) else none).mono
    (fun x α => by split_ifs <;> rfl) ?_ fun α α' => ?_
  · have one : (1 : ℝ) ≤ card (Option Ω) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine mul_le_mul (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * l by positivity)])
      (log_le_log (by positivity) ?_) (log_nonneg one) (by positivity)
    simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]
    nlinarith
  · rw [mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h : used α <;> by_cases h' : used α' <;> simp [h, h', one_add_one_eq_two]
    split_ifs <;> linarith

end ThreeQueryLCC.Correctors
