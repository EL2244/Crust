import AnyHardCode.Calculus.Sizes.Logic
import AnyHardCode.Exponential.Parameters
import Shared.Cryptography.OneWay.Losses
import Shared.LinearAlgebra.Estimates

/-! # The first message

Alice draws `Õ(σ)` independent layouts and sends them. If one layout is good with probability 1 / polylog, then one of these
is good except with probability `2^(-3σ)`. -/

noncomputable section
namespace AnyHardCode.Exponential
open Complexity

/-- If `t` successes are expected in independent trials, there are none with probability at most `2^(-t)`. -/
theorem pr_none_le {X ι : Type} [Fintype ι] {μ : Law X} {good : X → Prop} {p : ℝ} {t : ℕ} (likely : p ≤ μ.pr good)
    (many : t ≤ Fintype.card ι * p) : ((μ.iid ι).pr fun x => ∀ i, ¬good (x i)) ≤ 1 / 2 ^ t := by
  grw [μ.pr_iid_forall fun x => ¬good x, Law.pr_not, Real.one_sub_pow_le_exp_neg_mul (μ.pr_le_one _)]
  exact Cryptography.exp_neg_le_one_div_two_pow (by grw [many, likely])

/-- The common input: a code, and the numbers `l` and `σ`. -/
abbrev Input (F : Type) : Type := (Σ n, Mat F n) × ℕ × ℕ

namespace Input

section
variable {F : Type} [Fintype F] (ℓ : ℕ) (a : Input F)

/-- The length. -/
abbrev n : ℕ := a.1.1

/-- The error is to be `2^(-l)`. -/
def l : ℕ := min a.2.1 a.n

/-- Advantages down to `2^(-σ)` are to be covered. -/
def σ : ℕ := min a.2.2 a.n

/-- The number of binary digits of `σ`. -/
def logσ : ℕ := Nat.log 2 a.σ + 1

/-- About half the logarithm of the length. -/
abbrev logH : ℕ := halfLog (Fintype.card F) a.n

/-- The number of layouts, for domains of `ℓ` columns. There are none if the code is too short for the cells. -/
def layouts : ℕ := if cells a.logH ≤ a.n then 3 * rarity a.logH ^ (13 * ℓ + 27) * a.σ else 0

theorem long_enough {ℓ : ℕ} {a : Input F} (i : Fin (a.layouts ℓ)) : cells a.logH ≤ a.n ∧ NeZero a.n := by
  have pos := i.pos
  unfold layouts at pos
  split_ifs at pos with room
  exacts [⟨room, .of_pos ((Nat.pos_of_mul_pos_left pos).trans_le (min_le_right _ _))⟩, by omega]

end

variable {F : Type} [Field F] [Fintype F] (ℓ : ℕ) (a : Input F)

/-- The code. -/
abbrev code : Code F a.n := LinearCode.ofGenerator a.1.2

/-- What Alice draws first. -/
abbrev Choice : Type := Tuple fun _ : Fin (a.layouts ℓ) => Layout F a.n (cells a.logH)

/-- Independent random layouts. -/
def setup : Law (a.Choice ℓ) :=
  (Law.pi fun i => haveI := (long_enough i).2; Layout.random F a.n (cells a.logH) ℓ (rarity a.logH)).map fun L => ⟨L⟩

/-- One of them is likely to be good. -/
theorem pr_no_good_layout [NeZero a.n] (room : cells a.logH ≤ a.n) {good : Layout F a.n (cells a.logH) → Prop}
    (likely : 1 / (rarity a.logH : ℝ) ^ (13 * ℓ + 27) ≤ (Layout.random F a.n (cells a.logH) ℓ (rarity a.logH)).pr good) :
    ((a.setup ℓ).pr fun L => ∀ i, ¬good (L.get i)) ≤ 1 / 2 ^ (3 * a.σ) := by
  refine pr_none_le (ι := Fin (a.layouts ℓ)) likely (le_of_eq ?_)
  have : (rarity a.logH : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  rw [Fintype.card_fin, layouts, ite_eq_left room]
  push_cast
  field_simp

/-! ## Its length -/

theorem logσ_le : a.logσ ≤ 2 * a.logH := by
  have := Nat.log_mono_right (b := 2)
    ((min_le_right a.2.2 _).trans (Nat.le_mul_of_pos_right a.n (Fintype.card_pos (α := F))))
  simp only [logσ, σ, logH, halfLog]
  omega

omit [Field F] in
theorem few_layouts : Soft logH (layouts (F := F) ℓ) logσ :=
  ((Soft.const 3).mul' (k := logσ) ⟨2 * (13 * ℓ + 27), fun _ => le_rfl⟩).of_le fun a => by
    unfold layouts
    split_ifs
    · rw [rarity, ← pow_mul, mul_assoc]
      gcongr
      exacts [by omega, (Nat.lt_pow_succ_log_self one_lt_two _).le]
    · exact Nat.zero_le _

variable [Coded F]

theorem short_choice : Soft logH (fun a : Input F => width (a.Choice ℓ)) fun a => a.logσ + 13 * a.logH := by
  obtain ⟨c, short⟩ := Layout.codeLength_le F
  have length := ((soft_length F).use fun p : Σ a : Input F, Fin (a.layouts ℓ) => p.1.n).add (.const' 1)
  refine .tuple (D := fun (a : Input F) _ => Layout F a.n (cells a.logH)) (.fin (few_layouts ℓ)) ?_
  exact ((Soft.const c).mul' (length.mul (length.mul length)) fun _ => by unfold logH; omega).of_le fun p =>
    width_le fun L => (short _ _ (long_enough p.2).1 L).trans_eq (by ring)

/-! ## Polynomial time -/

omit [Field F] in
theorem ptime_layouts : PTime enc fun a : Input F => a.layouts ℓ := by by_parts

theorem bounded_choice : Bounded enc (Choice (F := F) ℓ) := by by_parts

theorem papprox_setup : PApprox enc (setup (F := F) ℓ) :=
  have (p : Σ a : Input F, Fin (a.layouts ℓ)) := (long_enough p.2).2
  .map (.pi (.fin (ptime_layouts ℓ)) (Layout.papprox_random (.const F) (by by_parts) (by by_parts) (by by_parts)))
    (by by_parts)

omit [Field F] in
/-- A polynomial in the length of the input is a polynomial in `n`, as long as `l` and `σ` are at most `n`. -/
theorem polynomial_in_length {s : Input F → ℕ} (h : PBound enc s) :
    ∃ C, ∀ n x, ∀ l ≤ n, ∀ σ ≤ n, s (⟨n, x⟩, l, σ) ≤ (2 * n + 2) ^ C := by
  have input : PTime (ext enc fun n => Mat F n × Fin (n + 1) × Fin (n + 1))
    fun p => ((⟨p.1, p.2.1⟩, p.2.2.1.1, p.2.2.2.1) : Input F) := by by_parts
  obtain ⟨b, ⟨C, bound⟩, le⟩ := (h.pull _ input).exists_forall_le (by by_parts)
  exact ⟨C, fun n x l hl σ hσ =>
    (le ⟨n, x, ⟨l, by omega⟩, σ, by omega⟩).trans (by simpa [size_enc_nat] using bound n)⟩

end Input

end AnyHardCode.Exponential
