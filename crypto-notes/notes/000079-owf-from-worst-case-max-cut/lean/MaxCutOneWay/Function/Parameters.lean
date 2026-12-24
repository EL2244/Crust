import MaxCutOneWay.Function.Pairs
import MaxCutOneWay.Background.Costs

/-! # The parameters of Construction 8.2, and how they grow -/

noncomputable section
namespace MaxCutOneWay.Parameters
open MerklePuzzles Filter

section
variable (P : Parameters)

theorem two_le_q : 2 ≤ P.q := (Fact.out : P.q.Prime).two_le

theorem le_q : P.k.choose 2 * P.B ≤ P.q := le_leastPrime _

theorem q_le : P.q ≤ 2 * (P.k.choose 2 * P.B + 1) := leastPrime_le _

theorem le_pow_κ : 100 * P.b ^ P.k ≤ P.q ^ P.κ := Nat.le_pow_clog P.two_le_q _

theorem pow_κ_lt : P.q ^ P.κ < P.q * (100 * P.b ^ P.k) :=
  Nat.pow_clog_lt_mul P.two_le_q (Nat.mul_pos (by norm_num) (Nat.pow_pos (NeZero.pos _)))

theorem one_le_D : 1 ≤ P.D := by unfold D d; omega

theorem vector_length : P.D - 1 + (P.κ + 1) = P.d := by unfold D d; omega

theorem le_pow_d : 16 * P.a ^ (P.k / 3) ≤ P.q ^ P.d := (Nat.clog_le_iff_le_pow P.two_le_q).1 (le_max_right ..)

theorem le_two_pow_ℓ : 200 * P.m * P.q * P.b ≤ 2 ^ P.ℓ := Nat.le_pow_clog one_lt_two _

/-- The conditions of Construction 8.2 that the proof uses. -/
class Valid : Prop where
  thirds : 3 ∣ P.k
  three_le : 3 ≤ P.k
  a_pos : 0 < P.a
  base : 2 ≤ P.B
  copies_pos : 0 < P.copies

instance [h : P.Valid] : Fact (2 ≤ P.k) := ⟨Nat.le_of_succ_le h.three_le⟩
instance [h : P.Valid] : NeZero P.a := ⟨h.a_pos.ne'⟩
instance [h : P.Valid] : NeZero P.copies := ⟨h.copies_pos.ne'⟩

end

variable [Scale] (P : ℕ → Parameters)

/-- The exponents, in the scale `n`, of the quantities that decide the cost of the reduction. -/
structure Exponents (δ α β ρ θ y : ℝ) : Prop where
  /-- A table has about `n ^ (2 δ)` entries. -/
  vertices : Grows (fun N => (P N).b) δ
  /-- There are about `n ^ (3 α)` pieces. -/
  pieces : Grows (fun N => (P N).a ^ ((P N).k / 3)) α
  /-- A piece has about `n ^ β` cliques. -/
  secrets : Grows (fun N => (P N).b ^ (P N).k) β
  /-- There are about `n ^ ρ` retries. -/
  retries : ∀ c : ℕ, Grows (fun N => (c * logScale N) ^ (P N).k) ρ
  /-- A carry has at most a share `θ` of the bits of a digit. -/
  carries : 0 < θ ∧ ∀ᶠ N in atTop, ((P N).k.choose 2 : ℝ) ≤ ((P N).B : ℝ) ^ θ
  /-- There are enough copies to bring the success of an attacker down to `n ^ (-y)`. -/
  copies : ∀ᶠ N in atTop, (7 / 8 : ℝ) ^ (P N).copies ≤ (scale N : ℝ) ^ (-y)

/-- A part of the whole graph has `a b` vertices. -/
theorem Exponents.part {P : ℕ → Parameters} [valid : ∀ N, (P N).Valid] {δ α β ρ θ y : ℝ} (h : Exponents P δ α β ρ θ y) :
    Grows (fun N => (P N).a * (P N).b) (α + δ) :=
  Grows.mul (hf := h.pieces.of_le fun N => Nat.le_self_pow (by have := (valid N).three_le; omega) _) (hg := h.vertices)

variable [Model]

/-- The model can compute the parameters, three of them are `n ^ o(1)`, and a clique or a piece fits in a word. -/
class Tame : Prop where
  [param_k : Param fun N => (P N).k]
  [param_a : Param fun N => (P N).a]
  [param_b : Param fun N => (P N).b]
  [param_B : Param fun N => (P N).B]
  [param_copies : Param fun N => (P N).copies]
  [small_k : Small fun N => (P N).k]
  [small_B : Small fun N => (P N).B]
  [small_copies : Small fun N => (P N).copies]
  pieces : Poly fun N => (P N).a ^ ((P N).k / 3)
  secrets : Poly fun N => (P N).b ^ (P N).k

attribute [instance] Tame.param_k Tame.param_a Tame.param_b Tame.param_B Tame.param_copies Tame.small_k
  Tame.small_B Tame.small_copies

variable [tame : Tame P]

instance : Param fun N => (P N).q := inferInstanceAs (Param fun N => leastPrime ((P N).k.choose 2 * (P N).B))
instance : Small fun N => (P N).q := inferInstanceAs (Small fun N => leastPrime ((P N).k.choose 2 * (P N).B))

instance : Param fun N => (P N).κ :=
  have := Param.pow tame.secrets
  param_clog fun N => (P N).two_le_q

instance : Small fun N => (P N).κ :=
  small_clog (fun N => (P N).two_le_q) Param.poly ((Poly.infer fun _ => 100).mul tame.secrets)

instance : Param fun N => (P N).d :=
  have := Param.pow tame.pieces
  have : Param fun N => Nat.clog (P N).q (16 * (P N).a ^ ((P N).k / 3)) := param_clog fun N => (P N).two_le_q
  inferInstanceAs (Param fun N => max ((P N).κ + 1) (Nat.clog (P N).q (16 * (P N).a ^ ((P N).k / 3))))

instance : Small fun N => (P N).d :=
  have := small_clog (fun N => (P N).two_le_q) Param.poly ((Poly.infer fun _ => 16).mul tame.pieces)
  inferInstanceAs (Small fun N => max ((P N).κ + 1) (Nat.clog (P N).q (16 * (P N).a ^ ((P N).k / 3))))

instance : Param fun N => (P N).D := inferInstanceAs (Param fun N => (P N).d - (P N).κ)
instance : Small fun N => (P N).D := inferInstanceAs (Small fun N => (P N).d - (P N).κ)

instance : Param fun N => (P N).m :=
  inferInstanceAs (Param fun N => (P N).D * (P N).k.choose 2 * (P N).b ^ 2 * (P N).d + (P N).k)

instance : Param fun N => (P N).ℓ := param_clog (q := fun _ => 2) fun _ => le_rfl
instance : Small fun N => (P N).ℓ := small_clog_two (Param.poly (m := fun N => 200 * (P N).m * (P N).q * (P N).b))

/-- Φ has about as many values as a piece has cliques. -/
theorem grows_values {β : ℝ} (secrets : Grows (fun N => (P N).b ^ (P N).k) β) :
    Grows (fun N => (P N).q ^ ((P N).κ + 1)) β :=
  have := secrets.nonneg
  have bound : Grows (fun N => (P N).q * (100 * (P N).b ^ (P N).k) * (P N).q) β := .infer
  bound.of_le fun N => Nat.mul_le_mul_right _ (P N).pow_κ_lt.le

end MaxCutOneWay.Parameters
