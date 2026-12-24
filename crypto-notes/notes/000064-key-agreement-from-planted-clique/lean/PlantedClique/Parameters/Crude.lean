import PlantedClique.Parameters
import PlantedClique.Signs.Noise

/-!
# Crude bounds by powers of m

The error terms are polynomials in quantities that are at most fixed powers of `m`, and `m` exceeds every constant that
we meet. The tactic `crude` proves an inequality such as `300 * (3 * m ^ 4) ^ 2 / √K + m ^ 205 * tiny ≤ 1 / m ^ 60` by
adding up the exponents on both sides. It knows one rule for each operation and each parameter. In an upper bound it
counts `n`, `ν` and `s` as `m`, a dimension as m², and `tiny` as m⁻¹⁰⁰⁰⁰.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset

variable (L : Params) {c c' k t : ℕ} {e e' : ℤ} {x y : ℝ} {I J : Type} [Fintype I]

/-- The bound |x| ≤ c mᵉ. -/
structure AtMost (c : ℕ) (e : ℤ) (x : ℝ) : Prop where
  le : |x| ≤ c * (L.m : ℝ) ^ e

/-- The bound mᵉ ≤ x. -/
structure AtLeast (e : ℤ) (x : ℝ) : Prop where
  le : (L.m : ℝ) ^ e ≤ x

variable {L}

/-! ## Lower bounds -/

namespace AtLeast

theorem pos (h : L.AtLeast e x) : 0 < x := lt_of_lt_of_le (by positivity) h.le

theorem m_pow : L.AtLeast k ((L.m : ℝ) ^ k) := ⟨(zpow_natCast _ _).le⟩
theorem one_div_m : L.AtLeast (-1) (1 / L.m) := ⟨by simp⟩
theorem one_div_pow : L.AtLeast (-k) (1 / (L.m : ℝ) ^ k) := ⟨by simp⟩

theorem one_div_K'_pow : L.AtLeast (-(2000 * k : ℕ)) (1 / (L.K' : ℝ) ^ k) := by
  rw [Params.K', Nat.cast_pow, ← pow_mul]; exact one_div_pow

theorem m : L.AtLeast 1 L.m := ⟨by simp⟩
theorem one : L.AtLeast 0 1 := ⟨by simp⟩
theorem ofNat [k.AtLeastTwo] : L.AtLeast 0 (OfNat.ofNat k) := ⟨(zpow_zero _).trans_le Nat.one_le_ofNat⟩
theorem K : L.AtLeast 200 L.K := by rw [Params.K, Nat.cast_pow]; exact m_pow (k := 200)
theorem K' : L.AtLeast (2000 : ℕ) L.K' := by rw [Params.K', Nat.cast_pow]; exact m_pow
theorem sqrt_K : L.AtLeast 100 √L.K := L.sqrt_K ▸ m_pow (k := 100)
theorem sqrt_K' : L.AtLeast 1000 √L.K' := L.sqrt_K' ▸ m_pow (k := 1000)

theorem natCast {N : ℕ} (pos : 0 < N) : L.AtLeast 0 N := ⟨(zpow_zero _).trans_le (Nat.one_le_cast.2 pos)⟩

theorem ν : L.AtLeast 0 L.ν := natCast L.ν_pos
theorem s : L.AtLeast 0 L.s := natCast L.s_pos
theorem dim : L.AtLeast 0 (L.n ^ t : ℕ) := natCast (by positivity)
theorem sqrt_dim : L.AtLeast 0 √(L.n ^ t : ℕ) := ⟨by simpa only [zpow_zero, Real.one_le_sqrt] using dim.le⟩

theorem mul (hx : L.AtLeast e x) (hy : L.AtLeast e' y) : L.AtLeast (e + e') (x * y) :=
  ⟨by rw [zpow_add₀ (by positivity)]; exact mul_le_mul hx.le hy.le (by positivity) hx.pos.le⟩

theorem pow (hx : L.AtLeast e x) : L.AtLeast (e * k) (x ^ k) := ⟨by grw [zpow_mul, zpow_natCast, hx.le]⟩

end AtLeast

/-! ## Upper bounds -/

namespace AtMost

theorem mono (h : L.AtMost c e x) (le : e ≤ e') : L.AtMost c e' x :=
  ⟨by grw [h.le, zpow_le_zpow_right₀ L.one_le_m le]⟩

/-- One more factor `m` absorbs the constant. -/
theorem le_of_atLeast (hx : L.AtMost c e x) (hy : L.AtLeast e' y) (room : c ≤ 10 ^ 10 ∧ e < e') : x ≤ y := by
  calc x ≤ c * (L.m : ℝ) ^ (e' - 1) := le_of_abs_le (hx.mono (by omega)).le
    _ ≤ L.m * (L.m : ℝ) ^ (e' - 1) := by grw [room.1, L.le_ℓ, L.ℓ_le_m]
    _ ≤ y := by grw [← zpow_one_add₀ (by positivity), add_sub_cancel, hy.le]

theorem of_abs_le (le : |x| ≤ y) (h : L.AtMost c e y) : L.AtMost c e x := ⟨le.trans ((le_abs_self y).trans h.le)⟩

theorem abs (h : L.AtMost c e x) : L.AtMost c e |x| := ⟨(abs_abs x).trans_le h.le⟩

theorem neg (h : L.AtMost c e x) : L.AtMost c e (-x) := ⟨(abs_neg x).trans_le h.le⟩

theorem add (hx : L.AtMost c e x) (hy : L.AtMost c' e' y) : L.AtMost (c + c') (max e e') (x + y) := ⟨by
  rw [Nat.cast_add, add_mul]
  exact (abs_add_le x y).trans (add_le_add (hx.mono (le_max_left e e')).le (hy.mono (le_max_right e e')).le)⟩

theorem sub (hx : L.AtMost c e x) (hy : L.AtMost c' e' y) : L.AtMost (c + c') (max e e') (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem mul (hx : L.AtMost c e x) (hy : L.AtMost c' e' y) : L.AtMost (c * c') (e + e') (x * y) :=
  ⟨by grw [abs_mul, hx.le, hy.le, zpow_add₀ (by positivity), Nat.cast_mul, mul_mul_mul_comm]⟩

theorem inv (hy : L.AtLeast e y) : L.AtMost 1 (-e) y⁻¹ := ⟨by
  rw [abs_of_pos (inv_pos.2 hy.pos), Nat.cast_one, one_mul, zpow_neg]
  exact inv_anti₀ (by positivity) hy.le⟩

theorem div (hx : L.AtMost c e x) (hy : L.AtLeast e' y) : L.AtMost c (e - e') (x / y) := by
  simpa only [div_eq_mul_inv, mul_one, sub_eq_add_neg] using hx.mul (inv hy)

theorem pow (hx : L.AtMost c e x) : L.AtMost (c ^ k) (e * k) (x ^ k) :=
  ⟨by grw [abs_pow, hx.le, mul_pow, zpow_mul, zpow_natCast, Nat.cast_pow]⟩

theorem sum {f : I → ℝ} (few : L.AtMost c e (Fintype.card I)) (each : ∀ i, L.AtMost c' e' (f i)) :
    L.AtMost (c * c') (e + e') (∑ i, f i) := by
  refine of_abs_le ?_ (few.mul (y := c' * (L.m : ℝ) ^ e') ⟨(abs_of_nonneg (by positivity)).le⟩)
  grw [abs_sum_le_sum_abs, sum_le_sum fun i _ => (each i).le, sum_const, nsmul_eq_mul, card_univ]

theorem dotProduct {u w : I → ℝ} (h : L.AtMost c e (∑ i, u i * w i)) : L.AtMost c e (u ⬝ᵥ w) := h

theorem ex {Ω : Type} {μ : Law Ω} {f : Ω → ℝ} (each : ∀ ω, L.AtMost c e (f ω)) : L.AtMost c e (μ.ex f) :=
  ⟨μ.abs_ex_le_const fun ω => (each ω).le⟩

theorem natCast {N : ℕ} (h : N ≤ L.m ^ k) : L.AtMost 1 k N :=
  ⟨by rw [Nat.abs_cast, Nat.cast_one, one_mul, zpow_natCast]; exact_mod_cast h⟩

theorem of_le_m {N : ℕ} (h : N ≤ L.m) : L.AtMost 1 1 N := natCast (k := 1) (by rwa [pow_one])

theorem ofNat [k.AtLeastTwo] : L.AtMost k 0 (OfNat.ofNat k) := ⟨by rw [zpow_zero, mul_one]; exact (Nat.abs_cast k).le⟩
theorem one : L.AtMost 1 0 1 := ⟨by simp⟩
theorem m : L.AtMost 1 1 L.m := of_le_m le_rfl
theorem n : L.AtMost 1 1 L.n := of_le_m L.n_le_m
theorem ν : L.AtMost 1 1 L.ν := of_le_m (L.ν_le_n.trans L.n_le_m)
theorem ℓ : L.AtMost 1 1 L.ℓ := of_le_m L.ℓ_le_m
theorem p : L.AtMost 1 1 L.p := of_le_m (L.p_le_ℓ.trans L.ℓ_le_m)
theorem s : L.AtMost 1 1 L.s := of_le_m L.s_le_m
theorem K : L.AtMost 1 200 L.K := natCast (k := 200) (by rw [Params.K])
theorem sqrt_K : L.AtMost 1 100 √L.K := L.sqrt_K ▸ m.pow (k := 100)
theorem K' : L.AtMost 1 (2000 : ℕ) L.K' := natCast (by rw [Params.K'])
theorem sqrt_K' : L.AtMost 1 (1000 : ℕ) √L.K' := by rw [L.sqrt_K', ← Nat.cast_pow]; exact natCast le_rfl
theorem dim (ht : t ≤ L.R + 1) : L.AtMost 1 2 (L.n ^ t : ℕ) := natCast (L.n_pow_le ht)

theorem ρ : L.AtMost 1 0 L.ρ := of_abs_le (y := 1) (by
  have large : (1 : ℝ) ≤ L.s * (L.n : ℝ) ^ 6 := by exact_mod_cast Nat.mul_pos L.s_pos (Nat.pow_pos L.n_pos)
  linarith [abs_of_pos L.ρ_pos, L.ρ_mul_s_le, le_mul_of_one_le_right L.ρ_pos.le large]) one

theorem tiny : L.AtMost 1 (-(10000 : ℕ)) L.tiny :=
  of_abs_le (by rw [abs_of_pos L.tiny_pos, ← one_div]; exact L.tiny_le (by have := L.le_p; omega)) (inv .m_pow)

theorem sgn {b : Bool} : L.AtMost 1 0 (sgn b) := of_abs_le (abs_sgn b).le one
theorem clip : L.AtMost 1 0 (clip x) := of_abs_le (abs_clip_le x) one

theorem rowSum {y : J × Fin L.K → Bool} {j : J} : L.AtMost 1 100 (rowSum y j) := of_abs_le (abs_rowSum_le y j) sqrt_K

theorem card_fin {N : ℕ} (h : L.AtMost c e N) : L.AtMost c e (Fintype.card (Fin N)) := by rwa [Fintype.card_fin]

theorem card_prod [Fintype J] (h : L.AtMost c e (Fintype.card I * Fintype.card J)) :
    L.AtMost c e (Fintype.card (I × J)) := by rwa [Fintype.card_prod, Nat.cast_mul]

theorem card_sum [Fintype J] (h : L.AtMost c e (Fintype.card I + Fintype.card J)) :
    L.AtMost c e (Fintype.card (I ⊕ J)) := by rwa [Fintype.card_sum, Nat.cast_add]

end AtMost

/-! ## The tactic -/

/-- Bounds one operation or one parameter. -/
macro "crude_step" : tactic => `(tactic| with_reducible first
  | (show AtLeast _ _ _); first
    | apply AtLeast.one_div_pow | apply AtLeast.one_div_m | apply AtLeast.m | apply AtLeast.one | apply AtLeast.sqrt_K
    | apply AtLeast.sqrt_K' | apply AtLeast.ν | apply AtLeast.s | apply AtLeast.dim | apply AtLeast.sqrt_dim
    | apply AtLeast.ofNat | apply AtLeast.K | apply AtLeast.K' | apply AtLeast.one_div_K'_pow
    | apply AtLeast.mul | apply AtLeast.pow
  | (show AtMost _ _ _ _); first
    | apply AtMost.add | apply AtMost.sub | apply AtMost.mul | apply AtMost.div | apply AtMost.pow | apply AtMost.abs
    | apply AtMost.neg | apply AtMost.inv | apply AtMost.sum | apply AtMost.dotProduct | apply AtMost.ex
    | apply AtMost.one | apply AtMost.ofNat | apply AtMost.m | apply AtMost.n | apply AtMost.ν | apply AtMost.ℓ
    | apply AtMost.p | apply AtMost.s | apply AtMost.ρ | apply AtMost.K | apply AtMost.sqrt_K | apply AtMost.tiny
    | apply AtMost.K' | apply AtMost.sqrt_K' | apply AtMost.sgn | apply AtMost.clip | apply AtMost.rowSum
    | (apply AtMost.natCast; assumption) | (apply AtMost.dim; omega)
    | apply AtMost.card_fin | apply AtMost.card_prod | apply AtMost.card_sum
  | (show ∀ _, _); intro _)

/-- Proves `x ≤ y` if `x` is below a smaller power of `m` than `y` is above. Facts `|a| ≤ b` about parts of `x` may be
given in brackets. -/
syntax "crude" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| crude) => `(tactic| crude [])
  | `(tactic| crude [$[$facts],*]) => `(tactic| focus (
    apply AtMost.le_of_atLeast (L := ‹Params›)
    repeat' first $[| (with_reducible apply AtMost.of_abs_le; with_reducible apply $facts)]* | crude_step
    decide))

example : 300 * (3 * (L.m : ℝ) ^ 4) ^ 2 / √L.K + L.m ^ 205 * L.tiny ≤ 1 / L.m ^ 60 := by crude

end PlantedClique.Params
