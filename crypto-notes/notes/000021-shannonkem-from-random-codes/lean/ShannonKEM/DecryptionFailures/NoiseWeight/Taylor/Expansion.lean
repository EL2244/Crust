import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.FiniteDifferences
/-! This file expands the distribution of the weight of the noise around the case in which the
secret vectors of the key have disjoint supports. Its main result, `expand`, expresses the remainder
`ρ` of order `m` through a term from the disjoint case and the remainders of orders `m + 1` and
`m + 2`. It also shows that the remainder of order 0 is `T!` times the sum of a function of the
noise weight over all vectors of weight `T` (`words`), and that `g` gives the finite differences in
the disjoint case (`d_q`). -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open Classical Counting Basic NoiseLaw
variable {κ ι : Type} [Fintype κ] [Fintype ι] {l n t v : ℕ} {V : List (Fin l)} {σ : Fin l → Bit} (c : κ → Fin l → Bit) (φ f h : (Fin l → Bit) → ℚ)
/-- `Y c f` is the sum, over all positions `x`, of `f` shifted by `c x`, which indicates the vectors
that have a one in position `x`. `A` is the same sum for vectors with disjoint supports, and `E` is
`Y` minus `A`. -/
def Y (σ : Fin l → Bit) : ℚ := ∑ x, sh (c x) f σ
/-- The sum over one more error for disjoint vectors: it flips no noise bit in `n - t l` positions,
and each single bit in `t` positions. -/
def A (n t : ℕ) (f : (Fin l → Bit) → ℚ) (σ : Fin l → Bit) : ℚ := (n - t * l) * f σ + t * Y unit f σ
/-- The correction for the overlaps of the key. -/
def E (n t : ℕ) (f : (Fin l → Bit) → ℚ) (σ : Fin l → Bit) : ℚ := Y c f σ - A n t f σ
theorem Y_add : Y c (fun σ => f σ + h σ) σ = Y c f σ + Y c h σ := Finset.sum_add_distrib
theorem Y_sub : Y c (fun σ => f σ - h σ) σ = Y c f σ - Y c h σ := Finset.sum_sub_distrib ..
theorem Y_mul (a : ℚ) : Y c (fun σ => a * f σ) σ = a * Y c f σ := (Finset.mul_sum .univ _ _).symm
/-- Two errors can be added in either order. -/
theorem Y_comm (c' : ι → Fin l → Bit) : Y c (Y c' f) σ = Y c' (Y c f) σ := Finset.sum_comm.trans (Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y =>
  congrArg f (funext fun i => (by decide : ∀ x y z : Bit, x + y + z = x + z + y) _ _ _))
/-- `sol` is the solution of the recurrence in the weight of the vector, with initial value `a` and
source term `s`. -/
def sol {X : Type} (n : ℕ) (T : (X → ℚ) → X → ℚ) (a : X → ℚ) (s : ℕ → X → ℚ) : ℕ → X → ℚ
  | 0 => a
  | i + 1 => fun σ => T (sol n T a s i) σ + s i σ - i * (n - i + 1) * sol n T a s (i - 1) σ
/-- The recurrence has only one solution. -/
theorem uniq {X : Type} {T a s} {x : ℕ → X → ℚ} (h0 : ∀ σ, x 0 σ = a σ) (h : ∀ i σ, x (i + 1) σ = T (x i) σ + s i σ - i * (n - i + 1) * x (i - 1) σ) : ∀ i, sol n T a s i = x i
  | 0 => by rw [sol]; exact (funext h0).symm
  | i + 1 => by rw [sol, uniq h0 h i, uniq h0 h (i - 1)]; exact (funext (h i)).symm
variable (n t)
/-- The solution for disjoint vectors: `i!` times the sum over the sender's vectors of weight `i`. -/
def q : ℕ → (Fin l → Bit) → ℚ := sol n (A n t) φ fun _ _ => 0
/-- The terms from the disjoint case: `am (m + 1) i` is `i.choose m` times the solution for the
weight `i - m`, and `am 0` is zero. -/
def am : ℕ → ℕ → (Fin l → Bit) → ℚ
  | 0, _, _ => 0
  | m + 1, i, σ => Nat.choose i m * q n t φ (i - m) σ
/-- `ρ n t c φ m i` collects the terms of order `m` and higher in the expansion, for vectors of
weight `i`. -/
def ρ (m : ℕ) : ℕ → (Fin l → Bit) → ℚ := sol n (Y c) (am n t φ (m + 1) 0) (am n t φ m)
/-- The recurrence for these terms. -/
theorem am_step (m T : ℕ) : am n t φ (m + 1) (T + 1) σ =
    A n t (am n t φ (m + 1) T) σ + am n t φ m T σ - m * (m + 1) * am n t φ (m + 2) T σ - T * (n - T + 1) * am n t φ (m + 1) (T - 1) σ := by
  have e1 : am n t φ (m + 1) (T + 1) σ = Nat.choose T m * q n t φ (T + 1 - m) σ + am n t φ m T σ := by
    cases m <;> simp only [am, Nat.choose, Nat.choose_zero_right, Rat.add_zero, Rat.natCast_add, Nat.add_sub_add_right]
    keep; lin
  have e2 : A n t (am n t φ (m + 1) T) σ = Nat.choose T m * A n t (q n t φ (T - m)) σ := by
    rw [A, A, show Y unit (am n t φ (m + 1) T) σ = _ from Y_mul ..]; simp only [am]; keep; lin
  have e3 := cast_choose_succ T m
  have e4 : T * (Nat.choose (T - 1) m : ℚ) = Nat.choose T (m + 1) * (m + 1) := by
    cases T with
    | zero => simp [Nat.choose]
    | succ T => have := cast_choose_succ T m; rw [Nat.choose, Rat.natCast_add, Nat.cast_succ, Nat.add_sub_cancel]; keep this; lin
  rw [e1, e2, am, am, show T - 1 - m = T - m - 1 by omega, Nat.sub_succ']
  by_cases z : m ≤ T
  · rw [show T + 1 - m = T - m + 1 by omega, show q n t φ (T - m + 1) σ = A n t (q n t φ (T - m)) σ + 0 - (T - m : ℕ) * (n - (T - m : ℕ) + 1) * q n t φ (T - m - 1) σ by rw [q, sol], Nat.cast_sub z]
    generalize q n t φ (T - m - 1) σ = x; generalize A n t _ σ = y; keep e3 e4; lin
  · rw [Nat.choose_eq_zero_of_lt (n := T) (k := m) (by omega), Nat.choose_eq_zero_of_lt (n := T) (k := _) (by omega), Nat.choose_eq_zero_of_lt (n := _) (k := m) (by omega), Rat.natCast_ofNat]; keep; lin
/-- The expansion. A remainder is a term from the disjoint case, plus the correction of the next
remainder, plus a multiple of the one after it. -/
theorem expand (m : ℕ) : ∀ T, ρ n t c φ m T = fun σ => am n t φ (m + 1) T σ + E c n t (ρ n t c φ (m + 1) T) σ + m * (m + 1) * ρ n t c φ (m + 2) T σ := by
  refine uniq (fun σ => ?_) fun T σ => ?_
  · have this (k) : ρ n t c φ (k + 1) 0 = fun σ => 0 * q n t φ (0 - (k + 1)) σ := by rw [ρ, sol]; rfl
    simp only [this, E, A, Y_mul]; keep; lin
  · have this (k) : ρ n t c φ k (T + 1) = fun σ => Y c (ρ n t c φ k T) σ + am n t φ k T σ - T * (n - T + 1) * ρ n t c φ k (T - 1) σ := by rw [ρ, sol]
    simp only [this, am_step, E, A, Y_add, Y_sub, Y_mul, Y_comm c _ unit]; keep; lin
/-- The remainders of order above the weight are zero, so the expansion ends. -/
theorem vanish (m : ℕ) : ∀ T, T ≤ m → ρ n t c φ (m + 1) T = fun σ => 0 * φ σ
  | 0, _ => by rw [ρ, sol]; exact funext fun σ => (Rat.zero_mul _).trans (Rat.zero_mul _).symm
  | T + 1, z => by
    have a := vanish m T (by omega)
    have b := vanish m (T - 1) (by omega)
    rw [ρ] at a b ⊢
    rw [sol, a, b]
    exact funext fun σ => by rw [Y_mul, am, Nat.choose_eq_zero_of_lt (n := T) (k := m) z, Rat.natCast_ofNat]; keep; lin
/-- The remainder of order 0 is what we want to bound: `T!` times the sum over all vectors of weight
`T`. -/
theorem words (u : Table (Fin l) κ) (φ : ℕ → ℚ) : ∀ T, ρ (Nat.card κ) t (fun x i => u i x) (fun σ => φ (NoiseLaw.wt σ)) 0 T = fun σ => T.factorial * S T (val u φ σ) := by
  refine uniq (fun σ => ?_) fun T σ => ?_
  · rw [S_zero, am, q, sol, val, show (fun i => σ i + u i ⬝ᵥ (fun _ => 0)) = σ from funext fun i => by rw [dot_zero fun _ => rfl, add_zero]]; rfl
  · have id : Y (fun x i => u i x) (fun σ => S T (val u φ σ)) σ = (T + 1) * S (T + 1) (val u φ σ) + S T fun h => ∑ x, ind (h x = 1) * val u φ σ (tog h x) :=
      sum_flips u φ σ T
    rw [Y_mul, id, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, am]
    cases T with
    | zero => rw [S_zero, Fintype.sum_eq_zero _ fun x => by rw [ind_neg (show (0 : Bit) ≠ 1 by decide), Rat.zero_mul], Rat.natCast_ofNat]; keep; lin
    | succ T => rw [S_down, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
theorem cn_mem (V : List (Fin l)) (h : V.Nodup) : (cn fun i => i ∈ V) = V.length :=
  Nat.card_eq_of_equiv_fin (h.getEquiv V).symm
/-- The differences of the indicator of the weight `v`, at the point `c`, are signed binomial
coefficients. -/
theorem d_pt : ∀ (V : List (Fin l)) (c : Fin l → Bit), V.Nodup → (∀ i, i ∈ V → c i = 0) →
    d V (sh c fun σ => ind (NoiseLaw.wt σ = v)) = if NoiseLaw.wt c ≤ v then (-1 : ℚ) ^ (V.length + v + NoiseLaw.wt c) * Nat.choose V.length (v - NoiseLaw.wt c) else 0
  | [], c, _, _ => by
    rw [d, sh, show pl (fun _ => 0) c = c from funext fun _ => zero_add _, List.length_nil]
    by_cases z : NoiseLaw.wt c = v
    · rw [ind_pos z, z, ite_eq_left (Nat.le_refl _), Nat.zero_add, pow_add, ← mul_pow, show (-1 * -1 : ℚ) = 1 by decide +kernel, one_pow, Nat.sub_self, Rat.one_mul]; rfl
    · rw [ind_neg z]; split
      · rw [Nat.choose_eq_zero_of_lt (n := _) (k := _) (by omega)]; exact (Rat.mul_zero _).symm
      · rfl
  | α :: V, c, h, m => by
    have ⟨a, b⟩ := List.nodup_cons.1 h
    rw [d, sh_sh, d_pt V c b fun i z => m i (.tail _ z), d_pt V _ b fun i z => by rw [pl, m i (.tail _ z), unit, ite_eq_right fun (y : i = α) => a (y ▸ z)]; rfl,
      wt_grow (m α (.head _)), List.length_cons, show V.length + 1 + v + NoiseLaw.wt c = V.length + v + NoiseLaw.wt c + 1 by omega, ← Nat.add_assoc, pow_succ]
    generalize (-1 : ℚ) ^ (V.length + v + NoiseLaw.wt c) = x
    by_cases z : NoiseLaw.wt c + 1 ≤ v
    · rw [ite_eq_left z, ite_eq_left (by omega), ite_eq_left (by omega), show v - NoiseLaw.wt c = v - (NoiseLaw.wt c + 1) + 1 by omega, Nat.choose, Rat.natCast_add]; keep; lin
    · rw [ite_eq_right z, show v - NoiseLaw.wt c = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]; keep; split <;> lin
/-- For disjoint vectors a difference depends only on the number of its coordinates, and `g`
computes it. -/
theorem d_q : ∀ i (V : List (Fin l)), V.Nodup → d V (q n t (fun σ => ind (NoiseLaw.wt σ = v)) i) = g n l t v i V.length
  | 0, V, h => by
    have := d_pt (v := v) V (fun _ => 0) h fun _ _ => rfl
    rw [sh_zero fun _ => rfl, show NoiseLaw.wt (fun _ : Fin l => 0) = 0 from Rat.natCast_inj.1 ((cn_eq _).trans (Fintype.sum_eq_zero _ fun _ => ind_neg (show (0 : Bit) ≠ 1 by decide))), ite_eq_left (Nat.zero_le _)] at this
    rw [q, sol, g]; exact this
  | i + 1, V, h => by
    have a := d_q i
    have b := d_q (i - 1) V h
    rw [q] at a b ⊢
    rw [sol, g]
    generalize sol _ _ _ _ i = x at a ⊢
    have e (α) : d V (sh (unit α) x) = g n l t v i V.length + g n l t v i (V.length + 1) - (2 * g n l t v i V.length + g n l t v i (V.length + 1)) * ind (α ∈ V) := by
      by_cases z : α ∈ V
      · rw [d_in _ _ z, ind_pos z, a V h]; keep; lin
      · have := a _ (List.nodup_cons.2 ⟨z, h⟩)
        rw [d, a V h, List.length_cons] at this
        rw [ind_neg z]; keep this; lin
    simp only [A, Y, Rat.add_zero, d_sub, d_add, d_mul, d_sum, e, a V h, b, Finset.sum_sub_distrib, sum_const_eq_mul_card, ← Finset.mul_sum, ← cn_eq, cn_mem V h, Nat.card_fin]
    keep; lin
end ShannonKEM.Slots.Taylor
