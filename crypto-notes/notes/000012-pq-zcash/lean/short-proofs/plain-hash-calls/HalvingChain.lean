import FrobeniusHalving
/-! Halving the Frobenius sum for one table, all 2m rounds (m = 6): sound round by round, and complete. -/
open Finset Polynomial
namespace HashRowRounds
variable {F : Type} [Field F] [CharP F 2] {ρ : F →+* F}

/-- A round: messages a, b, then the coin y. -/
abbrev Rd (F : Type) := ℕ → (F → F → F → Prop) → Prop
/-- whatever is sent, p holds off at most d coins -/
def cheat : Rd F := fun d p => ∀ a b, ∃ B : Finset F, B.card ≤ d ∧ ∀ y ∉ B, p a b y
/-- some message makes p hold for every coin -/
def honest : Rd F := fun _ p => ∃ a b, ∀ y, p a b y

def cons (y : F) (ℓ : ℕ → F) : ℕ → F
  | 0 => y
  | e + 1 => ℓ e
/-- m sum rounds; K reads the last value and the coins -/
def sums (G : Rd F) : ℕ → F → (F → (ℕ → F) → Prop) → Prop
  | 0, c, K => K c fun _ => 0
  | m + 1, c, K => G 2 fun h0 h2 y => sums G m (h0 + y * (c + h2) + y ^ 2 * h2) fun c' ℓ => K c' (cons y ℓ)
/-- the steps h = 2^(k-1), …, 1 -/
def halves (G : Rd F) (v : F) : ℕ → F → (F → (ℕ → F) → Prop) → Prop
  | 0, c, K => K c fun _ => 0
  | k + 1, c, K => G 1 fun e _ y => halves G v k (c + v * (e + y * e ^ 2 ^ 2 ^ k)) fun c' l => K c' (Function.update l k y)

def fold (y : F) (n : ℕ → F) (j : ℕ) : F := n (2 * j) + y * (n (2 * j) + n (2 * j + 1))

omit [CharP F 2] in
lemma pairs (M : ℕ) (f : ℕ → F) : ∑ k ∈ range (2 * M), f k = ∑ j ∈ range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

lemma fold_id (M : ℕ) (n s : ℕ → F) : ∃ a0 a2 : F, ∀ y, ∑ j ∈ range M, fold y n j * fold y s j =
    a0 + y * (∑ k ∈ range (2 * M), n k * s k + a2) + y ^ 2 * a2 := by
  refine ⟨∑ j ∈ range M, n (2 * j) * s (2 * j),
    ∑ j ∈ range M, (n (2 * j) + n (2 * j + 1)) * (s (2 * j) + s (2 * j + 1)), fun y => ?_⟩
  rw [pairs, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [fold]
  linear_combination (-y * n (2 * j + 1) * s (2 * j + 1)) * h2

omit [CharP F 2] in
lemma fold_eq (y : F) (ℓ n : ℕ → F) (m : ℕ) : ∑ k ∈ range (2 ^ (m + 1)), eqw (cons y ℓ) (m + 1) k * n k =
    ∑ j ∈ range (2 ^ m), eqw ℓ m j * fold y n j := by
  rw [pow_succ', pairs]
  refine sum_congr rfl fun j _ => ?_
  have e0 : eqw (cons y ℓ) (m + 1) (2 * j) = eqw ℓ m j * (1 + y) := by
    simp [eqw, prod_range_succ', cons, Nat.testBit_succ]
  have e1 : eqw (cons y ℓ) (m + 1) (2 * j + 1) = eqw ℓ m j * y := by
    have : (2 * j + 1) / 2 = j := by omega
    simp [eqw, prod_range_succ', cons, Nat.testBit_succ, this]
  rw [e0, e1, fold]; ring

omit [CharP F 2] in
lemma off_poly {D : F[X]} (hD : D ≠ 0) {d : ℕ} (hd : D.natDegree ≤ d) :
    ∃ B : Finset F, B.card ≤ d ∧ ∀ y ∉ B, D.eval y ≠ 0 := by
  classical
  exact ⟨D.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' D).trans hd),
    fun y hy h => hy (Multiset.mem_toFinset.mpr ((mem_roots hD).mpr h))⟩

omit [CharP F 2] in
lemma last_congr {l l' : ℕ → F} (k : ℕ) (h : ∀ j < k, l j = l' j) (z : ℕ → F) : last l k z = last l' k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [last, last, h k (by omega), ih fun j hj => h j (by omega)]

/-- what the chain uses of (cheat, ≠) and of (honest, =) -/
structure Keeps (ρ : F →+* F) (G : Rd F) (R : F → F → Prop) : Prop where
  mono : ∀ {d p q}, G d p → (∀ a b y, p a b y → q a b y) → G d q
  sum : ∀ {c T Λ : F} (a0 a2 : F), R c (T + Λ) →
    G 2 fun h0 h2 y => R (h0 + y * (c + h2) + y ^ 2 * h2) (a0 + y * (T + a2) + y ^ 2 * a2 + y * Λ)
  half : ∀ {v Λ c : F} {h z}, R c (v * S ρ (2 * h) z + Λ) →
    G 1 fun e _ y => R (c + v * (e + y * e ^ 2 ^ h)) (v * S ρ h (half y h z) + Λ)

lemma keeps_cheat (hρ : ∀ x, ρ x ^ 2 = x) : Keeps ρ cheat (· ≠ ·) where
  mono h g a b := (h a b).imp fun _ hB => ⟨hB.1, fun y hy => g _ _ _ (hB.2 y hy)⟩
  sum {c T Λ} a0 a2 hc h0 h2 := by
    have hD : (C (h0 - a0) + C (c - (T + Λ) + (h2 - a2)) * X + C (h2 - a2) * X ^ 2 : F[X]) ≠ 0 := fun h => by
      have e2 := congrArg (coeff · 2) h
      have e1 := congrArg (coeff · 1) h
      simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_zero] at e1 e2
      norm_num at e1 e2
      exact hc (by linear_combination e1 - e2)
    obtain ⟨B, hB, h⟩ := off_poly hD (d := 2) (by compute_degree)
    refine ⟨B, hB, fun y hy e => h y hy ?_⟩
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linear_combination e
  half {v Λ c h z} hc e _ := by
    have s := round hρ v Λ c e h z hc
    exact ⟨s.finite.toFinset, card_le_one.mpr fun a ha b hb =>
      s (s.finite.mem_toFinset.mp ha) (s.finite.mem_toFinset.mp hb), fun y hy e => hy (s.finite.mem_toFinset.mpr e)⟩

lemma keeps_honest (hρ : ∀ x, ρ x ^ 2 = x) : Keeps ρ honest (· = ·) where
  mono := fun ⟨a, b, h⟩ g => ⟨a, b, fun y => g _ _ _ (h y)⟩
  sum a0 a2 hc := ⟨a0, a2, fun y => by rw [hc]; ring⟩
  half {v Λ c h z} hc := ⟨eps ρ h z, 0, fun y => by beta_reduce; rw [hc, ← halving hρ]; ring⟩

variable {G : Rd F} {R : F → F → Prop}
lemma sums_chain (H : Keeps ρ G R) (m : ℕ) : ∀ (n s : ℕ → F) (Λ c : F) (K : F → (ℕ → F) → Prop),
    R c (∑ k ∈ range (2 ^ m), n k * s k + Λ) →
    (∀ c' ℓ, R c' ((∑ k ∈ range (2 ^ m), eqw ℓ m k * n k) * (∑ k ∈ range (2 ^ m), eqw ℓ m k * s k) +
      (∏ e ∈ range m, ℓ e) * Λ) → K c' ℓ) → sums G m c K := by
  induction m with
  | zero => intro n s Λ c K hc hK; exact hK _ _ (by simpa [eqw] using hc)
  | succ m ih =>
    intro n s Λ c K hc hK
    obtain ⟨a0, a2, e⟩ := fold_id (2 ^ m) n s
    rw [pow_succ'] at hc
    refine H.mono (H.sum a0 a2 hc) fun h0 h2 y h => ih (fold y n) (fold y s) (y * Λ) _ _ (by rwa [e]) fun c' ℓ h' => hK _ _ ?_
    rwa [fold_eq, fold_eq, prod_range_succ', mul_assoc (∏ e ∈ range m, _)]

omit [CharP F 2] in
lemma halves_chain (H : Keeps ρ G R) (v Λ : F) (k : ℕ) : ∀ (z : ℕ → F) (c : F) (K : F → (ℕ → F) → Prop),
    R c (v * S ρ (2 ^ k) z + Λ) → (∀ c' l, R c' (v * last l k z + Λ) → K c' l) → halves G v k c K := by
  induction k with
  | zero => intro z c K hc hK; exact hK _ _ (by simpa [S_one, last] using hc)
  | succ k ih =>
    intro z c K hc hK
    rw [pow_succ'] at hc
    refine H.mono (H.half hc) fun e _ y h => ih _ _ _ h fun c' l h' => hK _ _ ?_
    rwa [last, Function.update_self, last_congr (l' := l) k fun j hj => Function.update_of_ne hj.ne _ _]

variable {ι : Type} (P : Finset ι) (t : ι → F) (β : ι → ℕ → F) (m : ℕ) (x : F) (Hi : ℕ → ℕ → F) (ν : ℕ → F) (Λ : F)
/-- The true v_1: the first claim with the weights H⁻¹ eq(ℓ, ·) -/
def v1 (ℓ : ℕ → F) : F := ∑ i ∈ range (2 ^ m), ν i * ∑ k ∈ range (2 ^ m), Hi i k * eqw ℓ m k
/-- the new weight v_1 Σ Λ_n A_n t^(2^n) -/
def wt (ℓ l : ℕ → F) (p : ι) : F := v1 m Hi ν ℓ *
  ∑ n ∈ range (2 ^ m), Lam l m n * (∏ e ∈ range m, (1 + ℓ e ^ 2 ^ n * (1 + x ^ 2 ^ e))) * t p ^ 2 ^ n
/-- The step from the value c, ending in R(last value, ⟨𝖶, W⟩ + Πℓ Λ), W_p = Σ β_(p,i) x^i -/
def stepR (G : Rd F) (R : F → F → Prop) (c : F) : Prop :=
  sums G m c fun c₁ ℓ => halves G (v1 m Hi ν ℓ) m c₁ fun c₂ l =>
    R c₂ (∑ p ∈ P, wt t m x Hi ν ℓ l p * ∑ i ∈ range (2 ^ m), β p i * x ^ i + (∏ e ∈ range m, ℓ e) * Λ)
/-- x lies in GF(2^N), N = 2^m, and Hi inverts H = (Tr x^(j+k)) -/
def Dual : Prop := x ^ 2 ^ 2 ^ m = x ∧
  ∀ i < 2 ^ m, ∀ j < 2 ^ m, ∑ k ∈ range (2 ^ m), Hi i k * tr (2 ^ m) (x ^ (j + k)) = if i = j then 1 else 0

lemma chain (hρ : ∀ x, ρ x ^ 2 = x) (H : Keeps ρ G R) (hβ : ∀ p i, β p i = 0 ∨ β p i = 1) (hD : Dual m x Hi) (c : F)
    (hc : R c (∑ i ∈ range (2 ^ m), ν i * ∑ p ∈ P, t p * β p i + Λ)) : stepR P t β m x Hi ν Λ G R c := by
  have hW : ∀ p ∈ P, (∑ i ∈ range (2 ^ m), β p i * x ^ i) ^ 2 ^ 2 ^ m = ∑ i ∈ range (2 ^ m), β p i * x ^ i := by
    intro p _
    rw [sum_pow_char_pow]
    exact sum_congr rfl fun i _ => by rw [mul_pow, bit_pow (hβ p i), pow_right_comm, hD.1]
  refine sums_chain H m (fun k => ∑ i ∈ range (2 ^ m), ν i * Hi i k)
    (fun k => ∑ j ∈ range (2 ^ m), tr (2 ^ m) (x ^ (j + k)) * ∑ p ∈ P, t p * β p j) Λ c _ ?_ fun c₁ ℓ h => ?_
  · convert hc using 2
    generalize (fun j => ∑ p ∈ P, t p * β p j) = s' at *
    simp only [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, sum_eq_single_of_mem i hi fun j hj hne => ?_]
    · have := hD.2 i (mem_range.mp hi) i (mem_range.mp hi)
      rw [if_pos rfl] at this
      rw [← mul_one (ν i * _), ← this, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    · have := hD.2 i (mem_range.mp hi) j (mem_range.mp hj)
      rw [if_neg hne.symm] at this
      rw [← mul_zero (ν i * ∑ p ∈ P, t p * β p j), ← this, mul_sum]
      exact sum_congr rfl fun k _ => by ring
  · have e : ∑ k ∈ range (2 ^ m), eqw ℓ m k * ∑ i ∈ range (2 ^ m), ν i * Hi i k = v1 m Hi ν ℓ := by
      simp only [v1, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    simp only [hankel P t β hβ] at h
    rw [e, dual_sum P t _ hρ hD.1 hW] at h
    refine halves_chain H _ _ m _ _ _ h fun c₂ l h' => ?_
    convert h' using 2
    generalize (fun p => ∑ i ∈ range (2 ^ m), β p i * x ^ i) = W at *
    simp only [last_eq, wt, mul_assoc, ← mul_sum]
    congr 1
    simp only [sum_mul, mul_sum _ _ (Lam l m _), mul_sum P]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun p _ => by ring

/-- Soundness for one table: m rounds of degree 2, m of degree 1. -/
theorem table_sound [Finite F] (hβ : ∀ p i, β p i = 0 ∨ β p i = 1) (hD : Dual m x Hi) (c : F)
    (hc : c ≠ ∑ i ∈ range (2 ^ m), ν i * ∑ p ∈ P, t p * β p i + Λ) : stepR P t β m x Hi ν Λ cheat (· ≠ ·) c := by
  obtain ⟨ρ, hρ⟩ := root_exists (F := F)
  exact chain P t β m x Hi ν Λ hρ (keeps_cheat hρ) hβ hD c hc

theorem table_complete [Finite F] (hβ : ∀ p i, β p i = 0 ∨ β p i = 1) (hD : Dual m x Hi) :
    stepR P t β m x Hi ν Λ honest (· = ·) (∑ i ∈ range (2 ^ m), ν i * ∑ p ∈ P, t p * β p i + Λ) := by
  obtain ⟨ρ, hρ⟩ := root_exists (F := F)
  exact chain P t β m x Hi ν Λ hρ (keeps_honest hρ) hβ hD _ rfl
end HashRowRounds
