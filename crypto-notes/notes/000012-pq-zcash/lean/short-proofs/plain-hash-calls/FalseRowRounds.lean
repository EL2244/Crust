import JoinedFrontRounds
import TwoSumsPerWord
/-! Across all the steps: a false row keeps the claim false in every round, except at as many coins as the round's degree. -/
open Finset Polynomial
namespace HashRowRounds
variable {F : Type} [Field F]

lemma ext_split (n a : ℕ) : ∀ r f : ℕ → F,
    ext r (n + a) f = ext (fun e => r (e + a)) n fun hi => ext r a fun lo => f (2 ^ a * hi + lo) := by
  induction a with
  | zero => intro r f; simp [ext, eqw]
  | succ a ih =>
    intro r f
    have hr : r = cons (r 0) fun e => r (e + 1) := by ext e; cases e <;> rfl
    have st : ∀ m f, ext r (m + 1) f = ext (fun e => r (e + 1)) m (fold (r 0) f) := fun m f => by
      conv_lhs => rw [hr]
      exact fold_eq _ _ _ _
    rw [← add_assoc, st, ih]
    congr 1; ext hi
    rw [st]
    congr 1; ext lo
    simp only [fold]
    ring_nf

lemma merge_coef (n : ℕ) : ∀ d : ℕ → F, ∃ a : ℕ → F, (∀ ρ, ext (fun e => ρ ^ 2 ^ e) n d = ∑ i ∈ range (2 ^ n), a i * ρ ^ i) ∧
    ((∀ i < 2 ^ n, a i = 0) → ∀ k < 2 ^ n, d k = 0) := by
  induction n with
  | zero => exact fun d => ⟨d, fun ρ => by simp [ext, eqw], id⟩
  | succ n ih =>
    intro d
    obtain ⟨a, ha, ha'⟩ := ih d
    obtain ⟨b, hb, hb'⟩ := ih fun k => d (2 ^ n + k)
    refine ⟨fun i => if i < 2 ^ n then a i else a (i - 2 ^ n) + b (i - 2 ^ n), fun ρ => ?_, fun h k hk => ?_⟩
    · rw [add_comm n 1, ext_split, add_comm 1 n, pow_succ, mul_two, sum_range_add,
        sum_congr rfl fun i hi => by beta_reduce; rw [if_pos (mem_range.mp hi)]]
      conv_lhs => rw [ext]
      simp only [pow_one, sum_range_succ, sum_range_zero, mul_zero, mul_one, zero_add, ha, hb]
      simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left, pow_add, add_mul,
        sum_add_distrib, mul_left_comm _ (ρ ^ 2 ^ n), ← mul_sum]
      simp [eqw]; ring
    · rw [pow_succ] at h hk
      have h1 : ∀ i < 2 ^ n, a i = 0 := fun i hi => by simpa [hi] using h i (by omega)
      have h2 : ∀ i < 2 ^ n, b i = 0 := fun i hi => by simpa [h1 i hi] using h (2 ^ n + i) (by omega)
      rcases Nat.lt_or_ge k (2 ^ n) with g | g
      · exact ha' h1 k g
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le g
        exact hb' h2 j (by omega)

/-- the merge of the first step on three lanes -/
lemma merge (n : ℕ) (d0 d1 d2 : ℕ → F) (h : ∃ k < 2 ^ n, ¬ (d0 k = 0 ∧ d1 k = 0 ∧ d2 k = 0)) : Off (3 * 2 ^ n) fun ρ =>
    ext (fun e => ρ ^ 2 ^ e) n (fun k => d0 k + ρ ^ 2 ^ n * d1 k + (ρ ^ 2 ^ n) ^ 2 * d2 k) ≠ 0 := by
  obtain ⟨a, ha, ha'⟩ := merge_coef n d0
  obtain ⟨b, hb, hb'⟩ := merge_coef n d1
  obtain ⟨c, hc, hc'⟩ := merge_coef n d2
  obtain ⟨k, hk, hk'⟩ := h
  generalize hN : 2 ^ n = N at *
  obtain ⟨B, hB, g⟩ := off_sum (N + (N + N)) (fun i => if i < N then a i else if i - N < N then b (i - N) else
    if i - N - N < N then c (i - N - N) else 0) fun z => hk' ⟨ha' (fun i hi => by simpa [hi] using z i (by omega)) k hk,
      hb' (fun i hi => by simpa [hi] using z (N + i) (by omega)) k hk,
      hc' (fun i hi => by simpa [hi] using z (N + (N + i)) (by omega)) k hk⟩
  refine ⟨B, by omega, fun ρ hρ e => g ρ hρ ?_⟩
  have e0 : ext (fun e => ρ ^ 2 ^ e) n d0 + ρ ^ N * ext (fun e => ρ ^ 2 ^ e) n d1 +
      (ρ ^ N) ^ 2 * ext (fun e => ρ ^ 2 ^ e) n d2 = 0 := by
    rw [← e]
    simp only [ext, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ha, hb, hc, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib] at e0
  rw [sum_range_succ, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib, if_neg (by omega),
    if_neg (by omega), if_neg (by omega), zero_mul, add_zero]
  refine Eq.trans (sum_congr rfl fun i hi => ?_) e0
  have hi := mem_range.mp hi
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left, hi, if_true]
  ring

section
/-- the coins r of the first step -/
def coins (x ρ : F) (e : ℕ) : F := if e < 6 then x ^ 2 ^ e / (1 + x ^ 2 ^ e) else ρ ^ 2 ^ (e - 6)

variable [CharP F 2] [Algebra (ZMod 2) F] (x : F) (D : Finset F) (n : ℕ) (v : Fin 8 → ℕ → F[X]) (c : Fin 3 → ℕ → F[X]) (π : Fin 8 → F)
/-- n = b + 2; index 64 hi + j, hi = (g, u); v = (a_0, b_0, a_1, b_1, a_2, b_2, p_0, q_0), c l = c_l.
At the skip point ω and at hi the tables of lane 0 hold the bits A, B, C, P, Q. -/
def Holds (ω : F) (hi : ℕ) (A B C' P Q : Bits) : Prop := P 0 = 0 ∧ P 64 = 0 ∧
  ∀ j < 64, (v 0 (64 * hi + j)).eval ω = algebraMap _ F (A j) ∧ (v 1 (64 * hi + j)).eval ω = algebraMap _ F (B j) ∧
    (c 0 (64 * hi + j)).eval ω = algebraMap _ F (C' j) ∧ (v 6 (64 * hi + j)).eval ω = algebraMap _ F (P j) ∧
    (v 7 (64 * hi + j)).eval ω = algebraMap _ F (Q j)
noncomputable def cL (η : F) (k : ℕ) : F[X] := c 0 k + C η * c 1 k + C (η ^ 2) * c 2 k
/-- the four later steps after the coin ρ, with and without the third of them -/
def after (G : Rm F) (R : F → F → Prop) (ρ : F) : Prop :=
  front D (ρ ^ 2 ^ n) (1 + x⁻¹) (n + 6) (coins x ρ) v (cL c (ρ ^ 2 ^ n)) π G R ∧
    front0 D (ρ ^ 2 ^ n) (1 + x⁻¹) (n + 6) (coins x ρ) v (cL c (ρ ^ 2 ^ n)) G R
def pack (f : ℕ → F) (hi : ℕ) : F := ∑ j ∈ range 64, x ^ j * f (64 * hi + j)
def lane0 (ω : F) (k : ℕ) : F :=
  (v 0 k).eval ω * (v 1 k).eval ω + (c 0 k).eval ω + ((v 1 k).eval ω + (1 + x⁻¹)) * (v 6 k).eval ω * (v 7 k).eval ω
def lane1 (ω : F) (k : ℕ) : F := (v 2 k).eval ω * (v 3 k).eval ω + (c 1 k).eval ω
def lane2 (ω : F) (k : ℕ) : F := (v 4 k).eval ω * (v 5 k).eval ω + (c 2 k).eval ω

variable {x D v c} (hl : LinearIndependent (ZMod 2) fun j : Fin 64 => x ^ (j : ℕ))
include hl
lemma hstar_split : ∃ k ≠ 0, ∀ ρ η ω, hstar η (1 + x⁻¹) (n + 6) (coins x ρ) v (cL c η) ω = k * ext (fun e => ρ ^ 2 ^ e) n
    fun hi => pack x (lane0 x v c ω) hi + η * pack x (lane1 v c ω) hi + η ^ 2 * pack x (lane2 v c ω) hi := by
  have x1 : x ≠ 1 := fun h => by simpa using hl.injective (a₁ := ⟨0, by norm_num⟩) (a₂ := ⟨1, by norm_num⟩) (by simp [h])
  obtain ⟨k, k0, hk⟩ := fixed_coins x1 6
  refine ⟨k, k0, fun ρ η ω => ?_⟩
  rw [hstar, ext_split, ext, ext, mul_sum]
  refine sum_congr rfl fun hi _ => ?_
  rw [mul_left_comm]
  congr 1
  simp only [pack, ext, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have : eqw (coins x ρ) 6 j = k * x ^ j := by
    rw [← hk j (mem_range.mp hj)]
    exact prod_congr rfl fun e he => by rw [coins, if_pos (mem_range.mp he)]
  simp only [this, prods, cL, lane0, lane1, lane2, eval_add, eval_mul, eval_C, show 2 ^ 6 = 64 from rfl]
  ring

omit [CharP F 2] in
lemma pack0 {ω : F} {hi : ℕ} {A B C' P Q : Bits} (h : Holds v c ω hi A B C' P Q) :
    pack x (lane0 x v c ω) hi = 0 ↔ ∀ j < 64, row A B C' P Q j = 0 := by
  rw [← shift_iff (by simpa using hl.ne_zero ⟨1, by norm_num⟩) hl A B C' P Q h.1 h.2.1, pack, sum_congr rfl fun j hj => ?_]
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.2.2 j (mem_range.mp hj)
  simp only [lane, lane0, a1, a2, a3, a4, a5]

variable (hD : D.card = 64) (hv : ∀ i k, (v i k).natDegree ≤ 63) (hc : ∀ i k, (c i k).natDegree ≤ 63)
include hc
omit [CharP F 2] [Algebra (ZMod 2) F] hl in
lemma cL_deg (η : F) (k : ℕ) : (cL c η k).natDegree ≤ 63 :=
  natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hc _ _) ((natDegree_C_mul_le _ _).trans (hc _ _)))
    ((natDegree_C_mul_le _ _).trans (hc _ _))

include hD hv
/-- For a false bit row or a false packed row of lanes 1, 2, the claim stays false through rounds of degrees 3·2^n, 189, 3 (n + 6 times, and in the third later step), 10. -/
theorem falseRowBound {ω : F} (hω : ω ∈ D) {hi : ℕ} (hhi : hi < 2 ^ n) {A B C' P Q : Bits} (h : Holds v c ω hi A B C' P Q)
    (hE : ¬ ((∀ j < 64, row A B C' P Q j = 0) ∧ pack x (lane1 v c ω) hi = 0 ∧ pack x (lane2 v c ω) hi = 0)) :
    Off (3 * 2 ^ n) (after x D n v c π cheat' (· ≠ ·)) := by
  obtain ⟨k, k0, e⟩ := hstar_split (v := v) (c := c) n hl
  obtain ⟨S, hS, g⟩ := merge n (pack x (lane0 x v c ω)) (pack x (lane1 v c ω)) (pack x (lane2 v c ω)) ⟨hi, hhi, by rwa [pack0 hl h]⟩
  exact ⟨S, hS, fun ρ hρ => front_sound _ _ _ _ _ _ _ _ hD hv (cL_deg hc _) ⟨ω, hω, e _ _ _ ▸ mul_ne_zero k0 (g ρ hρ)⟩⟩

theorem false_row_rounds_complete (h : ∀ ω ∈ D, ∀ hi < 2 ^ n, (∃ A B C' P Q, Holds v c ω hi A B C' P Q ∧ ∀ j < 64, row A B C' P Q j = 0) ∧
    pack x (lane1 v c ω) hi = 0 ∧ pack x (lane2 v c ω) hi = 0) (ρ : F) : after x D n v c π honest' (· = ·) ρ := by
  obtain ⟨k, -, e⟩ := hstar_split (v := v) (c := c) n hl
  refine front_complete _ _ _ _ _ _ _ _ hD hv (cL_deg hc _) fun ω hω => ?_
  rw [e, ext, sum_eq_zero fun hi hhi => ?_, mul_zero]
  obtain ⟨⟨A, B, C', P, Q, a, b⟩, h1, h2⟩ := h ω hω hi (mem_range.mp hhi)
  simp [(pack0 hl a).mpr b, h1, h2]
end

theorem indep_192 : ∃ x : GaloisField 2 192, LinearIndependent (ZMod 2) fun j : Fin 64 => x ^ (j : ℕ) := by
  obtain ⟨x, -, h⟩ := word_field
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 64) (L := GaloisField 2 192)
    (by rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)
  exact ⟨f x, by simpa [Function.comp_def] using h.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.toRingHom.injective)⟩
end HashRowRounds
