import GameTree
import RingSwitch
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {F : Type} [Field F] [Fintype F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V]

/-- eq-rounds. -/
noncomputable def eqr (L : ℕ) (msg : ℕ → F → V) : ∀ k, Pt F k → V → (Pt F k → V → Game) → Game
  | 0, _, c, K => K () c
  | k + 1, r, c, K => rnd (F × F) (((2 : ℕ) : ℝ) * L) fun m x =>
      eqr L msg k r.2 (c + (r.1 + x) • msg (2 * k) m.1 + (r.1 + x ^ 2) • msg (2 * k + 1) m.2)
        fun s c' => K (x, s) c'

theorem eqr_doomed {Ω J J' : Type} [Fintype J] (Λ : Finset Ω) (L : ℕ) (hL : #Λ ≤ L)
    (ev : Ω → V →ₗ[F] F) (msg : ℕ → F → V) (mu : J → F) :
    ∀ k (r : Pt F k) (a b c : Ω → J → Cube k → F) (lin : Ω → J' → Cube k → F) (v : V)
      (K : Pt F k → V → Game),
    (∀ ω ∈ Λ, ¬ (ev ω v = mle r (fun x => ∑ l, mu l * (a ω l x * b ω l x + c ω l x)) ∧
      ∀ j x, lin ω j x = 0)) →
    (∀ s v', (∀ ω ∈ Λ, ¬ (ev ω v' = ∑ l, mu l * (mle s (a ω l) * mle s (b ω l) + mle s (c ω l)) ∧
      ∀ j, mle s (lin ω j) = 0)) → Doomed (K s v')) →
    Doomed (eqr L msg k r v K)
  | 0, r, a, b, c, lin, v, K, h, hK => hK () v fun ω hω hh => h ω hω (by
      simp only [mle0] at hh ⊢
      exact ⟨hh.1, fun j _ => hh.2 j⟩)
  | k + 1, ⟨r, rr⟩, a, b, c, lin, v, K, h, hK => by
      apply rnd_list Λ L 2 hL (fun m ω x =>
        ev ω (v + (r + x) • msg (2 * k) m.1 + (r + x ^ 2) • msg (2 * k + 1) m.2) =
          mle rr (fun y => ∑ l, mu l * (fold x (a ω l) y * fold x (b ω l) y + fold x (c ω l) y)) ∧
        ∀ j y, fold x (lin ω j) y = 0)
      · intro m ω hω Z hZ
        by_cases hl : ∀ j x, lin ω j x = 0
        · have hne := fun e => h ω hω ⟨e, hl⟩
          let g1 := mle rr fun y => ∑ l, mu l * (a ω l (false, y) * (b ω l (false, y) + b ω l (true, y))
            + b ω l (false, y) * (a ω l (false, y) + a ω l (true, y)) + (c ω l (false, y) + c ω l (true, y)))
          let g2 := mle rr fun y => ∑ l, mu l * ((a ω l (false, y) + a ω l (true, y))
            * (b ω l (false, y) + b ω l (true, y)))
          apply eq_round_sound _ (ev ω (msg (2 * k) m.1) - g1) (ev ω (msg (2 * k + 1) m.2) - g2) r
            (sub_ne_zero.mpr hne)
          intro x hx
          have e := (hZ x hx).1
          simp only [map_add, map_smul, smul_eq_mul] at e
          have e2 : mle rr (fun y => ∑ l, mu l * (fold x (a ω l) y * fold x (b ω l) y + fold x (c ω l) y))
              = mle (k := k + 1) (r, rr) (fun x => ∑ l, mu l * (a ω l x * b ω l x + c ω l x))
                + (r + x) * g1 + (r + x ^ 2) * g2 := by
            rw [mleS]
            simp only [g1, g2, mle, fold, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun y _ => sum_congr rfl fun l _ => ?_
            linear_combination (-(eqw rr y * mu l * r * (2 * a ω l (false, y) * b ω l (false, y)
              + a ω l (false, y) * b ω l (true, y) + a ω l (true, y) * b ω l (false, y)
              + a ω l (true, y) * b ω l (true, y) + c ω l (false, y) + c ω l (true, y)))) * (two0 (F := F))
          linear_combination e + e2
        · push Not at hl
          obtain ⟨j, ⟨bb, y⟩, hj⟩ := hl
          apply quad_roots (lin ω j (false, y)) (lin ω j (false, y) + lin ω j (true, y)) 0
          · rintro ⟨h0, h1, -⟩
            rw [h0, zero_add] at h1
            cases bb
            exacts [hj h0, hj h1]
          · intro x hx
            have := (hZ x hx).2 j y
            simp only [fold] at this
            linear_combination this
      · intro m x hx
        apply eqr_doomed Λ L hL ev msg mu k rr (fun ω l => fold x (a ω l)) (fun ω l => fold x (b ω l))
          (fun ω l => fold x (c ω l)) (fun ω j => fold x (lin ω j)) _ _ hx
        intro s v' h'
        apply hK
        simpa only [mleS] using h'

/-- r_b = rho^(2^b). -/
def kpt : ∀ k, F → Pt F k
  | 0, _ => ()
  | k + 1, ρ => (ρ, kpt k (ρ ^ 2))

open Polynomial in
theorem kron_poly (n : ℕ) : ∀ k (t : Fin (n + 1) → Cube k → F), ∃ p : F[X],
    p.natDegree + 1 ≤ (n + 1) * 2 ^ k ∧
    (∀ ρ, p.eval ρ = ∑ l : Fin (n + 1), (ρ ^ 2 ^ k) ^ (l : ℕ) * mle (kpt k ρ) (t l)) ∧ (p = 0 → ∀ l x, t l x = 0)
  | 0, t => by
      refine ⟨∑ l : Fin (n + 1), monomial l (t l ()), ?_, ?_, ?_⟩
      · have : (∑ l : Fin (n + 1), monomial l (t l ()) : F[X]).natDegree ≤ n :=
          natDegree_sum_le_of_forall_le _ _ fun j _ =>
            le_trans (natDegree_monomial_le _) (Nat.lt_succ_iff.mp j.2)
        omega
      · intro ρ
        rw [eval_finset_sum]
        exact sum_congr rfl fun j _ => by rw [eval_monomial, mle0]; ring
      · intro h0 l x
        have := congrArg (fun q => coeff q l) h0
        simpa [finset_sum_coeff, coeff_monomial, Fin.val_inj] using this
  | k + 1, t => by
      obtain ⟨p0, d0, e0, z0⟩ := kron_poly n k fun l y => t l (false, y)
      obtain ⟨p1, d1, e1, z1⟩ := kron_poly n k fun l y => t l (false, y) + t l (true, y)
      refine ⟨expand F 2 p0 + X * expand F 2 p1, ?_, ?_, ?_⟩
      · have h1 := natDegree_add_le (expand F 2 p0) (X * expand F 2 p1)
        have h2 : (X * expand F 2 p1).natDegree ≤ 1 + p1.natDegree * 2 :=
          le_trans natDegree_mul_le (by rw [natDegree_X, natDegree_expand])
        rw [natDegree_expand] at h1
        rw [pow_succ, ← mul_assoc]
        omega
      · intro ρ
        rw [eval_add, eval_mul, eval_X, expand_eval, expand_eval, e0, e1, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [kpt, mleS, ← pow_mul ρ 2, ← pow_succ']
        simp only [mle, fold, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
      · intro h0
        have h1 : p1 = 0 := by
          ext i
          have := congrArg (fun q => coeff q (2 * i + 1)) h0
          simp only [coeff_add, coeff_X_mul, coeff_expand (show 0 < 2 by norm_num), coeff_zero] at this
          rw [if_neg (by omega), if_pos (by omega), zero_add, Nat.mul_div_cancel_left _ (by norm_num)] at this
          simpa using this
        have h2 : p0 = 0 := by
          rw [h1, map_zero, mul_zero, add_zero] at h0
          exact (expand_eq_zero (by norm_num)).mp h0
        rintro l ⟨b, y⟩
        have a0 := z0 h2 l y
        have a1 := z1 h1 l y
        rw [a0, zero_add] at a1
        cases b
        exacts [a0, a1]

theorem kron_roots (n k : ℕ) (t : Fin (n + 1) → Cube k → F) (ht : ¬ ∀ l x, t l x = 0) (Z : Finset F)
    (hZ : ∀ ρ ∈ Z, ∑ l : Fin (n + 1), (ρ ^ 2 ^ k) ^ (l : ℕ) * mle (kpt k ρ) (t l) = 0) : #Z ≤ (n + 1) * 2 ^ k := by
  obtain ⟨p, d, e, z⟩ := kron_poly n k t
  exact poly_roots p (fun h => ht (z h)) _ (by omega) Z fun x hx => by rw [e, hZ x hx]

/-- Lagrange weight and vanishing polynomial of the skip domain. -/
noncomputable def lag {n} (node : Fin n → F) (i : Fin n) (z : F) : F := (Lagrange.basis univ node i).eval z
noncomputable def van {n} (node : Fin n → F) (z : F) : F := ∏ i, (z - node i)

open Polynomial in
theorem skip_roots {n} (node : Fin (n + 2) → F) (hn : Function.Injective node) {I : Type} [Fintype I]
    (w : I → F) (a b c : Fin (n + 2) → I → F) (Γ : F) (R : Fin (n + 1) → F) (i0 : Fin (n + 2))
    (h : ∑ x, w x * (a i0 x * b i0 x + c i0 x) + Γ ≠ 0) (Z : Finset F)
    (hZ : ∀ z ∈ Z, van node z * ∑ k : Fin (n + 1), z ^ (k : ℕ) * R k = ∑ x, w x * ((∑ i, lag node i z * a i x) *
      (∑ i, lag node i z * b i x) + ∑ i, lag node i z * c i x) + Γ) : #Z ≤ 2 * (n + 1) := by
  let ip : (Fin (n + 2) → F) → F[X] := fun f => ∑ i, Lagrange.basis univ node i * C (f i)
  have dip : ∀ f, (ip f).natDegree ≤ n + 1 := fun f =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => le_trans (natDegree_mul_C_le _ _)
      (by rw [Lagrange.natDegree_basis hn.injOn (mem_univ _)]; simp)
  have eip : ∀ f z, (ip f).eval z = ∑ i, lag node i z * f i := fun f z => by
    simp [ip, eval_finset_sum, lag]
  have nip : ∀ f : Fin (n + 2) → F, ∑ i, lag node i (node i0) * f i = f i0 := fun f => by
    rw [sum_eq_single i0, lag, Lagrange.eval_basis_self hn.injOn (mem_univ _), one_mul]
    · intro j _ hj; rw [lag, Lagrange.eval_basis_of_ne hj (mem_univ _), zero_mul]
    · simp
  let p : F[X] := (∑ x, C (w x) * (ip (a · x) * ip (b · x) + ip (c · x)) + C Γ)
    - Lagrange.nodal univ node * ∑ k : Fin (n + 1), monomial k (R k)
  have ep : ∀ z, p.eval z = (∑ x, w x * ((∑ i, lag node i z * a i x) *
      (∑ i, lag node i z * b i x) + ∑ i, lag node i z * c i x) + Γ)
      - van node z * ∑ k : Fin (n + 1), z ^ (k : ℕ) * R k := fun z => by
    simp only [p, eval_sub, eval_add, eval_mul, eval_finset_sum, eval_C, eip, Lagrange.eval_nodal, van,
      eval_monomial, mul_comm (R _)]
  apply poly_roots p _ _ _ Z fun z hz => by rw [ep, hZ z hz, sub_self]
  · intro h0
    have := ep (node i0)
    rw [h0, eval_zero, van, prod_eq_zero (mem_univ i0) (sub_self _), zero_mul, sub_zero] at this
    simp only [nip (a · _), nip (b · _), nip (c · _)] at this
    exact h this.symm
  · refine le_trans (natDegree_sub_le _ _) (max_le (le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))) ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun x _ => le_trans (natDegree_C_mul_le _ _)
        (le_trans (natDegree_add_le _ _) (max_le (le_trans natDegree_mul_le ?_) ?_))
      · have := dip (a · x); have := dip (b · x); omega
      · have := dip (c · x); omega
    · have : (∑ k : Fin (n + 1), monomial k (R k) : F[X]).natDegree ≤ n :=
        natDegree_sum_le_of_forall_le _ _ fun j _ =>
          le_trans (natDegree_monomial_le _) (Nat.lt_succ_iff.mp j.2)
      refine le_trans natDegree_mul_le ?_
      rw [Lagrange.natDegree_nodal]; simp; omega

def IsBit (w : F) : Prop := w = 0 ∨ w = 1
theorem IsBit.add {a b : F} (ha : IsBit a) (hb : IsBit b) : IsBit (a + b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [.inl (by simp), .inr (by simp), .inr (by simp), .inl (by linear_combination (two0 (F := F)))]
theorem IsBit.mul {a b : F} (ha : IsBit a) (hb : IsBit b) : IsBit (a * b) := by
  rcases ha with rfl | rfl
  exacts [.inl (by simp), by simpa using hb]
theorem IsBit.sum {I : Type} [Fintype I] {f : I → F} (h : ∀ i, IsBit (f i)) : IsBit (∑ i, f i) :=
  sum_induction f IsBit (fun _ _ => IsBit.add) (.inl rfl) fun i _ => h i

/-- F2-independence of a family. -/
def Indep {I : Type} [Fintype I] (β : I → F) : Prop :=
  ∀ e : I → F, (∀ i, IsBit (e i)) → ∑ i, β i * e i = 0 → ∀ i, e i = 0

theorem moore_even {I : Type} [Fintype I] (m : ℕ) (hI : Fintype.card I = 2 * m + 1 + 1) (β : I → F)
    (hβ : Indep β) (γ : ℕ → I → F) (hγ : ∀ j i, γ j i ^ 2 ^ j = β i) (s : I → F)
    (h1 : ∀ j : Fin (m + 1), ∑ i, γ j i * s i = 0)
    (h2 : ∀ j : Fin (m + 1), ∑ i, γ (m + 1 + j) i * s i = 0) : s = 0 := by
  let e := (Fintype.equivFinOfCardEq hI).symm
  have := moore_inj (2 * m + 1) (fun i => β (e i)) ?_ (fun j i => γ j (e i)) (fun j i => hγ _ _)
    (fun i => s (e i)) ?_
  · funext i
    simpa using congrFun this (e.symm i)
  · intro T T' hT
    have key : ∀ T : Finset (Fin (2 * m + 1 + 1)), ∑ i, β i * (if e.symm i ∈ T then 1 else 0) = ∑ i ∈ T, β (e i) := by
      intro T; rw [← e.sum_comp]; simp
    have hb : ∀ (p : Prop) [Decidable p], IsBit (if p then (1 : F) else 0) := by
      intro p _; split_ifs; exacts [.inr rfl, .inl rfl]
    have := hβ (fun i => (if e.symm i ∈ T then 1 else 0) + (if e.symm i ∈ T' then 1 else 0))
      (fun i => (hb _).add (hb _)) (by
        simp only [mul_add, sum_add_distrib, key]
        simp only at hT
        linear_combination hT + (∑ i ∈ T', β (e i)) * (two0 (F := F)))
    ext i
    have := this (e i)
    by_cases a : i ∈ T <;> by_cases b : i ∈ T' <;> simp_all
  · intro j
    rw [e.sum_comp (fun i => γ j i * s i)]
    by_cases hj : (j : ℕ) < m + 1
    · exact h1 ⟨j, hj⟩
    · have := h2 ⟨j - (m + 1), by omega⟩
      rwa [Nat.add_sub_cancel' (not_lt.mp hj)] at this

#print axioms eqr_doomed
#print axioms kron_roots
#print axioms skip_roots
#print axioms moore_even
end LeafProofGame
