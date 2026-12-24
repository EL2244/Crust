import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-! Zerocheck and trace descent for the interactive oracle proof. -/
open Finset Module

namespace ZerocheckDescent

open Classical in
/-- probability under the uniform distribution -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℚ :=
  ((univ.filter p).card : ℚ) / Fintype.card Ω

lemma Pr_nonneg {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : 0 ≤ Pr p := by
  unfold Pr; positivity

lemma Pr_le_one {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : Pr p ≤ 1 := by
  classical
  unfold Pr
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast card_le_univ _

lemma Pr_mono {Ω : Type*} [Fintype Ω] {p p' : Ω → Prop} (h : ∀ ω, p ω → p' ω) : Pr p ≤ Pr p' := by
  classical
  unfold Pr
  gcongr
  exact h _

lemma Pr_false {Ω : Type*} [Fintype Ω] {p : Ω → Prop} (h : ∀ ω, ¬ p ω) : Pr p = 0 := by
  simp [Pr, h]

lemma Pr_step {A B : Type*} [Fintype A] [Fintype B] (bad : A → Prop) (p : A × B → Prop)
    {δ ε : ℚ} (hε : 0 ≤ ε) (hb : Pr bad ≤ δ) (h : ∀ a, ¬ bad a → Pr (fun b => p (a, b)) ≤ ε) :
    Pr p ≤ δ + ε := by
  classical
  refine le_trans ?_ (add_le_add hb le_rfl)
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [Pr_false (fun ω => isEmptyElim ω.1)]; exact add_nonneg (Pr_nonneg _) hε
  have hA' : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have e1 : Pr p = (∑ a, Pr (fun b => p (a, b))) / Fintype.card A := by
    simp only [Pr, card_filter, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div]
    push_cast
    rw [div_div, mul_comm]
  have e2 : ∑ a, Pr (fun b => p (a, b)) ≤ ∑ a, ((if bad a then 1 else 0) + ε) :=
    sum_le_sum fun a _ => by
      split_ifs with ha
      · exact (Pr_le_one _).trans (by linarith)
      · simpa using h a ha
  rw [e1, div_le_iff₀ hA']
  refine e2.trans (le_of_eq ?_)
  rw [sum_add_distrib, Pr, card_filter]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  push_cast
  field_simp

lemma Pr_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → Prop) :
    Pr p = Pr (fun a => p (e a)) := by
  classical
  unfold Pr
  rw [Fintype.card_congr e, card_filter, card_filter, ← Equiv.sum_comp e]

lemma Pr_cons {A : Type*} [Fintype A] {n : ℕ} (bad : A → Prop) (p : (Fin (n+1) → A) → Prop)
    {δ ε : ℚ} (hε : 0 ≤ ε) (hb : Pr bad ≤ δ)
    (h : ∀ a, ¬ bad a → Pr (fun b : Fin n → A => p (Fin.cons a b)) ≤ ε) : Pr p ≤ δ + ε := by
  rw [Pr_equiv (Fin.consEquiv fun _ => A) p]
  exact Pr_step bad _ hε hb h

variable {K : Type*} [Field K]

/-- a nonzero polynomial of degree ≤ d vanishes with probability ≤ d/|K| -/
lemma Pr_root [Fintype K] (f : Polynomial K) (hf : f ≠ 0) (d : ℕ) (hd : f.natDegree ≤ d) :
    Pr (fun r => f.eval r = 0) ≤ (d : ℚ) / Fintype.card K := by
  classical
  unfold Pr
  gcongr
  by_contra h
  exact hf (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f _
    (fun a ha => (mem_filter.1 ha).2) (hd.trans_lt (not_le.1 h)))

/-- a nonzero linear form vanishes with probability ≤ 1/|K| -/
lemma Pr_orth [Fintype K] {U : Type*} [Fintype U] [DecidableEq U] {w : U → K} (hw : w ≠ 0) :
    Pr (fun β : U → K => ∑ u, β u * w u = 0) ≤ 1 / Fintype.card K := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hi : w i ≠ 0 := hi
  rw [Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i K).symm)]
  rw [← zero_add (1 / (Fintype.card K : ℚ))]
  refine Pr_step (fun _ => False) _ (by positivity) (Pr_false (by simp)).le fun a _ => ?_
  have := Pr_root (Polynomial.C (w i) * Polynomial.X +
    Polynomial.C (∑ u : {u // u ≠ i}, a u * w u)) (fun h => hi (by
      simpa using congrArg (Polynomial.coeff · 1) h)) 1 Polynomial.natDegree_linear_le
  rw [Nat.cast_one] at this
  refine le_trans (Pr_mono fun r hr => ?_) this
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hr
  rw [← hr]
  congr 1
  · simp [mul_comm]
  · refine sum_congr rfl fun u _ => ?_
    simp [u.2]

section Zerocheck
/-- eq(τ,x) -/
def eqw {n : ℕ} (τ : Fin n → K) (x : Fin n → Bool) : K := ∏ i, if x i then τ i else 1 - τ i
/-- multilinear extension, a K-linear functional of the table with public weights eqw r -/
def mle {n : ℕ} (a : (Fin n → Bool) → K) (r : Fin n → K) : K := ∑ x, eqw r x * a x
/-- bind the first variable -/
def fold {n : ℕ} (r : K) (a : (Fin (n+1) → Bool) → K) : (Fin n → Bool) → K :=
  fun x => (1 - r) * a (Fin.cons false x) + r * a (Fin.cons true x)

lemma mle_cons {n : ℕ} (a : (Fin (n+1) → Bool) → K) (t : K) (τ : Fin n → K) :
    mle a (Fin.cons t τ) = mle (fold t a) τ := by
  unfold mle
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Bool), Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [eqw, fold, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  simp; ring

lemma mle_zero (a : (Fin 0 → Bool) → K) (τ : Fin 0 → K) : mle a τ = a default := by
  rw [mle, Fintype.sum_subsingleton _ default]; simp [eqw]

theorem mle_linear {n : ℕ} (r : Fin n → K) :
    IsLinearMap K (fun a : (Fin n → Bool) → K => mle a r) :=
  ⟨fun a b => by simp [mle, mul_add, sum_add_distrib],
   fun c a => by simp [mle, mul_sum, mul_left_comm]⟩

/-- τ round: error n/|K| -/
theorem tau_round [Fintype K] {n : ℕ} (f : (Fin n → Bool) → K) (hf : f ≠ 0) :
    Pr (fun τ => mle f τ = 0) ≤ (n : ℚ) / Fintype.card K := by
  induction n with
  | zero =>
    rw [Pr_false]; · simp
    intro τ h
    rw [mle_zero] at h
    exact hf (funext fun x => by rw [Subsingleton.elim x default]; exact h)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℚ) / Fintype.card K
      = (1 : ℕ) / Fintype.card K + n / Fintype.card K by push_cast; ring]
    refine Pr_cons (fun t => fold t f = 0) _ (by positivity) ?_ fun t ht => by
      simpa only [mle_cons] using ih _ ht
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    refine le_trans (Pr_mono fun r hr => ?_) (Pr_root
      (Polynomial.C (f (Fin.cons true (Fin.tail x)) - f (Fin.cons false (Fin.tail x))) *
        Polynomial.X + Polynomial.C (f (Fin.cons false (Fin.tail x)))) (fun h => hx ?_) 1
        Polynomial.natDegree_linear_le)
    · have := congrFun hr (Fin.tail x)
      simp only [fold, Pi.zero_apply] at this
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination this
    · have h0 := congrArg (Polynomial.eval 0) h
      have h1 := congrArg (Polynomial.eval 1) h
      simp at h0 h1
      rw [← Fin.cons_self_tail x]
      cases x 0
      · exact h0
      · exact h1

/-- the claim sum: Σ_x eq(τ,x) (a b - c)(x) -/
def S {n : ℕ} (τ : Fin n → K) (a b c : (Fin n → Bool) → K) : K := mle (a * b - c) τ

/-- verifier's update: q0 = v - t (q1+q2) is solved from the claim, new claim q(r) -/
def next (t v q1 q2 r : K) : K := (v - t * (q1 + q2)) + q1 * r + q2 * r ^ 2

/-- completeness of one eq-factored round: two elements suffice, for every t -/
theorem round_complete {n : ℕ} (t : K) (τ : Fin n → K) (a b c : (Fin (n+1) → Bool) → K) :
    ∃ q1 q2, ∀ r, S τ (fold r a) (fold r b) (fold r c) =
      next t (S (Fin.cons t τ) a b c) q1 q2 r := by
  refine ⟨∑ x, eqw τ x * (a (Fin.cons false x) * (b (Fin.cons true x) - b (Fin.cons false x))
      + (a (Fin.cons true x) - a (Fin.cons false x)) * b (Fin.cons false x)
      - (c (Fin.cons true x) - c (Fin.cons false x))),
    ∑ x, eqw τ x * ((a (Fin.cons true x) - a (Fin.cons false x)) *
      (b (Fin.cons true x) - b (Fin.cons false x))), fun r => ?_⟩
  rw [S, S, mle_cons]
  simp only [mle, next, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [fold, Pi.sub_apply, Pi.mul_apply]; ring

/-- soundness of one round: error 2/|K| whatever (q1,q2) -/
theorem round_sound [Fintype K] {n : ℕ} (t : K) (τ : Fin n → K) (a b c : (Fin (n+1) → Bool) → K)
    (v : K) (hv : S (Fin.cons t τ) a b c ≠ v) (q1 q2 : K) :
    Pr (fun r => S τ (fold r a) (fold r b) (fold r c) = next t v q1 q2 r)
      ≤ 2 / Fintype.card K := by
  obtain ⟨p1, p2, hp⟩ := round_complete t τ a b c
  generalize S (Fin.cons t τ) a b c = w at *
  refine le_trans (Pr_mono fun r hr => ?_) (Pr_root
    (Polynomial.C (p2 - q2) * Polynomial.X ^ 2 + Polynomial.C (p1 - q1) * Polynomial.X +
      Polynomial.C ((w - t * (p1 + p2)) - (v - t * (q1 + q2)))) (fun h => hv ?_) 2
      Polynomial.natDegree_quadratic_le)
  · rw [hp] at hr
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    unfold next at hr
    linear_combination hr
  · have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_zero] at h0 h1
    linear_combination (1 - t) * h0 + t * h1

/-- adaptive prover: 2 elements per round, then the 2 evaluations -/
inductive Strat (K : Type*) : ℕ → Type _
  | fin (a b : K) : Strat K 0
  | step {n : ℕ} (q1 q2 : K) (k : K → Strat K n) : Strat K (n+1)

/-- the verifier's output: claimed values of (a,b,c) at r; c's is solved from the last claim -/
def run : {n : ℕ} → Strat K n → (Fin n → K) → (Fin n → K) → K → (Fin 3 → K)
  | _, .fin a b, _, _, v => ![a, b, a * b - v]
  | _, .step q1 q2 k, τ, r, v => run (k (r 0)) (Fin.tail τ) (Fin.tail r) (next (τ 0) v q1 q2 (r 0))

theorem sumcheck_sound [Fintype K] {n : ℕ} (P : Strat K n) (τ : Fin n → K)
    (a b c : (Fin n → Bool) → K) (v : K) (hv : S τ a b c ≠ v) :
    Pr (fun r => ![mle a r, mle b r, mle c r] = run P τ r v) ≤ 2 * (n : ℚ) / Fintype.card K := by
  induction P generalizing v with
  | fin a' b' =>
    rw [Pr_false]; · simp
    intro r h
    simp only [run, mle_zero, Matrix.vecCons_inj, and_true] at h
    apply hv
    rw [S, mle_zero, Pi.sub_apply, Pi.mul_apply, h.1, h.2.1, h.2.2]; ring
  | @step n q1 q2 k ih =>
    rw [show (2 * ((n + 1 : ℕ) : ℚ)) / Fintype.card K
      = 2 / Fintype.card K + 2 * n / Fintype.card K by push_cast; ring]
    rw [← Fin.cons_self_tail τ] at hv
    refine Pr_cons _ _ (by positivity) (round_sound _ _ a b c v hv q1 q2) fun r hr => ?_
    simpa only [mle_cons, run, Fin.cons_zero, Fin.tail_cons] using ih r _ _ _ _ _ hr

theorem sumcheck_complete {n : ℕ} (τ : Fin n → K) (a b c : (Fin n → Bool) → K) :
    ∃ P : Strat K n, ∀ r, ![mle a r, mle b r, mle c r] = run P τ r (S τ a b c) := by
  induction n with
  | zero => exact ⟨.fin (a default) (b default), fun r => by simp [run, S, mle_zero]⟩
  | succ n ih =>
    obtain ⟨q1, q2, h⟩ := round_complete (τ 0) (Fin.tail τ) a b c
    choose k hk using fun r => ih (Fin.tail τ) (fold r a) (fold r b) (fold r c)
    refine ⟨.step q1 q2 k, fun r => ?_⟩
    rw [Fin.cons_self_tail] at h
    rw [run, ← h, ← hk, ← mle_cons, ← mle_cons, ← mle_cons, Fin.cons_self_tail]

/-- batching distinct claim vectors: error 1/|K| -/
theorem batch_sound [Fintype K] {U : Type*} [Fintype U] [DecidableEq U] {w y : U → K}
    (h : w ≠ y) : Pr (fun β : U → K => ∑ u, β u * w u = ∑ u, β u * y u) ≤ 1 / Fintype.card K := by
  refine le_trans (Pr_mono fun β hβ => ?_) (Pr_orth (sub_ne_zero.2 h))
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, hβ, sub_self]

/-- **Zerocheck, assembled**: adaptive prover P τ, initial claim 0. -/
theorem zerocheck_sound [Fintype K] {n : ℕ} (a b c : (Fin n → Bool) → K) (h : a * b ≠ c)
    (P : (Fin n → K) → Strat K n) :
    Pr (fun (⟨τ, r, β⟩ : (Fin n → K) × (Fin n → K) × (Fin 3 → K)) =>
      ∑ u, β u * ![mle a r, mle b r, mle c r] u = ∑ u, β u * run (P τ) τ r 0 u)
      ≤ (3 * n + 1 : ℚ) / Fintype.card K := by
  rw [show (3 * n + 1 : ℚ) / Fintype.card K = n / Fintype.card K +
    (2 * n / Fintype.card K + 1 / Fintype.card K) by ring]
  refine Pr_step _ _ (by positivity) (tau_round _ (sub_ne_zero.2 h)) fun τ hτ => ?_
  exact Pr_step _ _ (by positivity) (sumcheck_sound (P τ) τ a b c 0 hτ) fun r hr => batch_sound hr

theorem zerocheck_complete {n : ℕ} (a b c : (Fin n → Bool) → K) (h : a * b = c) :
    ∃ P : (Fin n → K) → Strat K n, ∀ τ r, ![mle a r, mle b r, mle c r] = run (P τ) τ r 0 := by
  choose P hP using fun τ => sumcheck_complete τ a b c
  exact ⟨P, fun τ r => by rw [hP τ r]; simp [S, h, mle]⟩

/-- if the tables are F0-linear in the witness s, the batched claim is K-valued F0-linear in s -/
def finalForm {F0 M : Type*} [Field F0] [Algebra F0 K] [AddCommGroup M] [Module F0 M] {n : ℕ}
    (A B C : M →ₗ[F0] ((Fin n → Bool) → K)) (r : Fin n → K) (β : Fin 3 → K) : M →ₗ[F0] K where
  toFun s := ∑ u, β u * ![mle (A s) r, mle (B s) r, mle (C s) r] u
  map_add' s t := by
    simp [Fin.sum_univ_three, mle, mul_add, sum_add_distrib]; ring
  map_smul' c s := by
    simp [Fin.sum_univ_three, mle, ← smul_sum]
end Zerocheck

section Descent
variable {F F' M U : Type*} [Field F] [Field F'] [Algebra F F'] [Algebra F K]
  [AddCommGroup M] [Module F M] [Module F' M] [IsScalarTower F F' M] [Fintype U]

/-- the verifier's recombination Σ_u Tr(y_u) b_u -/
noncomputable def recomb (b : Basis U F K) : (U → F') →ₗ[F] K where
  toFun y := ∑ u, Algebra.trace F F' (y u) • b u
  map_add' y z := by simp [add_smul, sum_add_distrib]
  map_smul' c y := by simp [smul_sum, mul_smul]

variable [FiniteDimensional F F'] [Algebra.IsSeparable F F']

lemma trace_lift (g : M →ₗ[F] F) : ∃ l : M →ₗ[F'] F', ∀ s, Algebra.trace F F' (l s) = g s := by
  have hn := traceForm_nondegenerate F F'
  let e := (Algebra.traceForm F F').toDual hn
  let φ : M → Module.Dual F F' := fun s =>
    g ∘ₗ ((LinearMap.toSpanSingleton F' M s).restrictScalars F)
  have key : ∀ s t, Algebra.trace F F' (e.symm (φ s) * t) = g (t • s) := fun s t => by
    have := LinearMap.congr_fun (e.apply_symm_apply (φ s)) t
    exact this
  have inj : ∀ y z : F', (∀ t, Algebra.trace F F' (y * t) = Algebra.trace F F' (z * t)) → y = z :=
    fun y z h => e.injective (LinearMap.ext h)
  refine ⟨⟨⟨fun s => e.symm (φ s), fun s s' => inj _ _ fun t => ?_⟩,
    fun c s => inj _ _ fun t => ?_⟩, fun s => ?_⟩
  · rw [add_mul, map_add, key, key, key, smul_add, map_add]
  · simp only [RingHom.id_apply, smul_eq_mul]
    rw [mul_comm c, mul_assoc, key, key, smul_smul, mul_comm]
  · have := key s 1
    rw [mul_one, one_smul] at this; exact this

/-- every K-valued F-linear functional is Σ_u b_u Tr(l_u s) with l_u F'-linear, F'-valued -/
theorem descent_exists (b : Basis U F K) (lam : M →ₗ[F] K) :
    ∃ l : U → M →ₗ[F'] F', ∀ s, lam s = recomb b (fun u => l u s) := by
  choose l hl using fun u => trace_lift (F' := F') ((b.coord u) ∘ₗ lam)
  refine ⟨l, fun s => ?_⟩
  show lam s = ∑ u, Algebra.trace F F' (l u s) • b u
  simp only [hl]
  exact (b.sum_repr (lam s)).symm

/-- the new claim's functional: K-valued and F'-linear -/
def newForm [Algebra F' K] (l : U → M →ₗ[F'] F') (β : U → K) : M →ₗ[F'] K where
  toFun s := ∑ u, β u * algebraMap F' K (l u s)
  map_add' s t := by simp [mul_add, sum_add_distrib]
  map_smul' c s := by simp [Algebra.smul_def, mul_sum, mul_left_comm]

omit [IsScalarTower F F' M] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] in
/-- soundness of one descent step: error 1/|K| whatever the prover's message yy -/
theorem descent_sound [Fintype K] [DecidableEq U] [Algebra F' K] (b : Basis U F K)
    (lam : M →ₗ[F] K) (l : U → M →ₗ[F'] F') (hl : ∀ s, lam s = recomb b (fun u => l u s))
    (s : M) (y : K) (hy : lam s ≠ y) (yy : U → F') (hyy : recomb b yy = y) :
    Pr (fun β : U → K => newForm l β s = ∑ u, β u * algebraMap F' K (yy u))
      ≤ 1 / Fintype.card K := by
  refine batch_sound (w := fun u => algebraMap F' K (l u s)) fun h => hy ?_
  rw [hl, ← hyy]
  congr 1
  exact funext fun u => (algebraMap F' K).injective (congrFun h u)

omit [IsScalarTower F F' M] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] in
theorem descent_complete [Algebra F' K] (b : Basis U F K)
    (lam : M →ₗ[F] K) (l : U → M →ₗ[F'] F') (hl : ∀ s, lam s = recomb b (fun u => l u s)) (s : M) :
    ∃ yy : U → F', recomb b yy = lam s ∧
      ∀ β : U → K, newForm l β s = ∑ u, β u * algebraMap F' K (yy u) :=
  ⟨fun u => l u s, (hl s).symm, fun _ => rfl⟩

/-- at the top of the tower the claim is an inner product <ψ,s> -/
theorem top_inner {R J : Type*} [Fintype R] [Fintype J] (lam : (R → J → K) →ₗ[K] K) :
    ∃ ψ : R → J → K, ∀ s, lam s = ∑ j, ∑ i, ψ i j * s i j := by
  classical
  refine ⟨fun i j => lam (Pi.single i (Pi.single j 1)), fun s => ?_⟩
  have : s = ∑ j, ∑ i, s i j • (Pi.single i (Pi.single j 1) : R → J → K) := by
    funext i j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  simp [mul_comm]

/-- message size: exactly |K|^([F':F]-1) admissible messages for each claimed y -/
theorem card_messages [Finite F] (b : Basis U F K) (y : K) :
    Nat.card {yy : U → F' // recomb b yy = y} = Nat.card K ^ (finrank F F' - 1) := by
  have hs : Function.Surjective (recomb (F' := F') b) := fun z => by
    choose t ht using fun u => Algebra.trace_surjective F F' (b.repr z u)
    refine ⟨t, ?_⟩
    show ∑ u, Algebra.trace F F' (t u) • b u = z
    simp only [ht]; exact b.sum_repr z
  obtain ⟨y0, rfl⟩ := hs y
  have e : {yy : U → F' // recomb b yy = recomb b y0} ≃ LinearMap.ker (recomb (F' := F') b) :=
    (Equiv.subRight y0).subtypeEquiv fun a => by simp [sub_eq_zero]
  have : Module.Finite F K := Module.Finite.of_basis b
  have h := LinearMap.finrank_range_add_finrank_ker (recomb (F' := F') b)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_pi_fintype,
    finrank_eq_card_basis b] at h
  simp only [sum_const, card_univ, smul_eq_mul] at h
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F),
    Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_mul, finrank_eq_card_basis b,
    Nat.mul_sub_one]
  congr 1; omega
end Descent

section Tower
variable (K M : Type) [Field K] [Fintype K] [AddCommGroup M] [Module K M]

/-- An m-round descent protocol from K-valued F-linear claims to K-linear claims on M.
Θ = challenges, St = adaptive prover strategies, form = public output functional,
val = output value (none = verifier rejected). -/
structure Proto (F : Type) [Field F] [Algebra F K] [Module F M] (m : ℕ) where
  Θ : Type
  [fin : Fintype Θ]
  St : Type
  form : (M →ₗ[F] K) → Θ → (M →ₗ[K] K)
  val : K → St → Θ → Option K
  sound : ∀ lam s y, lam s ≠ y → ∀ P,
    Pr (fun θ => val y P θ = some (form lam θ s)) ≤ (m : ℚ) / Fintype.card K
  complete : ∀ lam s, ∃ P, ∀ θ, val (lam s) P θ = some (form lam θ s)

attribute [instance] Proto.fin

/-- empty protocol at the top of the tower -/
def Proto.top : Proto K M K 0 where
  Θ := Unit
  St := Unit
  form lam _ := lam
  val y _ _ := some y
  sound lam s y h P := by
    rw [Pr_false fun θ h' => h (Option.some.inj h').symm]; simp
  complete lam s := ⟨(), fun _ => rfl⟩

variable {K M}
open Classical in
/-- prepend one descent step F ≤ F' -/
noncomputable def Proto.step {F F' U : Type} [Field F] [Field F'] [Algebra F F'] [Algebra F K]
    [Algebra F' K] [Module F M] [Module F' M] [IsScalarTower F F' M] [Fintype U]
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (b : Basis U F K) {m : ℕ}
    (D : Proto K M F' m) : Proto K M F (m + 1) where
  Θ := (U → K) × D.Θ
  St := (U → F') × ((U → K) → D.St)
  form lam θ := D.form (newForm (descent_exists (F' := F') b lam).choose θ.1) θ.2
  val y P θ := if recomb b P.1 = y then
    D.val (∑ u, θ.1 u * algebraMap F' K (P.1 u)) (P.2 θ.1) θ.2 else none
  sound lam s y h P := by
    by_cases hy : recomb b P.1 = y
    · rw [show ((m + 1 : ℕ) : ℚ) / Fintype.card K
        = 1 / Fintype.card K + m / Fintype.card K by push_cast; ring]
      refine Pr_step _ _ (by positivity) (descent_sound b lam _
        (descent_exists (F' := F') b lam).choose_spec s y h P.1 hy) fun β hβ => ?_
      simpa only [hy, ite_true] using D.sound _ s _ hβ (P.2 β)
    · rw [Pr_false fun θ h' => by simp [hy] at h']; positivity
  complete lam s := by
    obtain ⟨yy, h1, h2⟩ := descent_complete b lam _ (descent_exists (F' := F') b lam).choose_spec s
    choose P hP using fun β : U → K =>
      D.complete (newForm (descent_exists (F' := F') b lam).choose β) s
    exact ⟨(yy, P), fun θ => by simp only [h1, ite_true, ← h2, hP]⟩

/-- **Zerocheck then descent, assembled**: zerocheck of A s ∘ B s = C s (A,B,C F0-linear) then an m-step descent;
a non-witness s satisfies the output K-linear claim w.p. ≤ (3ν+1+m)/|K|, adaptive prover. -/
theorem stepsZerocheck_sound {F0 : Type} [Field F0] [Algebra F0 K] [Module F0 M] {n m : ℕ}
    (D : Proto K M F0 m) (A B C : M →ₗ[F0] ((Fin n → Bool) → K)) (s : M) (h : A s * B s ≠ C s)
    (P : (Fin n → K) → Strat K n) (P' : (Fin n → K) × (Fin n → K) × (Fin 3 → K) → D.St) :
    Pr (fun (⟨⟨τ, r, β⟩, θ⟩ : ((Fin n → K) × (Fin n → K) × (Fin 3 → K)) × D.Θ) =>
      D.val (∑ u, β u * run (P τ) τ r 0 u) (P' (τ, r, β)) θ =
        some (D.form (finalForm A B C r β) θ s))
      ≤ (3 * n + 1 + m : ℚ) / Fintype.card K := by
  rw [add_div]
  exact Pr_step _ _ (by positivity) (zerocheck_sound _ _ _ h P) fun ⟨τ, r, β⟩ hb =>
    D.sound (finalForm A B C r β) s _ hb _

/-- affine version (constants and public input a0,b0,c0 are subtracted by the verifier) -/
theorem stepsZerocheck_sound_affine {F0 : Type} [Field F0] [Algebra F0 K] [Module F0 M] {n m : ℕ}
    (D : Proto K M F0 m) (A B C : M →ₗ[F0] ((Fin n → Bool) → K)) (a0 b0 c0 : (Fin n → Bool) → K)
    (s : M) (h : (A s + a0) * (B s + b0) ≠ C s + c0)
    (P : (Fin n → K) → Strat K n) (P' : (Fin n → K) × (Fin n → K) × (Fin 3 → K) → D.St) :
    Pr (fun (⟨⟨τ, r, β⟩, θ⟩ : ((Fin n → K) × (Fin n → K) × (Fin 3 → K)) × D.Θ) =>
      D.val (∑ u, β u * run (P τ) τ r 0 u - ∑ u, β u * ![mle a0 r, mle b0 r, mle c0 r] u)
        (P' (τ, r, β)) θ = some (D.form (finalForm A B C r β) θ s))
      ≤ (3 * n + 1 + m : ℚ) / Fintype.card K := by
  rw [add_div]
  refine Pr_step _ _ (by positivity) (zerocheck_sound _ _ _ h P) fun ⟨τ, r, β⟩ hb =>
    D.sound (finalForm A B C r β) s _ (fun he => hb ?_) _
  change ∑ u, β u * ![mle (A s) r, mle (B s) r, mle (C s) r] u = _ at he
  have ad := fun a b => (mle_linear r).map_add a b
  simp only [Fin.sum_univ_three, ad, Matrix.cons_val] at he ⊢
  linear_combination he
end Tower

end ZerocheckDescent
#print axioms ZerocheckDescent.tau_round
#print axioms ZerocheckDescent.round_sound
#print axioms ZerocheckDescent.round_complete
#print axioms ZerocheckDescent.sumcheck_sound
#print axioms ZerocheckDescent.zerocheck_sound
#print axioms ZerocheckDescent.zerocheck_complete
#print axioms ZerocheckDescent.descent_exists
#print axioms ZerocheckDescent.descent_sound
#print axioms ZerocheckDescent.top_inner
#print axioms ZerocheckDescent.card_messages
#print axioms ZerocheckDescent.Proto.step
#print axioms ZerocheckDescent.stepsZerocheck_sound
#print axioms ZerocheckDescent.stepsZerocheck_sound_affine
