import DegreeTest
/-! The stages of the proof form, from the quotient to the column sumcheck; each stage is proved sound round by round and
perfectly complete. Signs are written for any characteristic; in characteristic 2 minus is plus.
Public forms live in modules; ev, ew evaluate them on the committed table, which no stage reads. -/
open Finset Polynomial
namespace AesProofSig
variable {L : Type} [Field L] [Fintype L]
variable {Φ Ψ : Type} [AddCommGroup Φ] [Module L Φ] [AddCommGroup Ψ] [Module L Ψ]
variable {T : Type} [Fintype T] [DecidableEq T]

/-- Fix the first cube variable to c. -/
def fold {M : Type} [AddCommGroup M] [Module L M] {m : ℕ} (c : L) (A : Cube (m + 1) → M) (b : Cube m) : M :=
  (1 - c) • A (Fin.cons false b) + c • A (Fin.cons true b)

section Aux
variable (ev : Φ →ₗ[L] L) (ew : Ψ →ₗ[L] L)
/-- sum over t, b of e_t eq(tau, b) (A B - C) on the committed table. -/
def val {m : ℕ} (e : T → L) (τ : Fin m → L) (A : T → Cube m → Ψ) (B C : T → Cube m → Φ) : L :=
  ∑ t, e t * ∑ b, eqv τ b * (ew (A t b) * ev (B t b) - ev (C t b))

/-! The padded quotient and the coin r. -/
section qt
variable {ι : Type} [Fintype ι] [DecidableEq ι] (hp : ι → L)
noncomputable def atr {M : Type} [AddCommGroup M] [Module L M] (r : L) (A : ι → M) : M :=
  ∑ h, (Lagrange.basis univ hp h).eval r • A h
noncomputable def qt {m q : ℕ} (A : T → Cube m → ι → Ψ) (B C : T → Cube m → ι → Φ) (ζ : Fin q → Φ)
    (k : (T → Cube m → Ψ) → (T → Cube m → Φ) → (T → Cube m → Φ) → L → Φ → Proto) : Proto :=
  .round (Fin q → L) L fun mq r =>
    k (fun t b => atr hp r (A t b)) (fun t b => atr hp r (B t b)) (fun t b => atr hp r (C t b))
      ((Lagrange.nodal univ hp).eval r * ∑ i, mq i * r ^ i.1)
      ((Lagrange.nodal univ hp).eval r • ∑ i, r ^ i.1 • ζ i)

lemma ev_atr {M : Type} [AddCommGroup M] [Module L M] (f : M →ₗ[L] L) (r : L) (A : ι → M) :
    f (atr hp r A) = (Lagrange.interpolate univ hp fun h => f (A h)).eval r := by
  simp [atr, Lagrange.interpolate_apply, eval_finsetSum, mul_comm]

lemma qt_poly (inj : Function.Injective hp) {m q : ℕ} (hq : Fintype.card ι = q + 1) (e : T → L) (τ : Fin m → L)
    (A : T → Cube m → ι → Ψ) (B C' : T → Cube m → ι → Φ) :
    ∃ Pp : L[X], Pp.natDegree ≤ 2 * q ∧
      (∀ r, Pp.eval r = val ev ew e τ (fun t b => atr hp r (A t b)) (fun t b => atr hp r (B t b))
        (fun t b => atr hp r (C' t b))) ∧
      ∀ h, Pp.eval (hp h) = val ev ew e τ (fun t b => A t b h) (fun t b => B t b h) (fun t b => C' t b h) := by
  have dI : ∀ f : ι → L, (Lagrange.interpolate univ hp f).natDegree ≤ q := fun f => by
    have := Lagrange.degree_interpolate_le (s := univ) f inj.injOn
    rw [card_univ, hq] at this
    exact natDegree_le_of_degree_le (by simpa using this)
  refine ⟨∑ t, C (e t) * ∑ b, C (eqv τ b) * ((Lagrange.interpolate univ hp fun h => ew (A t b h)) *
    (Lagrange.interpolate univ hp fun h => ev (B t b h)) - Lagrange.interpolate univ hp fun h => ev (C' t b h)),
    ?_, fun r => ?_, fun h => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ((dI _).trans (by omega)))
    rw [two_mul]; exact add_le_add (dI _) (dI _)
  · simp only [val, ev_atr, eval_finsetSum, eval_mul, eval_C, eval_sub]
  · simp only [val, eval_finsetSum, eval_mul, eval_C, eval_sub,
      Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ h)]

theorem qt_sound (inj : Function.Injective hp) {m q : ℕ} (hq : Fintype.card ι = q + 1) (e : T → L)
    (τ : Fin m → L) (A : T → Cube m → ι → Ψ) (B C' : T → Cube m → ι → Φ) (ζ : Fin q → Φ) (k es) (h : ι)
    (bad : val ev ew e τ (fun t b => A t b h) (fun t b => B t b h) (fun t b => C' t b h) ≠ 0)
    (hk : ∀ A B C' s pw, val ev ew e τ A B C' ≠ s - ev pw → Doomed (k A B C' s pw) es) :
    Doomed (qt hp A B C' ζ k) (((2 * q : ℕ):ℚ) / Fintype.card L :: es) := by
  obtain ⟨Pp, d, h1, h2⟩ := qt_poly ev ew hp inj hq e τ A B C'
  refine Doomed.round (fun (mq : Fin q → L) (r : L) => (Pp - ∑ i : Fin q, C (mq i - ev (ζ i)) *
    (Lagrange.nodal univ hp * X ^ i.1)).eval r = 0) (fun mq => pr_roots _ (fun z => bad ?_) _ ?_)
    fun mq r hr => hk _ _ _ _ _ fun z => hr ?_
  · have := congrArg (eval (hp h)) z
    simpa [eval_finsetSum, Lagrange.eval_nodal_at_node (mem_univ h), h2] using this
  · refine (natDegree_sub_le _ _).trans (max_le d ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [Lagrange.natDegree_nodal, card_univ, hq, natDegree_X_pow]; omega
  · simp only [eval_sub, h1, z, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_smul, map_sum,
      smul_eq_mul, mul_sum, ← sum_sub_distrib]
    exact sum_eq_zero fun i _ => by ring

theorem qt_complete (inj : Function.Injective hp) {m q : ℕ} (hq : Fintype.card ι = q + 1) (e : T → L)
    (τ : Fin m → L) (A : T → Cube m → ι → Ψ) (B C' : T → Cube m → ι → Φ) (ζ : Fin q → Φ) (k)
    (ok : ∀ h, val ev ew e τ (fun t b => A t b h) (fun t b => B t b h) (fun t b => C' t b h) = 0)
    (hk : ∀ A B C' s pw, val ev ew e τ A B C' = s - ev pw → Complete (k A B C' s pw)) :
    Complete (qt hp A B C' ζ k) := by
  obtain ⟨Pp, d, h1, h2⟩ := qt_poly ev ew hp inj hq e τ A B C'
  obtain ⟨Q, hQ⟩ : Lagrange.nodal univ hp ∣ Pp := by
    rw [Lagrange.nodal_eq]
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun h =>
      dvd_iff_isRoot.2 ((h2 h).trans (ok h))
  have hQe : ∀ r, Q.eval r = ∑ i : Fin q, Q.coeff i * r ^ i.1 := fun r => by
    by_cases z : Q = 0
    · simp [z]
    rw [hQ, natDegree_mul Lagrange.nodal_ne_zero z, Lagrange.natDegree_nodal, card_univ, hq] at d
    rw [eval_eq_sum_range' (n := q) (by omega), Finset.sum_range]
  refine ⟨fun i => Q.coeff i + ev (ζ i), fun r => hk _ _ _ _ _ ?_⟩
  rw [← h1, hQ, eval_mul, hQe]
  simp only [map_smul, map_sum, smul_eq_mul, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring
end qt

/-! Padded zerocheck rounds. -/
def zc (k : (T → Ψ) → (T → Φ) → (T → Φ) → L → Φ → Proto) : (m : ℕ) → (Fin m → L) →
    (T → Cube m → Ψ) → (T → Cube m → Φ) → (T → Cube m → Φ) → (Fin m → Φ × Φ) → L → Φ → Proto
  | 0, _, A, B, C, _, s, pw => k (fun t => A t default) (fun t => B t default) (fun t => C t default) s pw
  | m + 1, τ, A, B, C, ζ, s, pw => .round (L × L) L fun q c =>
      zc k m (Fin.tail τ) (fun t => fold c (A t)) (fun t => fold c (B t)) (fun t => fold c (C t)) (Fin.tail ζ)
        (s + (c - τ 0) * q.1 + (c ^ 2 - τ 0) * q.2)
        (pw + (c - τ 0) • (ζ 0).1 + (c ^ 2 - τ 0) • (ζ 0).2)

lemma val_fold {m : ℕ} (e : T → L) (τ : Fin (m + 1) → L) (A : T → Cube (m + 1) → Ψ) (B C : T → Cube (m + 1) → Φ) :
    ∃ q1 q2 : L, ∀ c, val ev ew e (Fin.tail τ) (fun t => fold c (A t)) (fun t => fold c (B t))
      (fun t => fold c (C t)) = val ev ew e τ A B C + (c - τ 0) * q1 + (c ^ 2 - τ 0) * q2 := by
  refine ⟨∑ t, e t * ∑ b, eqv (Fin.tail τ) b *
      (ew (A t (Fin.cons false b)) * (ev (B t (Fin.cons true b)) - ev (B t (Fin.cons false b))) +
       (ew (A t (Fin.cons true b)) - ew (A t (Fin.cons false b))) * ev (B t (Fin.cons false b)) -
       (ev (C t (Fin.cons true b)) - ev (C t (Fin.cons false b)))),
    ∑ t, e t * ∑ b, eqv (Fin.tail τ) b * ((ew (A t (Fin.cons true b)) - ew (A t (Fin.cons false b))) *
      (ev (B t (Fin.cons true b)) - ev (B t (Fin.cons false b)))), fun c => ?_⟩
  simp only [val, sum_cube, eqv_f, eqv_t, fold, map_add, map_smul, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => sum_congr rfl fun b _ => by ring

lemma val_zero (e : T → L) (τ : Fin 0 → L) (A : T → Cube 0 → Ψ) (B C : T → Cube 0 → Φ) :
    val ev ew e τ A B C = ∑ t, e t * (ew (A t default) * ev (B t default) - ev (C t default)) := by
  simp only [val, sum_cube0, eqv0, one_mul]

theorem zc_sound (e : T → L) (k es)
    (hk : ∀ A B C s pw, ∑ t, e t * (ew (A t) * ev (B t) - ev (C t)) ≠ s - ev pw → Doomed (k A B C s pw) es) :
    ∀ (m : ℕ) τ A B C ζ s pw, val ev ew e τ A B C ≠ s - ev pw →
      Doomed (zc k m τ A B C ζ s pw) (List.replicate m ((2:ℚ) / Fintype.card L) ++ es)
  | 0, τ, A, B, C, ζ, s, pw, h => hk _ _ _ _ _ (by rwa [val_zero] at h)
  | m + 1, τ, A, B, C, ζ, s, pw, h => by
    obtain ⟨q1, q2, hq⟩ := val_fold ev ew e τ A B C
    refine Doomed.round (fun (q : L × L) (c : L) => (val ev ew e τ A B C - (s - ev pw) - τ 0 * (q1 - q.1 + ev (ζ 0).1 + (q2 - q.2 + ev (ζ 0).2)))
      + (q1 - q.1 + ev (ζ 0).1) * c + (q2 - q.2 + ev (ζ 0).2) * c ^ 2 = 0) (fun q => pr_quad _ _ _ ?_)
      fun q c hc => zc_sound e k es hk m _ _ _ _ _ _ _ fun z => hc ?_
    · rintro ⟨h0, h1, h2⟩; rw [h1, h2] at h0; exact h (by linear_combination h0)
    · simp only [hq, map_add, map_smul, smul_eq_mul] at z; linear_combination z

theorem zc_complete (e : T → L) (k)
    (hk : ∀ A B C s pw, ∑ t, e t * (ew (A t) * ev (B t) - ev (C t)) = s - ev pw → Complete (k A B C s pw)) :
    ∀ (m : ℕ) τ A B C ζ s pw, val ev ew e τ A B C = s - ev pw → Complete (zc k m τ A B C ζ s pw)
  | 0, τ, A, B, C, ζ, s, pw, h => hk _ _ _ _ _ (by rwa [val_zero] at h)
  | m + 1, τ, A, B, C, ζ, s, pw, h => by
    obtain ⟨q1, q2, hq⟩ := val_fold ev ew e τ A B C
    refine ⟨(q1 + ev (ζ 0).1, q2 + ev (ζ 0).2), fun c => zc_complete e k hk m _ _ _ _ _ _ _ ?_⟩
    simp only [hq, map_add, map_smul, smul_eq_mul]; linear_combination h

/-! The one-sided check. The eps message has no coin of its own (coin type Unit, error 0). -/
def os (e : T → L) (a : T → Ψ) (Pi : Φ) (k : Φ → L → (T → Ψ) → (T → L) → Proto)
    (A : T → Ψ) (B C : T → Φ) (s : L) (pw : Φ) : Proto :=
  .round L L fun c' χ => .round (T → L) Unit fun ε _ =>
    k (∑ t, ε t • B t + χ • (pw - ∑ t, e t • C t) + Pi) (c' + χ * s) (fun t => (χ * e t) • A t + a t) ε

lemma os_id (e : T → L) (a : T → Ψ) (Pi : Φ) (A : T → Ψ) (B C : T → Φ) (pw : Φ) (χ : L) :
    ev (∑ t, ew ((χ * e t) • A t + a t) • B t + χ • (pw - ∑ t, e t • C t) + Pi) =
      (∑ t, ew (a t) * ev (B t) + ev Pi) + χ * (∑ t, e t * (ew (A t) * ev (B t) - ev (C t)) + ev pw) := by
  simp only [map_add, map_sum, map_smul, map_sub, smul_eq_mul, add_mul, mul_sub, sum_add_distrib,
    sum_sub_distrib, mul_add, mul_sum, mul_assoc]
  ring

theorem os_sound (e a Pi k es)
    (hk : ∀ F y G ε, ¬ (ev F = y ∧ ∀ t, ew (G t) = ε t) → Doomed (k F y G ε) es) (A : T → Ψ) (B C : T → Φ) (s pw)
    (h : ∑ t, e t * (ew (A t) * ev (B t) - ev (C t)) ≠ s - ev pw) :
    Doomed (os e a Pi k A B C s pw) ((1:ℚ) / Fintype.card L :: 0 :: es) := by
  refine Doomed.round (fun c' χ => (∑ t, ew (a t) * ev (B t) + ev Pi - c') +
    (∑ t, e t * (ew (A t) * ev (B t) - ev (C t)) - (s - ev pw)) * χ = 0)
    (fun c' => pr_lin _ _ fun z => h (sub_eq_zero.1 z.2)) fun c' χ hc => ?_
  refine Doomed.round (fun _ _ => False) (fun _ => (pr_false fun _ => id).le) fun ε _ _ => hk _ _ _ _ ?_
  rintro ⟨h1, h2⟩
  obtain rfl : (fun t => ew ((χ * e t) • A t + a t)) = ε := funext h2
  rw [os_id] at h1
  exact hc (by linear_combination h1)

theorem os_complete (e a Pi k)
    (hk : ∀ F y G ε, (ev F = y ∧ ∀ t, ew (G t) = ε t) → Complete (k F y G ε)) (A : T → Ψ) (B C : T → Φ) (s pw)
    (h : ∑ t, e t * (ew (A t) * ev (B t) - ev (C t)) = s - ev pw) :
    Complete (os e a Pi k A B C s pw) :=
  ⟨∑ t, ew (a t) * ev (B t) + ev Pi, fun χ => ⟨fun t => ew ((χ * e t) • A t + a t), fun _ =>
    hk _ _ _ _ ⟨by rw [os_id, h]; ring, fun _ => rfl⟩⟩⟩
end Aux

/-! Galois descent. A twisted form is sum over u and i < 2^n of c(u, i) psi^i(v_u). -/
section desc
variable {U : Type} [Fintype U] (v : U → L)
def lin (ψ : L ≃+* L) (n : ℕ) (c : U → ℕ → L) : L := ∑ u, ∑ i ∈ range (2 ^ n), c u i * (ψ ^ i) (v u)
def evn (c : U → ℕ → L) : U → ℕ → L := fun u i => c u (2 * i)
def odd (ψ : L ≃+* L) (c : U → ℕ → L) : U → ℕ → L := fun u i => ψ.symm (c u (2 * i + 1))
lemma lin_add (ψ n) (c c' : U → ℕ → L) : lin v ψ n (c + c') = lin v ψ n c + lin v ψ n c' := by
  simp [lin, add_mul, sum_add_distrib]
lemma lin_smul (ψ n) (a : L) (c : U → ℕ → L) : lin v ψ n (a • c) = a * lin v ψ n c := by
  simp [lin, mul_sum, mul_assoc]
def linL (ψ : L ≃+* L) (n : ℕ) : (U → ℕ → L) →ₗ[L] L where
  toFun := lin v ψ n
  map_add' := lin_add v ψ n
  map_smul' := lin_smul v ψ n
lemma sum_two {α} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]
/-- The split: claim = Ev + psi(Od). -/
lemma lin_split (ψ : L ≃+* L) (n c) :
    lin v ψ (n + 1) c = lin v (ψ ^ 2) n (evn c) + ψ (lin v (ψ ^ 2) n (odd ψ c)) := by
  simp only [lin, pow_succ' 2 n, sum_two, map_sum, ← sum_add_distrib, evn, odd, ← pow_mul, map_mul,
    RingEquiv.apply_symm_apply, pow_succ' ψ (2 * _)]
  rfl

def desc (k : (U → ℕ → L) → L → Proto) : ℕ → (L ≃+* L) → (U → ℕ → L) → L → Proto
  | 0, _, c, y => k c y
  | n + 1, ψ, c, y => .round L L fun o δ => desc k n (ψ ^ 2) (evn c + δ • odd ψ c) (y - ψ o + δ * o)

theorem desc_sound (Z : Prop) (k es) (r : ℕ) : ∀ (n : ℕ) (ψ : L ≃+* L) c y,
    (∀ c y, ¬ (lin v (ψ ^ 2 ^ n) r c = y ∧ Z) → Doomed (k c y) es) → ¬ (lin v ψ (r + n) c = y ∧ Z) →
    Doomed (desc k n ψ c y) (List.replicate n ((1:ℚ) / Fintype.card L) ++ es)
  | 0, ψ, c, y, hk, h => hk _ _ (by simpa using h)
  | n + 1, ψ, c, y, hk, h => by
    refine Doomed.round (fun (o δ : L) => Z ∧ (lin v (ψ ^ 2) (r + n) (evn c) - (y - ψ o)) +
      (lin v (ψ ^ 2) (r + n) (odd ψ c) - o) * δ = 0) (fun o => ?_)
      fun o δ hc => desc_sound Z k es r n _ _ _ (by rwa [← pow_mul, ← pow_succ']) fun z => hc ⟨z.2, ?_⟩
    · by_cases hZ : Z
      · refine (pr_mono fun _ h => h.2).trans (pr_lin _ _ fun z => h ⟨?_, hZ⟩)
        rw [← add_assoc, lin_split, sub_eq_zero.1 z.1, sub_eq_zero.1 z.2]; ring
      · rw [pr_false fun _ h => hZ h.1]; positivity
    · have := z.1; rw [lin_add, lin_smul] at this; linear_combination this

theorem desc_complete (k) (r : ℕ) : ∀ (n : ℕ) (ψ : L ≃+* L) c y,
    (∀ c y, lin v (ψ ^ 2 ^ n) r c = y → Complete (k c y)) → lin v ψ (r + n) c = y →
    Complete (desc k n ψ c y)
  | 0, ψ, c, y, hk, h => hk _ _ (by simpa using h)
  | n + 1, ψ, c, y, hk, h => ⟨lin v (ψ ^ 2) (r + n) (odd ψ c), fun δ =>
      desc_complete k r n _ _ _ (by rwa [← pow_mul, ← pow_succ']) (by
        rw [lin_add, lin_smul, ← h, ← add_assoc, lin_split]; ring)⟩

/-- The descent round whose coin also carries theta, which adds the eps claims. -/
def joint (k : (U → ℕ → L) → L → Proto) (ψ : L ≃+* L) (g : T → U → ℕ → L) (ε : T → L)
    (c : U → ℕ → L) (y : L) : Proto :=
  .round L (L × (T → L)) fun o δ =>
    k (evn c + δ.1 • odd ψ c + ∑ t, δ.2 t • g t) (y - ψ o + δ.1 * o + ∑ t, δ.2 t * ε t)

lemma lin_sum (ψ n) (θ : T → L) (g : T → U → ℕ → L) :
    lin v ψ n (∑ t, θ t • g t) = ∑ t, θ t * lin v ψ n (g t) := by
  have := map_sum (linL v ψ n) (fun t => θ t • g t) univ
  simp only [map_smul, smul_eq_mul] at this; exact this

theorem joint_sound (k es) (r : ℕ) (ψ : L ≃+* L) (g : T → U → ℕ → L) (ε)
    (hk : ∀ c y, lin v (ψ ^ 2) r c ≠ y → Doomed (k c y) es) (c y)
    (h : ¬ (lin v ψ (r + 1) c = y ∧ ∀ t, lin v (ψ ^ 2) r (g t) = ε t)) :
    Doomed (joint k ψ g ε c y) ((1:ℚ) / Fintype.card L :: es) := by
  refine Doomed.round (fun (o : L) (δ : L × (T → L)) => (lin v (ψ ^ 2) r (evn c) - (y - ψ o)) +
      (lin v (ψ ^ 2) r (odd ψ c) - o) * δ.1 + ∑ t, δ.2 t * (lin v (ψ ^ 2) r (g t) - ε t) = 0)
      (fun o => pr_affine _ _ _ fun z => h ⟨?_, fun t => sub_eq_zero.1 (z.2.2 t)⟩) fun o δ hc => hk _ _ fun z => hc ?_
  · rw [lin_split, sub_eq_zero.1 z.1, sub_eq_zero.1 z.2.1]; ring
  · rw [lin_add, lin_add, lin_smul, lin_sum] at z
    simp only [mul_sub, sum_sub_distrib]; linear_combination z

theorem joint_complete (k) (r : ℕ) (ψ : L ≃+* L) (g : T → U → ℕ → L) (ε)
    (hk : ∀ c y, lin v (ψ ^ 2) r c = y → Complete (k c y)) (c y)
    (h : lin v ψ (r + 1) c = y) (h2 : ∀ t, lin v (ψ ^ 2) r (g t) = ε t) :
    Complete (joint k ψ g ε c y) :=
  ⟨lin v (ψ ^ 2) r (odd ψ c), fun δ => hk _ _ (by
    rw [lin_add, lin_add, lin_smul, lin_sum, ← h, lin_split]; simp only [h2]; ring)⟩
end desc

/-! Sumcheck over the column index. The message is (g0, g2); g1 is fixed by g(0) + g(1) = y. -/
section cs
variable {W : Type} [Fintype W]
def nxt (y : L) (g : L × L) (ρ : L) : L := g.1 + (y - 2 * g.1 - g.2) * ρ + g.2 * ρ ^ 2
def cs : (κ : ℕ) → ((W → L) → (Fin κ → L) → L → Proto) → (W → Cube κ → L) → L → Proto
  | 0, k, a, y => k (fun w => a w default) default y
  | κ + 1, k, a, y => .round (L × L) L fun g ρ =>
      cs κ (fun a' ρs y' => k a' (Fin.cons ρ ρs) y') (fun w => fold ρ (a w)) (nxt y g ρ)
def ip {κ : ℕ} (a t : W → Cube κ → L) : L := ∑ w, ∑ j, a w j * t w j
/-- The honest message of a column round. -/
def hon {κ : ℕ} (a t : W → Cube (κ + 1) → L) : L × L :=
  (∑ w, ∑ j, a w (Fin.cons false j) * t w (Fin.cons false j),
   ∑ w, ∑ j, (a w (Fin.cons true j) - a w (Fin.cons false j)) * (t w (Fin.cons true j) - t w (Fin.cons false j)))
lemma ip_fold {κ : ℕ} (a t : W → Cube (κ + 1) → L) (ρ : L) :
    ip (fun w => fold ρ (a w)) (fun w => fold ρ (t w)) = nxt (ip a t) (hon a t) ρ := by
  simp only [ip, nxt, hon, fold, sum_cube, smul_eq_mul, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => sum_congr rfl fun b _ => by ring
lemma mle_fold {κ : ℕ} (t : Cube (κ + 1) → L) (ρ : L) (ρs : Fin κ → L) :
    ∑ j, eqv (Fin.cons ρ ρs) j * t j = ∑ j, eqv ρs j * fold ρ t j := by
  simp only [sum_cube, eqv_f, eqv_t, fold, Fin.cons_zero, Fin.tail_cons, smul_eq_mul]
  exact sum_congr rfl fun b _ => by ring

theorem cs_sound (es) : ∀ (κ : ℕ) k (a t : W → Cube κ → L) (y : L),
    (∀ a' ρ y', ∑ w, a' w * ∑ j, eqv ρ j * t w j ≠ y' → Doomed (k a' ρ y') es) → ip a t ≠ y →
    Doomed (cs κ k a y) (List.replicate κ ((2:ℚ) / Fintype.card L) ++ es)
  | 0, k, a, t, y, hk, h => hk _ _ _ (by simpa only [ip, sum_cube0, eqv0, one_mul] using h)
  | κ + 1, k, a, t, y, hk, h => by
    refine Doomed.round (fun (g : L × L) (ρ : L) => ((hon a t).1 - g.1) + (ip a t - y - 2 * ((hon a t).1 - g.1) - ((hon a t).2 - g.2)) * ρ
      + ((hon a t).2 - g.2) * ρ ^ 2 = 0) (fun g => pr_quad _ _ _ ?_) fun g ρ hc =>
      cs_sound es κ _ _ (fun w => fold ρ (t w)) _ (fun a' ρs y' h' => hk _ _ _ (by simpa only [mle_fold] using h')) fun z => hc ?_
    · rintro ⟨h0, h1, h2⟩; rw [h0, h2] at h1; exact h (by linear_combination h1)
    · rw [ip_fold] at z; simp only [nxt] at z; linear_combination z

theorem cs_complete : ∀ (κ : ℕ) k (a t : W → Cube κ → L) (y : L),
    (∀ a' ρ y', ∑ w, a' w * ∑ j, eqv ρ j * t w j = y' → Complete (k a' ρ y')) → ip a t = y →
    Complete (cs κ k a y)
  | 0, k, a, t, y, hk, h => hk _ _ _ (by simpa only [ip, sum_cube0, eqv0, one_mul] using h)
  | κ + 1, k, a, t, y, hk, h => ⟨hon a t, fun ρ => cs_complete κ _ _ (fun w => fold ρ (t w)) _
      (fun a' ρs y' h' => hk _ _ _ (by simpa only [mle_fold] using h')) (by rw [ip_fold, h])⟩
end cs
end AesProofSig
