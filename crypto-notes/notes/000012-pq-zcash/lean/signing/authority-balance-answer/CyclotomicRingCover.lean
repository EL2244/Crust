import Mathlib
import OpeningNorms
import RankinCover
/-! The counting bounds bad_challenge_count and opening_count_bound instantiated in R = ℤ[X]/(X^d+1), d = 2^k. -/
open Finset Module

namespace TagBindingRing
open OneWordPerRow TagBindingCount Polynomial
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K)

theorem ker (p : ℤ[X]) (h : aeval P.X p = 0) : (X ^ d + C 1 : ℤ[X]) ∣ p := by
  have hm : (X ^ d + C 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 (NeZero.ne d)
  rw [← modByMonic_eq_zero_iff_dvd hm]
  have z : aeval P.X (X ^ d + C 1 : ℤ[X]) = 0 := by simp [P.hX]
  have h2 : aeval P.X (p %ₘ (X ^ d + C 1)) = 0 := by
    have := congrArg (aeval P.X) (modByMonic_add_div p (X ^ d + C 1))
    rwa [map_add, map_mul, z, zero_mul, add_zero, h] at this
  have hd : (p %ₘ (X ^ d + C 1)).degree < d := by
    have := degree_modByMonic_lt p hm
    rwa [degree_X_pow_add_C (NeZero.pos d)] at this
  generalize p %ₘ (X ^ d + C 1) = q at *
  by_contra q0
  have hn : q.natDegree < d := (natDegree_lt_iff_degree_lt q0).mpr hd
  rw [aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i • P.X ^ i)] at h2
  have := Fintype.linearIndependent_iff.mp P.b.linearIndependent (fun i => (q.coeff i : ℝ))
    (by rw [← h2]; exact sum_congr rfl fun i _ => by rw [P.hb, Int.cast_smul_eq_zsmul])
    ⟨q.natDegree, hn⟩
  exact leadingCoeff_ne_zero.mpr q0 (by exact_mod_cast this)

theorem dom (k : ℕ) (hd : d = 2 ^ k) : IsDomain P.R := by
  have e : (X ^ d + C 1 : ℤ[X]) = cyclotomic (2 ^ (k + 1)) ℤ := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, hd]; simp [sum_range_succ, add_comm]
  have pr : Prime (X ^ d + C 1 : ℤ[X]) := e ▸ (cyclotomic.irreducible (by positivity)).prime
  have z : aeval P.X (X ^ d + C 1 : ℤ[X]) = 0 := by simp [P.hX]
  have nt : Nontrivial K := nontrivial_of_ne _ _ (P.b.ne_zero 0)
  have : NoZeroDivisors P.R := ⟨fun {a b} h => by
    have ha := a.2; have hb := b.2
    simp only [Neg.R, Algebra.adjoin_singleton_eq_range_aeval] at ha hb
    obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
    have hp : aeval P.X p = a := hp
    have hq : aeval P.X q = b := hq
    have : aeval P.X (p * q) = 0 := by rw [map_mul, hp, hq]; exact congrArg Subtype.val h
    rcases pr.dvd_or_dvd (ker P _ this) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; apply Subtype.ext; rw [← hp, map_mul, z, zero_mul]; rfl
    · right; apply Subtype.ext; rw [← hq, map_mul, z, zero_mul]; rfl⟩
  exact NoZeroDivisors.to_isDomain _

def xR : P.R := ⟨P.X, Algebra.self_mem_adjoin_singleton ℤ _⟩
open Classical in
/-- the units ±X^i -/
noncomputable def Us : Finset P.R := (range (2 * d)).image fun i => xR P ^ i

theorem Us_card : (Us P).card = 2 * d := by
  classical
  obtain ⟨ω, v, hω, hv⟩ := places P
  rw [Us, card_image_of_injOn, card_range]
  intro a ha b hb e
  have e1 : P.X ^ a = P.X ^ b := congrArg Subtype.val e
  have e2 := congrArg (v 0) e1
  simp only [map_pow, hv] at e2
  exact hω.pow_inj (mem_range.mp ha) (mem_range.mp hb) (by simpa using e2)

variable {J : Type*} [Fintype J]
/-- coordinates with positive widths -/
def Em (_ : Neg d K) (_ : J → Set.Ioi (0:ℝ)) := J → K
variable (s : J → Set.Ioi (0:ℝ))
instance : AddCommGroup (Em P s) := inferInstanceAs (AddCommGroup (J → K))
instance : Module ℝ (Em P s) := inferInstanceAs (Module ℝ (J → K))
instance : Module P.R (Em P s) := inferInstanceAs (Module P.R (J → K))
noncomputable def emb : Em P s →ₗ[ℝ] EuclideanSpace ℝ (J × Fin d) where
  toFun y := WithLp.toLp 2 fun p => P.b.repr (y p.1) p.2 / s p.1
  map_add' a b := by
    ext p; change P.b.repr (a p.1 + b p.1) p.2 / _ = _; simp [add_div]
  map_smul' c a := by
    ext p; change P.b.repr (c • a p.1) p.2 / _ = _; simp [mul_div_assoc]
omit [NeZero d] [Fintype J] in
theorem emb_inj : Function.Injective (emb P s) := fun a b h => by
  funext j
  apply P.b.repr.injective
  ext k
  have : P.b.repr (a j) k / s j = P.b.repr (b j) k / s j := congrArg (fun t => t.ofLp (j, k)) h
  exact (div_left_inj' (ne_of_gt (s j).2)).mp this
noncomputable instance : NormedAddCommGroup (Em P s) :=
  NormedAddCommGroup.induced _ _ (emb P s) (emb_inj P s)
noncomputable instance : InnerProductSpace ℝ (Em P s) := InnerProductSpace.induced (emb P s)
instance : FiniteDimensional ℝ (Em P s) := FiniteDimensional.of_injective (emb P s) (emb_inj P s)
omit [NeZero d] in
theorem rank_le : finrank ℝ (Em P s) ≤ Fintype.card J * d := by
  simpa using LinearMap.finrank_le_finrank_of_injective (emb_inj P s)
omit [NeZero d] in
theorem norm_eq (y : Em P s) : ‖y‖ = Real.sqrt (∑ j, P.nrm (y j) ^ 2 / (s j : ℝ) ^ 2) := by
  change ‖emb P s y‖ = _
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Neg.nrm, Real.sq_sqrt (by positivity), sum_div]
  exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, ← div_pow]; rfl

variable {n M F τ : Type*} [Fintype n] [Fintype M] [Field F]
  (sz : Set.Ioi (0:ℝ)) (sf : M → Set.Ioi (0:ℝ))
/-- the *-norm -/
noncomputable def star (z : n → P.R) (f : M → K) : ℝ :=
  Real.sqrt (∑ k, P.nrm (z k) ^ 2 / (sz : ℝ) ^ 2 + ∑ l, P.nrm (f l) ^ 2 / (sf l : ℝ) ^ 2)
variable (φ : P.R →+* F) (a : M → n → K) (u : M → K) (tau B : ℝ)
  (r0 : M) (r : τ → M) (o v : F) (w : τ → F)
/-- an opening (c, z, f, I): c of norm at most tau with φ c ≠ 0, *-norm at most B, every row met; the entries a l k and u l are arbitrary elements of K -/
def Op (c : P.R) (z : n → P.R) (f : M → K) (I : M → P.R) : Prop :=
  P.nrm c ≤ tau ∧ φ c ≠ 0 ∧ star P sz sf z f ≤ B ∧ ∀ l, Row P (a l) (u l) c z (f l) (I l)
def Tags (c : P.R) (I : M → P.R) (x : τ → F) : Prop :=
  ∀ l, -φ (I (r l)) + x l * (-φ (I r0) + φ c * o) = φ c * (w l + x l * v)
def BadR (x : τ → F) : Prop := ∃ c z f I, Op P sz sf φ a u tau B c z f I ∧
  Tags P φ r0 r o v w c I x ∧ (-φ (I r0) + φ c * o) - φ c * v ≠ 0

abbrev wid : n ⊕ M → Set.Ioi (0:ℝ) := Sum.elim (fun _ => sz) sf
def pack (z : n → P.R) (f : M → K) : Em P (wid (n := n) sz sf) := Sum.elim (fun k => (z k : K)) f
omit [NeZero d] in
theorem norm_pack (z : n → P.R) (f : M → K) : ‖pack P sz sf z f‖ = star P sz sf z f := by
  rw [norm_eq, Fintype.sum_sum_type]; rfl

noncomputable def setup (Cs : Finset P.R) (hC : ∀ c, c ∈ Cs ↔ P.nrm c ≤ tau) :
    Setup P.R K F (Em P (wid (n := n) sz sf)) M where
  φ := φ
  Z := { carrier := {y | ∀ k, y (.inl k) ∈ P.R}
         add_mem' := fun h h' k => P.R.add_mem (h k) (h' k)
         zero_mem' := fun _ => P.R.zero_mem
         smul_mem' := fun c _ h k => P.R.mul_mem c.2 (h k) }
  A := { toFun := fun y l => ∑ k, a l k * y (.inl k) + y (.inr l)
         map_add' := fun y y' => by
           funext l
           change ∑ k, a l k * (y (.inl k) + y' (.inl k)) + (y (.inr l) + y' (.inr l)) = _ + _
           simp only [mul_add, sum_add_distrib]; ring
         map_smul' := fun c y => by
           funext l
           change ∑ k, a l k * ((c : K) * y (.inl k)) + (c : K) * y (.inr l) = (c : K) * _
           simp only [mul_add, mul_sum, mul_left_comm] }
  t := u
  Cs := Cs
  B := B
  U := Us P
  inj := Subtype.val_injective
  Uφ := by
    classical
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [map_pow]
    refine pow_ne_zero _ fun h => ?_
    have : xR P ^ d = -1 := Subtype.ext P.hX
    have := congrArg φ this
    rw [map_pow, h, zero_pow (NeZero.ne d)] at this
    simp at this
  unit_mul_mem_Cs := by
    classical
    intro x hx c hc
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [hC] at *
    exact (nrm_X_pow P i c).le.trans hc
  Un := by
    classical
    intro x hx y
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [norm_eq, norm_eq]
    congr 1
    exact sum_congr rfl fun j _ => by rw [← nrm_X_pow P i (y j)]; rfl

theorem unpack (Cs hC) (y) (hy : y ∈ (setup P sz sf φ a u tau B Cs hC).Z) :
    ∃ z f, y = pack P sz sf z f :=
  ⟨fun k => ⟨y (.inl k), hy k⟩, fun l => y (.inr l), by funext j; cases j <;> rfl⟩

theorem op_iff (Cs hC c z f I) : Opening (setup P sz sf φ a u tau B Cs hC) c (pack P sz sf z f) I
    ↔ Op P sz sf φ a u tau B c z f I := by
  unfold Opening Op
  rw [norm_pack]
  exact ⟨fun h => ⟨(hC c).mp h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨(hC c).mpr h.1, h.2.1, fun k => (z k).2, h.2.2.1, h.2.2.2⟩⟩

theorem bad_iff (Cs hC x) : Bad (setup P sz sf φ a u tau B Cs hC) r0 r o v w x
    ↔ BadR P sz sf φ a u tau B r0 r o v w x := by
  constructor
  · rintro ⟨c, y, I, h, k⟩
    obtain ⟨z, f, rfl⟩ := unpack P sz sf φ a u tau B Cs hC y h.2.2.1
    exact ⟨c, z, f, I, (op_iff ..).mp h, k⟩
  · rintro ⟨c, z, f, I, h, k⟩
    exact ⟨c, _, I, (op_iff ..).mpr h, k⟩

open Classical in
/-- count of bad challenges in ℤ[X]/(X^d+1): #bad · 2d ≤ ((#n+#M)·d+1) · #Lb · #Cs, where Lb holds the lattice points of *-norm at most √2·B and Cs the c of norm at most tau. -/
theorem bad_challenge_count_ring [Fintype F] [Fintype τ] (k : ℕ) (hd : d = 2 ^ k)
    (Cs : Finset P.R) (hC : ∀ c, c ∈ Cs ↔ P.nrm c ≤ tau) (Lb : Finset ((n → P.R) × (M → K)))
    (hL : ∀ z f, (∀ l, ∑ k, a l k * (z k : K) + f l ∈ P.R) →
      star P sz sf z f ≤ Real.sqrt 2 * B → (z, f) ∈ Lb) :
    #{x | BadR P sz sf φ a u tau B r0 r o v w x} * (2 * d)
      ≤ ((Fintype.card n + Fintype.card M) * d + 1) * Lb.card * Cs.card := by
  have := dom P k hd
  have h := bad_challenge_count (setup P sz sf φ a u tau B Cs hC) r0 r o v w
    (Lb.image fun p => pack P sz sf p.1 p.2) ?_
  · simp only [bad_iff] at h
    rw [← Us_card P]
    refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul ?_ card_image_le) le_rfl)
    have := rank_le P (wid (n := n) sz sf)
    rw [Fintype.card_sum] at this
    omega
  · intro y I hI hn
    obtain ⟨z, f, rfl⟩ := unpack P sz sf φ a u tau B Cs hC y hI.1
    rw [norm_pack] at hn
    refine mem_image.mpr ⟨(z, f), hL z f (fun l => ?_) hn, rfl⟩
    have : ∑ k, a l k * (z k : K) + f l = I l := hI.2 l
    rw [this]; exact (I l).2

/-- opening_count_bound in ℤ[X]/(X^d+1). -/
theorem opening_count_ring (k : ℕ) (hd : d = 2 ^ k)
    (Cs : Finset P.R) (hC : ∀ c, c ∈ Cs ↔ P.nrm c ≤ tau) (x : τ → F)
    (hx : ¬ BadR P sz sf φ a u tau B r0 r o v w x)
    (lam : ∀ (z : n → P.R) (f : M → K) (I : M → P.R), (∀ l, ∑ k, a l k * (z k : K) + f l = I l) →
      φ (I r0) = 0 → (∀ l, φ (I (r l)) = 0) → star P sz sf z f ≤ Real.sqrt 2 * B → z = 0 ∧ f = 0)
    (S : Finset (P.R × (n → P.R) × (M → K)))
    (hS : ∀ s ∈ S, ∃ I, Op P sz sf φ a u tau B s.1 s.2.1 s.2.2 I ∧ Tags P φ r0 r o v w s.1 I x)
    (ineq : ∀ s ∈ S, ∀ s' ∈ S, ∀ i j : ℕ, xR P ^ i • s = xR P ^ j • s' → s = s') :
    S.card * (2 * d) ≤ ((Fintype.card n + Fintype.card M) * d + 1) * Cs.card := by
  classical
  have := dom P k hd
  have h := opening_count_bound (setup P sz sf φ a u tau B Cs hC) r0 r o v w x (by rwa [bad_iff]) ?_
    (S.image fun p => (p.1, pack P sz sf p.2.1 p.2.2)) ?_ ?_
  · rw [card_image_of_injective] at h
    · rw [← Us_card P]
      refine h.trans (Nat.mul_le_mul ?_ le_rfl)
      have := rank_le P (wid (n := n) sz sf)
      rw [Fintype.card_sum] at this
      omega
    · intro p p' e
      have e2 := congrArg Prod.snd e
      have e1 := congrArg Prod.fst e
      exact Prod.ext e1 (Prod.ext
        (funext fun k => Subtype.ext (congrFun e2 (.inl k))) (funext fun l => congrFun e2 (.inr l)))
  · intro y I hI h0 h1 hn
    obtain ⟨z, f, rfl⟩ := unpack P sz sf φ a u tau B Cs hC y hI.1
    rw [norm_pack] at hn
    obtain ⟨rfl, rfl⟩ := lam z f I hI.2 h0 h1 hn
    funext j; cases j <;> rfl
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨I, h, t⟩ := hS p hp
    exact ⟨I, (op_iff ..).mpr h, t⟩
  · intro q hq q' hq' e he e' he' k1 k2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    obtain ⟨i, -, rfl⟩ := mem_image.mp he
    obtain ⟨j, -, rfl⟩ := mem_image.mp he'
    rw [ineq p hp p' hp' i j (Prod.ext k1 (Prod.ext
      (funext fun k => Subtype.ext (congrFun k2 (.inl k))) (funext fun l => congrFun k2 (.inr l))))]

/-- shifted balls of R are finite, so Cs exists -/
theorem ball_fin (t : K) (ρ : ℝ) : {c : P.R | P.nrm (c - t) ≤ ρ}.Finite := by
  refine Set.Finite.of_finite_image (f := fun c k => ⌊P.b.repr c k⌋)
    ((Set.Finite.pi' fun k => Set.finite_Icc ⌊P.b.repr t k - ρ⌋ ⌊P.b.repr t k + ρ⌋).subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩ k
    have : |P.b.repr (c - t) k| ≤ ρ := (Real.abs_le_sqrt
      (single_le_sum (f := fun i => P.b.repr (c - t) i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k))).trans hc
    rw [map_sub, Finsupp.sub_apply, abs_le] at this
    exact ⟨Int.floor_le_floor (by linarith), Int.floor_le_floor (by linarith)⟩
  · intro c _ c' _ e
    apply Subtype.ext
    apply P.b.repr.injective
    ext k
    obtain ⟨m, hm⟩ := int_coeff P c c.2 k
    obtain ⟨m', hm'⟩ := int_coeff P c' c'.2 k
    have := congrFun e k
    simp only [hm, hm', Int.floor_intCast] at this
    rw [hm, hm', this]
theorem Cs_exists : ∃ Cs : Finset P.R, ∀ c, c ∈ Cs ↔ P.nrm c ≤ tau :=
  ⟨(ball_fin P 0 tau).toFinset, fun c => by simp⟩

/-- the lattice points of *-norm at most ρ are finitely many, so Lb exists -/
theorem Lb_exists (ρ : ℝ) : ∃ Lb : Finset ((n → P.R) × (M → K)),
    ∀ z f, (∀ l, ∑ k, a l k * (z k : K) + f l ∈ P.R) → star P sz sf z f ≤ ρ → (z, f) ∈ Lb := by
  have one : ∀ z f, star P sz sf z f ≤ ρ → ∀ j, P.nrm (pack P sz sf z f j) ≤ ρ * wid (n := n) sz sf j := by
    intro z f h j
    rw [← norm_pack, norm_eq] at h
    have p : (0:ℝ) < wid (n := n) sz sf j := (wid (n := n) sz sf j).2
    rw [← div_le_iff₀ p]
    refine (le_abs_self _).trans ((Real.abs_le_sqrt ?_).trans h)
    rw [div_pow]
    exact single_le_sum (f := fun j => P.nrm (pack P sz sf z f j) ^ 2 / (wid (n := n) sz sf j : ℝ) ^ 2)
      (fun _ _ => by positivity) (mem_univ j)
  have fin := (Set.Finite.pi' fun _ : n => ball_fin P 0 (ρ * sz)).biUnion fun z _ =>
    (Set.Finite.pi' fun l => ball_fin P (∑ k, a l k * (z k : K)) (ρ * sf l)).image
      fun I => (z, fun l => (I l : K) - ∑ k, a l k * (z k : K))
  refine ⟨fin.toFinset, fun z f hI h => ?_⟩
  rw [Set.Finite.mem_toFinset]
  refine Set.mem_biUnion (x := z) (fun k => ?_) ⟨fun l => ⟨_, hI l⟩, fun l => ?_, ?_⟩
  · simpa [pack] using one z f h (.inl k)
  · simpa [pack] using one z f h (.inr l)
  · simp
end TagBindingRing
#print axioms TagBindingRing.Cs_exists
#print axioms TagBindingRing.Lb_exists
#print axioms TagBindingRing.dom
#print axioms TagBindingRing.Us_card
#print axioms TagBindingRing.bad_challenge_count_ring
#print axioms TagBindingRing.opening_count_ring
