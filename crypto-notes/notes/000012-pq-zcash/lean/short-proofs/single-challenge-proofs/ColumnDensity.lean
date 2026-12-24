import Mathlib
open Finset Polynomial
namespace LaneReading
open Classical in
/-- If accepted coins that agree off column j also agree on column j, they have density ≤ |Δ|^(-|E|). -/
lemma count_col {X E J Δ : Type*} [Fintype X] [Fintype E] [Fintype J] [Fintype Δ]
    (Acc : X × (E → J → Δ) → Prop) (j : J)
    (h : ∀ x ε ε', Acc (x, ε) → Acc (x, ε') → (∀ a i, i ≠ j → ε a i = ε' a i) → ∀ a, ε a j = ε' a j) :
    (univ.filter Acc).card * Fintype.card Δ ^ Fintype.card E ≤ Fintype.card (X × (E → J → Δ)) := by
  rw [← Fintype.card_fun, ← card_univ (α := E → Δ), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => (p.1.1, fun a => Function.update (p.1.2 a) j (p.2 a)))
    (fun _ _ => by simp) ?_
  rintro ⟨⟨x, ε⟩, t⟩ h1 ⟨⟨x', ε'⟩, t'⟩ h2 e
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq] at h1 h2
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  dsimp only at e1 e2
  subst e1
  have off : ∀ a i, i ≠ j → ε a i = ε' a i := fun a i hi => by
    simpa [Function.update_of_ne hi] using congrFun (congrFun e2 a) i
  have : ε = ε' := by
    ext a i
    by_cases hi : i = j
    · subst hi; exact h x ε ε' h1.1 h2.1 off a
    · exact off a i hi
  subst this
  have : t = t' := by ext a; simpa using congrFun (congrFun e2 a) j
  rw [this]

open Classical in
lemma count_root {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y] [Fintype Z] (ev : X → F)
    (hev : Function.Injective ev) (p : F[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d)
    (Acc : (X × Y) × Z → Prop) (h : ∀ ω, Acc ω → p.eval (ev ω.1.1) = 0) :
    (univ.filter Acc).card * Fintype.card X ≤ d * Fintype.card ((X × Y) × Z) := by
  have h1 : (univ.filter fun x => p.eval (ev x) = 0).card ≤ d :=
    le_trans (card_le_card_of_injOn (t := p.roots.toFinset) ev
      (fun x hx => by simpa [hp] using hx) hev.injOn)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' p) hd))
  have h2 : (univ.filter Acc).card ≤
      (((univ.filter fun x => p.eval (ev x) = 0) ×ˢ (univ : Finset Y)) ×ˢ (univ : Finset Z)).card :=
    card_le_card fun ω hω => by simpa using h ω (by simpa using hω)
  simp only [card_product, card_univ, Fintype.card_prod] at h2 ⊢
  calc _ ≤ d * Fintype.card Y * Fintype.card Z * Fintype.card X := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

open Classical in
/-- **Abstract ring; slots π s.**  Coin = (x, τ, ε), UNFILTERED and uniform; C = m + 2 δ(ε), where the set of lifts may depend on the coordinate.
Acc is any acceptance predicate that implies hacc. -/
theorem two_lift_trichotomy {R F X Y E J G Δ S : Type*} [CommRing R] [Field F] [Fintype X] [Fintype Y] [Fintype E]
    [Fintype J] [Fintype Δ] (nrm : R → ℝ) (n0 : ∀ x, 0 ≤ nrm x)
    (nsub : ∀ x y, nrm (x - y) ≤ nrm x + nrm y) (nmul : ∀ x y, nrm (x * y) ≤ nrm x * nrm y)
    (n2 : nrm 2 ≤ 2) (q : R) (Q B sl c1 : ℝ) (hq : ∀ x, q ∣ x → nrm x < Q → x = 0)
    (odd : IsCoprime q 2) (two : ∀ x : R, 2 * x = 0 → x = 0)
    (lam : R) (δ : X × Y → E → J → Δ → R)
    (hδ : ∀ x a j b b', b ≠ b' → ∃ κ, κ * (δ x a j b - δ x a j b') = lam ∧ nrm κ ≤ sl) (sl0 : 0 ≤ sl)
    (hQ : 4 * B * (nrm lam + sl * c1) < Q)
    (π : S → R →+* F) (π2 : (2 : F) = 0) (πker : ∀ x, (∀ s, π s x = 0) → 2 ∣ x)
    (ev : X → F) (hev : Function.Injective ev) (Bp : E → F[X]) (Lp : J → F[X]) (d : ℕ)
    (dB : ∀ a, (Bp a).natDegree ≤ d) (dL : ∀ j, (Lp j).natDegree ≤ d)
    (ind : ∀ s (y : E → R) (u : J → R), ∑ a, C (π s (y a)) * Bp a + ∑ j, C (π s (u j)) * Lp j = 0 →
      (∀ a, π s (y a) = 0) ∧ ∀ j, π s (u j) = 0)
    (m : X × Y → E → J → R) (φm : G → E → R) (φ : G → J → R)
    (Acc : (X × Y) × (E → J → Δ) → Prop) (v : (X × Y) × (E → J → Δ) → G → E → R)
    (hacc : ∀ ω, Acc ω →
      (∀ g a, nrm (v ω g a) ≤ B ∧ q ∣ v ω g a - (φm g a + ∑ j, (m ω.1 a j + 2 * δ ω.1 a j (ω.2 a j)) * φ g j)) ∧
      (∀ a, ∑ j, nrm (m ω.1 a j + 2 * δ ω.1 a j (ω.2 a j)) ≤ c1) ∧
      ∀ s j, ∑ a, π s (m ω.1 a j + 2 * δ ω.1 a j (ω.2 a j)) * (Bp a).eval (ev ω.1.1) = (Lp j).eval (ev ω.1.1)) :
    (univ.filter Acc).card * Fintype.card Δ ^ Fintype.card E ≤ Fintype.card ((X × Y) × (E → J → Δ)) ∨
    (univ.filter Acc).card * Fintype.card X ≤ d * Fintype.card ((X × Y) × (E → J → Δ)) ∨
    ∃ (W : G → J → R) (Ym : G → E → R),
      (∀ g j, q ∣ W g j - lam * φ g j ∧ nrm (2 * W g j) ≤ sl * (2 * B)) ∧
      (∀ g a, q ∣ Ym g a - lam * φm g a ∧ 2 * nrm (2 * Ym g a) < Q) ∧
      ∀ ω, Acc ω → ∀ g s, π s lam * ∑ a, π s (v ω g a) * (Bp a).eval (ev ω.1.1) =
        (∑ a, C (π s (Ym g a)) * Bp a + ∑ j, C (π s (W g j)) * Lp j).eval (ev ω.1.1) := by
  by_cases hne : ∃ ω, Acc ω
  swap
  · left; push Not at hne; simp [hne]
  obtain ⟨ω0, h0⟩ := hne
  by_cases hs : ∀ g j, ∃ u, q ∣ u - 2 * lam * φ g j ∧ nrm u ≤ sl * (2 * B)
  swap
  · left
    push Not at hs
    obtain ⟨g, j, hs⟩ := hs
    refine count_col Acc j fun x ε ε' a1 a2 off a => ?_
    by_contra hc
    obtain ⟨κ, k1, k2⟩ := hδ x a j _ _ hc
    obtain ⟨b1, d1⟩ := (hacc _ a1).1 g a
    obtain ⟨b2, d2⟩ := (hacc _ a2).1 g a
    dsimp only at d1 d2
    have e : ∑ i, (m x a i + 2 * δ x a i (ε a i)) * φ g i - ∑ i, (m x a i + 2 * δ x a i (ε' a i)) * φ g i =
        2 * (δ x a j (ε a j) - δ x a j (ε' a j)) * φ g j := by
      rw [← sum_sub_distrib, sum_eq_single j]
      · ring
      · intro i _ hi; rw [off a i hi, sub_self]
      · simp
    refine absurd (hs (κ * (v (x, ε) g a - v (x, ε') g a)) ?_) (not_lt.2 ?_)
    · convert (dvd_sub d1 d2).mul_left κ using 1
      rw [← k1]; linear_combination κ * e
    · exact (nmul _ _).trans (mul_le_mul k2 ((nsub _ _).trans (by linarith)) (n0 _) sl0)
  right
  choose u hu using hs
  set c := fun (ω : (X × Y) × (E → J → Δ)) a j => m ω.1 a j + 2 * δ ω.1 a j (ω.2 a j) with hc
  set Y2 := fun ω g a => 2 * lam * v ω g a - ∑ j, c ω a j * u g j with hY
  have nsum : ∀ (x : R) (f : J → R) (t : Finset J), nrm (x - ∑ j ∈ t, f j) ≤ nrm x + ∑ j ∈ t, nrm (f j) := by
    intro x f t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [sum_insert ha, sum_insert ha, show x - (f a + ∑ j ∈ t, f j) = x - ∑ j ∈ t, f j - f a by ring]
      linarith [nsub (x - ∑ j ∈ t, f j) (f a)]
  have pY : ∀ ω, Acc ω → ∀ g a, q ∣ Y2 ω g a - 2 * lam * φm g a ∧ 2 * nrm (Y2 ω g a) < Q := by
    intro ω h g a
    obtain ⟨⟨b1, d1⟩, l1⟩ := And.intro ((hacc ω h).1 g a) ((hacc ω h).2.1 a)
    have B0 : 0 ≤ B := (n0 _).trans b1
    constructor
    · convert dvd_sub (d1.mul_left (2 * lam)) (dvd_sum (s := univ) fun j _ => (hu g j).1.mul_left (c ω a j)) using 1
      have : ∑ j, c ω a j * (u g j - 2 * lam * φ g j) = ∑ j, c ω a j * u g j - 2 * lam * ∑ j, c ω a j * φ g j := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this]; simp only [hY, hc]; ring
    · have t1 := nsum (2 * lam * v ω g a) (fun j => c ω a j * u g j) univ
      have t2 : nrm (2 * lam * v ω g a) ≤ 2 * nrm lam * B :=
        (nmul _ _).trans (mul_le_mul ((nmul _ _).trans (mul_le_mul_of_nonneg_right n2 (n0 _))) b1 (n0 _)
          (mul_nonneg (by norm_num) (n0 _)))
      have t3 : ∑ j, nrm (c ω a j * u g j) ≤ c1 * (sl * (2 * B)) :=
        le_trans (sum_le_sum fun j _ => (nmul _ _).trans (mul_le_mul_of_nonneg_left (hu g j).2 (n0 _)))
          (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right l1 (by positivity))
      simp only [hY]; linarith
  have eY : ∀ ω, Acc ω → ∀ g a, Y2 ω g a = Y2 ω0 g a := by
    intro ω h g a
    refine sub_eq_zero.1 (hq _ ?_ ?_)
    · convert dvd_sub (pY ω h g a).1 (pY ω0 h0 g a).1 using 1; ring
    · linarith [nsub (Y2 ω g a) (Y2 ω0 g a), (pY ω h g a).2, (pY ω0 h0 g a).2]
  have ev1 : ∀ ω, Acc ω → ∀ s (l : R) (w y : E → R) (z : J → R), (∀ a, l * w a = y a + ∑ j, c ω a j * z j) →
      π s l * ∑ a, π s (w a) * (Bp a).eval (ev ω.1.1) =
        (∑ a, C (π s (y a)) * Bp a + ∑ j, C (π s (z j)) * Lp j).eval (ev ω.1.1) := by
    intro ω h s l w y z e
    simp only [eval_add, eval_finset_sum, eval_mul, eval_C, ← (hacc ω h).2.2 s, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← map_mul, e a, map_add, map_sum, add_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [map_mul]; simp only [hc]; ring
  by_cases hz : ∀ g s, ∑ a, C (π s (Y2 ω0 g a)) * Bp a + ∑ j, C (π s (u g j)) * Lp j = 0
  swap
  · left
    push Not at hz
    obtain ⟨g, s, hz⟩ := hz
    refine count_root ev hev _ hz d ?_ Acc fun ω h => ?_
    · refine natDegree_add_le_of_degree_le ?_ ?_ <;>
        refine natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans ?_
      exacts [dB a, dL a]
    · rw [← ev1 ω h s (2 * lam) (v ω g) _ _ fun a => by rw [← eY ω h g a]; simp only [hY]; ring]
      simp [map_ofNat, π2]
  right
  choose Ym hYm using fun g a => πker (Y2 ω0 g a) fun s => (ind s _ _ (hz g s)).1 a
  choose W hW using fun g j => πker (u g j) fun s => (ind s _ _ (hz g s)).2 j
  refine ⟨W, Ym, fun g j => ⟨odd.dvd_of_dvd_mul_left ?_, hW g j ▸ (hu g j).2⟩,
    fun g a => ⟨odd.dvd_of_dvd_mul_left ?_, hYm g a ▸ (pY ω0 h0 g a).2⟩, fun ω h g s => ev1 ω h s _ _ _ _ fun a => ?_⟩
  · convert (hu g j).1 using 1; rw [hW]; ring
  · convert (pY ω0 h0 g a).1 using 1; rw [hYm]; ring
  · refine sub_eq_zero.1 (two _ ?_)
    have e := (eY ω h g a).trans (hYm g a)
    simp only [hY, hW] at e
    have : ∑ j, c ω a j * (2 * W g j) = 2 * ∑ j, c ω a j * W g j := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    linear_combination e + this

/-- Independence of the Z β_i X^t and the Lagrange basis, when β is free on the coefficients y (hβ). -/
lemma indep {F I J : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq J] (f : ℕ) (al : J → F)
    (hal : Function.Injective al) (β : I → F) (y : I × Fin f → F) (u : J → F)
    (hβ : ∀ t, ∑ i, y (i, t) * β i = 0 → ∀ i, y (i, t) = 0)
    (h : ∑ a, C (y a) * (Lagrange.nodal univ al * (C (β a.1) * X ^ a.2.val)) +
      ∑ j, C (u j) * Lagrange.basis univ al j = 0) : (∀ a, y a = 0) ∧ ∀ j, u j = 0 := by
  have hu : ∀ j, u j = 0 := by
    intro j
    have := congrArg (eval (al j)) h
    simp only [eval_add, eval_finset_sum, eval_mul, eval_C, Lagrange.eval_nodal_at_node (mem_univ j),
      zero_mul, mul_zero, sum_const_zero, zero_add, eval_zero] at this
    rw [sum_eq_single j (fun b _ hb => by rw [Lagrange.eval_basis_of_ne hb (mem_univ _), mul_zero]) (by simp),
      Lagrange.eval_basis_self hal.injOn (mem_univ _), mul_one] at this
    exact this
  refine ⟨fun a => hβ a.2 ?_ a.1, hu⟩
  have e : Lagrange.nodal univ al * ∑ a : I × Fin f, C (y a * β a.1) * X ^ a.2.val = 0 := by
    simp only [hu, map_zero, zero_mul, sum_const_zero, add_zero] at h
    rw [← h, mul_sum]; exact sum_congr rfl fun _ _ => by rw [map_mul]; ring
  have := congrArg (coeff · a.2.val) ((mul_eq_zero.1 e).resolve_left Lagrange.nodal_ne_zero)
  simp only [finset_sum_coeff, coeff_C_mul_X_pow, Fintype.sum_prod_type, Fin.val_inj, coeff_zero] at this
  simpa using this

open Classical in
/-- **Filtered regime, concrete.**  Densities are over all coins, filtered or not.  e = |I| f responses, k = |J| lanes, C = m ± 1, centred phases.
Third case: zw_g = Z(x) Σ_a b_a(x) (v mod 2) equals w_g(x), W = φ mod 2, Y = mask phases mod 2. -/
theorem trichotomy_filtered {F X Y I J G : Type*} [Field F] [CharP F 2] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    (f : ℕ) (q B c1 : ℤ) (odd : Odd q) (hQ : 4 * B * (1 + c1) < q) (hB : 4 * B < q)
    (al : J → F) (hal : Function.Injective al) (β : I → F)
    (hβ : ∀ y : I → ℤ, ∑ i, (y i : F) * β i = 0 → ∀ i, (y i : F) = 0)
    (ev : X → F) (hev : Function.Injective ev)
    (m : X × Y → I × Fin f → J → ℤ) (φm : G → I × Fin f → ℤ) (φ : G → J → ℤ)
    (cm : ∀ g a, 2 * |φm g a| ≤ q) (cφ : ∀ g j, 2 * |φ g j| ≤ q)
    (Acc : (X × Y) × (I × Fin f → J → Bool) → Prop) (v : (X × Y) × (I × Fin f → J → Bool) → G → I × Fin f → ℤ)
    (Cc : (X × Y) × (I × Fin f → J → Bool) → I × Fin f → J → ℤ)
    (hC : ∀ ω a j, Cc ω a j = m ω.1 a j + if ω.2 a j then 1 else -1)
    (hacc : ∀ ω, Acc ω →
      (∀ g a, |v ω g a| ≤ B ∧ q ∣ v ω g a - (φm g a + ∑ j, Cc ω a j * φ g j)) ∧
      (∀ a, ∑ j, |Cc ω a j| ≤ c1) ∧
      ∀ j, (Lagrange.nodal univ al).eval (ev ω.1.1) * ∑ a, (Cc ω a j : F) * (β a.1 * ev ω.1.1 ^ a.2.val) =
        (Lagrange.basis univ al j).eval (ev ω.1.1)) :
    (univ.filter Acc).card * 2 ^ (Fintype.card I * f) ≤ Fintype.card ((X × Y) × (I × Fin f → J → Bool)) ∨
    (univ.filter Acc).card * Fintype.card X ≤
      (Fintype.card J + f - 1) * Fintype.card ((X × Y) × (I × Fin f → J → Bool)) ∨
    ∀ ω, Acc ω → ∀ g,
      (Lagrange.nodal univ al).eval (ev ω.1.1) * ∑ a, (v ω g a : F) * (β a.1 * ev ω.1.1 ^ a.2.val) =
      (∑ j, C (φ g j : F) * Lagrange.basis univ al j +
        Lagrange.nodal univ al * ∑ a, C (φm g a : F) * (C (β a.1) * Polynomial.X ^ a.2.val)).eval (ev ω.1.1) := by
  have hC' : ∀ ω a j, m ω.1 a j - 1 + 2 * (if ω.2 a j then 1 else 0) = Cc ω a j := by
    intro ω a j; rw [hC]; split_ifs <;> ring
  have key := two_lift_trichotomy (S := Unit) (fun x : ℤ => ((|x| : ℤ) : ℝ)) (fun x => by positivity)
    (fun x y => by exact_mod_cast abs_sub x y) (fun x y => by rw [abs_mul]; push_cast; rfl)
    (by norm_num) q q B 1 c1 (fun x h1 h2 => Int.eq_zero_of_abs_lt_dvd h1 (by exact_mod_cast h2))
    (by obtain ⟨r, hr⟩ := odd; exact ⟨1, -r, by rw [hr]; ring⟩) (fun x h => by omega)
    1 (fun _ _ _ (b : Bool) => if b then 1 else 0)
    (fun _ _ _ a b h => by
      cases a <;> cases b
      · exact absurd rfl h
      · exact ⟨-1, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
      · exact absurd rfl h) zero_le_one
    (by simp only [abs_one, one_mul]; exact_mod_cast hQ)
    (fun _ => Int.castRingHom F) CharTwo.two_eq_zero
    (fun x h => (CharP.intCast_eq_zero_iff F 2 x).1 (h ())) ev hev
    (fun a : I × Fin f => Lagrange.nodal univ al * (C (β a.1) * Polynomial.X ^ a.2.val)) (Lagrange.basis univ al)
    (Fintype.card J + f - 1)
    (fun a => by
      refine natDegree_mul_le.trans ?_
      have := natDegree_C_mul_X_pow_le (β a.1) a.2.val
      have := a.2.isLt
      rw [Lagrange.natDegree_nodal, card_univ]; omega)
    (fun j => by rw [Lagrange.natDegree_basis hal.injOn (mem_univ _), card_univ]; omega)
    (fun _ y u h => indep f al hal β (fun a => (y a : F)) (fun j => (u j : F)) (fun t => hβ fun i => y (i, t)) h)
    (fun x a j => m x a j - 1) φm φ Acc v
    (fun ω h => by
      obtain ⟨h1, h2, h3⟩ := hacc ω h
      simp only [hC']
      refine ⟨fun g a => ⟨by exact_mod_cast (h1 g a).1, (h1 g a).2⟩, fun a => by exact_mod_cast h2 a, fun _ j => ?_⟩
      rw [← h3, mul_sum]
      exact sum_congr rfl fun a _ => by simp; ring)
  refine key.imp (fun h => by convert h <;> simp) (Or.imp (fun h => by convert h) ?_)
  rintro ⟨W, Ym, h1, h2, h3⟩ ω h g
  have fin : ∀ a b : ℤ, q ∣ a - 1 * b → 2 * |2 * a| < q → 2 * |b| ≤ q → a = b := by
    intro a b d l1 l2
    have := Int.eq_zero_of_abs_lt_dvd d (by
      rw [abs_mul, abs_two] at l1; rw [one_mul]; linarith [abs_sub a b, abs_nonneg a])
    omega
  have e1 : W g = φ g := funext fun j => fin _ _ (h1 g j).1 (by
    have : |2 * W g j| ≤ 1 * (2 * B) := by exact_mod_cast (h1 g j).2
    linarith) (cφ g j)
  have e2 : Ym g = φm g := funext fun a => fin _ _ (h2 g a).1 (by exact_mod_cast (h2 g a).2) (cm g a)
  have := h3 ω h g ()
  rw [e1, e2] at this
  simp only [eval_add, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eq_intCast, Int.cast_one, one_mul,
    mul_sum, eval_intCast, map_intCast] at this ⊢
  rw [add_comm]
  convert this using 2
  · ring
  · exact sum_congr rfl fun _ _ => by ring

/-- The law of C is m ± 1: odd coordinate m = 0; even coordinate m = sign σ gives 0, 0, 2, -2. -/
example : ([(1:ℤ), -1].flatMap fun σ => [σ + 1, σ - 1]) = [2, 0, 0, -2] := by decide
end LaneReading
#print axioms LaneReading.two_lift_trichotomy
#print axioms LaneReading.trichotomy_filtered
