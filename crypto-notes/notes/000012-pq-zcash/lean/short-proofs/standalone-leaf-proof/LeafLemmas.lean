import Mathlib
open Polynomial Finset
namespace LeafStepLemmas
variable {K : Type*} [Field K]

theorem quad [Fintype K] [DecidableEq K] (a b c : K) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    (univ.filter fun x : K => a + b * x + c * x ^ 2 = 0).card ≤ 2 := by
  set p : K[X] := C a + C b * X + C c * X ^ 2 with hp
  have hne : p ≠ 0 := by
    intro h0; apply h
    have h1 := congrArg (fun q => q.coeff 0) h0
    have h2 := congrArg (fun q => q.coeff 1) h0
    have h3 := congrArg (fun q => q.coeff 2) h0
    simp [hp, coeff_X, coeff_C] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hd : p.natDegree ≤ 2 := by rw [hp]; compute_degree
  refine le_trans (card_le_degree_of_subset_roots (p := p) ?_) hd
  intro x hx
  have hx' : a + b * x + c * x ^ 2 = 0 := by simpa using hx
  rw [mem_roots hne]; simp [hp, IsRoot, hx']

/-- instance round: error 2/|K| -/
theorem eq_round [Fintype K] [DecidableEq K] (err t d1 d2 : K) (h : err ≠ 0) :
    (univ.filter fun x : K => err + (x + t) * d1 + (x ^ 2 + t) * d2 = 0).card ≤ 2 := by
  have := quad (err + t * d1 + t * d2) d1 d2 (by rintro ⟨a, b, c⟩; subst b c; simp at a; exact h a)
  convert this using 3 with x; ring_nf
theorem eq_ident [CharP K 2] (h0 h1 h2 t r : K) :
    ((1 + t) * h0 + t * (h0 + h1 + h2)) + (r + t) * h1 + (r ^ 2 + t) * h2 = h0 + h1 * r + h2 * r ^ 2 := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination (t * h0 + t * h1 + t * h2) * this
/-- halving round: error 2/|K| -/
theorem halve_round [Fintype K] [DecidableEq K] (err d0 d2 : K) (h : err ≠ 0) :
    (univ.filter fun r : K => r ≠ 0 ∧ err + d0 / r + r * d2 = 0).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (quad d0 err d2 (fun a => h a.2.1))
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  obtain ⟨h0, h1⟩ := hr
  field_simp at h1; linear_combination h1
theorem halve_ident {ι} [Fintype ι] (yl yh ul uh : ι → K) (r : K) (h : r ≠ 0) :
    ∑ i, (yl i + r * yh i) * (ul i + uh i / r) =
      (∑ i, yl i * ul i + ∑ i, yh i * uh i) + (∑ i, yl i * uh i) / r + r * ∑ i, yh i * ul i := by
  rw [sum_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  field_simp; ring
/-- tail round: error 1/|K| -/
theorem tail_round [Fintype K] [DecidableEq K] {ι} [Fintype ι] [DecidableEq ι] (err : K) (d u : ι → K) (h : err ≠ 0) :
    (univ.filter fun ρ : ι → K => err + ∑ i, d i * (ρ i + u i) = 0).card * Fintype.card K ≤ Fintype.card (ι → K) := by
  by_cases hd : ∀ i, d i = 0
  · simp [hd, h]
  push Not at hd
  obtain ⟨j, hj⟩ := hd
  rw [← card_univ (α := K), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => fun i => p.1 i + if i = j then p.2 else 0) (by intro _ _; simp) ?_
  rintro ⟨a, s⟩ ha ⟨b, t⟩ hb e
  simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
  have key : ∀ (a : ι → K) (s : K), ∑ i, d i * ((a i + if i = j then s else 0) + u i) = ∑ i, d i * (a i + u i) + d j * s := by
    intro a s
    have : ∀ i, d i * ((a i + if i = j then s else 0) + u i) = d i * (a i + u i) + if i = j then d j * s else 0 := by
      intro i; split_ifs with c
      · subst c; ring
      · ring
    simp [this, sum_add_distrib]
  have e' : ∀ i, (a i + if i = j then s else 0) = (b i + if i = j then t else 0) := fun i => congrFun e i
  have h1 := key a s; have h2 := key b t
  simp only [e'] at h1
  have hst : s = t := by
    apply mul_left_cancel₀ hj
    linear_combination h2 - h1 - ha.1 + hb.1
  subst hst
  ext i
  · exact add_right_cancel (e' i)
  · rfl
/-- Frobenius round: error 1/|K| -/
theorem ring_round [Fintype K] [DecidableEq K] (σ : K ≃+ K) (err d : K) (h : err ≠ 0) :
    (univ.filter fun r : K => err + d + r * σ d = 0).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  by_cases hd : d = 0
  · subst hd; simp at ha; exact absurd ha h
  · have : σ d ≠ 0 := by simpa using hd
    apply mul_right_cancel₀ this; linear_combination ha - hb
theorem ring_ident [CharP K 2] (σ : K ≃+ K) (lo hi Y rest d r : K) :
    (lo + σ hi + (rest + σ Y)) + (σ hi + σ Y + d) + r * σ.symm (σ hi + σ Y + d)
      = (lo + r * hi + r * Y + rest) + (d + r * σ.symm d) := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  simp only [map_add, AddEquiv.symm_apply_apply]
  linear_combination (σ hi + σ Y) * this
/-- packing bit equations by an F-independent family keeps a violated one visible -/
theorem pack {F ι σ : Type*} [Field F] [Algebra F K] [Fintype ι] (b : ι → K) (hb : LinearIndependent F b)
    (E : ι → MvPolynomial σ F) (h : ∑ i, MvPolynomial.C (b i) * MvPolynomial.map (algebraMap F K) (E i) = 0) (i : ι) : E i = 0 := by
  ext m
  have := congrArg (fun q : MvPolynomial σ K => q.coeff m) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
  have h2 := Fintype.linearIndependent_iff.mp hb (fun i => (E i).coeff m) (by simpa [Algebra.smul_def, mul_comm] using this) i
  simpa using h2
theorem adder (x y z c c' : ZMod 2) (h1 : c = x + y + z) (h2 : (y + z) * (x + z) + c + c' = 0) :
    x.val + y.val + c.val = z.val + 2 * c'.val := by revert x y z c c'; decide
theorem mux (e : Fin 4 → ZMod 2) (h : ∀ i k, i < k → e i * e k = 0) :
    ∃ j : Fin 5, ∀ s : Fin 5 → ZMod 2, s 0 + ∑ k, e k * (s 0 + s k.succ) = s j := by revert e; decide
/-- if the degrees stay below |E|, vanishing on E gives G + w c gM = c p z -/
theorem rank_degree_step [DecidableEq K] (G c p z gM : K[X]) (w : K) (E : Finset K) (d s u ρ t0 a : ℕ)
    (hG : G.natDegree ≤ c.natDegree + s + d) (hp : p.natDegree ≤ s) (hz : z.natDegree ≤ d) (hM : gM.natDegree ≤ s + d)
    (h1 : s + u + c.natDegree ≤ ρ) (h2 : ρ < t0) (h3 : d + t0 ≤ a) (hE : E.card + u = a)
    (hv : ∀ x ∈ E, (G + C w * (c * gM) - c * p * z).eval x = 0) : G + C w * (c * gM) = c * p * z := by
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ E hv ?_
  have a1 := natDegree_sub_le (G + C w * (c * gM)) (c * p * z)
  have a2 := natDegree_add_le G (C w * (c * gM))
  have a3 := natDegree_C_mul_le w (c * gM)
  have a4 : (c * gM).natDegree ≤ _ := natDegree_mul_le
  have a5 : (c * p * z).natDegree ≤ _ := natDegree_mul_le
  have a6 : (c * p).natDegree ≤ _ := natDegree_mul_le
  omega
/-- every h splits as X^n * a + b with deg b < n and natDegree a = natDegree h - n -/
theorem foldMask_onto (h : K[X]) (n : ℕ) : ∃ a b : K[X], h = X ^ n * a + b ∧ b.degree < n ∧ a.natDegree = h.natDegree - n := by
  refine ⟨h /ₘ X ^ n, h %ₘ X ^ n, ?_, ?_, ?_⟩
  · rw [add_comm]; exact (modByMonic_add_div h _).symm
  · simpa using degree_modByMonic_lt h (monic_X_pow (R := K) n)
  · simpa using natDegree_divByMonic h (monic_X_pow (R := K) n)
/-- in characteristic 2, Y^(e+D) a + Y^D b + Y^D (Y^e a + b) vanishes identically -/
theorem foldMask_kernel {A} [CommRing A] [CharP A 2] (Y a b : A) (e D : ℕ) :
    Y ^ (e + D) * a + Y ^ D * b + Y ^ D * (Y ^ e * a + b) = 0 := by
  have : (2 : A) = 0 := CharTwo.two_eq_zero
  linear_combination (Y ^ (e + D) * a + Y ^ D * b) * this
/-- in characteristic 2, every (o0, o1, o2) with ζ^(e+D) o0 + o1 + ζ^D o2 = 0 has the form (a, ζ^D b, ζ^e a + b) -/
theorem foldMask_plane [CharP K 2] (ζ o0 o1 o2 : K) (e D : ℕ) (h : ζ ^ (e + D) * o0 + o1 + ζ ^ D * o2 = 0) :
    ∃ a b, o0 = a ∧ o1 = ζ ^ D * b ∧ o2 = ζ ^ e * a + b := by
  have : (2 : K) = 0 := CharTwo.two_eq_zero
  refine ⟨o0, o2 + ζ ^ e * o0, rfl, ?_, ?_⟩
  · linear_combination h - (ζ ^ (e + D) * o0 + ζ ^ D * o2) * this
  · linear_combination (-(ζ ^ e * o0)) * this
theorem tri {C V W} [AddCommGroup C] [AddCommGroup V] [AddCommGroup W] (f : C →+ V × W)
    (h1 : ∀ v, ∃ c, (f c).1 = v) (h2 : ∀ w, ∃ c, f c = (0, w)) : Function.Surjective f := by
  rintro ⟨v, w⟩
  obtain ⟨c, hc⟩ := h1 v
  obtain ⟨c', hc'⟩ := h2 (w - (f c).2)
  exact ⟨c + c', by rw [map_add, hc']; ext <;> simp [hc]⟩
theorem uniform {C V} [AddCommGroup C] [AddCommGroup V] [Fintype C] [DecidableEq V] (f : C →+ V)
    (h : Function.Surjective f) (o o' v : V) :
    (univ.filter fun c => o + f c = v).card = (univ.filter fun c => o' + f c = v).card := by
  obtain ⟨c0, hc⟩ := h (o - o')
  refine card_bij' (fun c _ => c + c0) (fun c _ => c - c0) ?_ ?_ (by simp) (by simp)
  · intro c; simp only [mem_filter, mem_univ, true_and, map_add, hc]; intro e; rw [← e]; abel
  · intro c; simp only [mem_filter, mem_univ, true_and, map_sub, hc]; intro e; rw [← e]; abel
section Good
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
/-- Schur-complement step: if m ↦ c m + γ (B⁻¹ (Φ m)) is injective, so is u ↦ B u + Φ (c⁻¹ (γ u)) -/
theorem schur_inj (B : V ≃ₗ[K] V) (Φ : W →ₗ[K] V) (γ : V →ₗ[K] W) (c : W ≃ₗ[K] W)
    (h : ∀ m, c m + γ (B.symm (Φ m)) = 0 → m = 0) (u : V) (hu : B u + Φ (c.symm (γ u)) = 0) : u = 0 := by
  have e : B.symm (Φ (c.symm (γ u))) = -u := by
    rw [LinearEquiv.symm_apply_eq, map_neg]; exact eq_neg_of_add_eq_zero_right hu
  have := h (c.symm (γ u)) (by rw [e]; simp)
  rw [this] at hu; simpa using hu
theorem horner (A : Module.End K V) (φ : V) (a : K) (P : K[X]) :
    aeval A (C a + X * P) φ = a • φ + A (aeval A P φ) := by
  simp [Algebra.algebraMap_eq_smul_one]
/-- if aeval A Z is onto and the vectors A^k (φ i), k < m, span V, then the sum of aeval A (Z * g j) (φ j), with deg g j < m, reaches every y -/
theorem good {ι} [Fintype ι] [DecidableEq ι] (A : Module.End K V) (φ : ι → V) (m : ℕ) (Z : K[X])
    (hZ : Function.Surjective (aeval A Z))
    (hG : Submodule.span K (Set.range fun p : ι × Fin m => (A ^ (p.2 : ℕ)) (φ p.1)) = ⊤) (y : V) :
    ∃ g : ι → K[X], (∀ j, (g j).degree < m) ∧ ∑ j, aeval A (Z * g j) (φ j) = y := by
  obtain ⟨y', rfl⟩ := hZ y
  have : y' ∈ Submodule.span K (Set.range fun p : ι × Fin m => (A ^ (p.2 : ℕ)) (φ p.1)) := hG ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp this
  refine ⟨fun j => ∑ i : Fin m, C (c (j, i)) * X ^ (i : ℕ), fun j => degree_sum_fin_lt _, ?_⟩
  rw [← hc, Fintype.sum_prod_type, map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [map_sum, Algebra.algebraMap_eq_smul_one, LinearMap.sum_apply]
/-- in finite dimension, if every A + x with x in Q is injective, then the product of the X + x at A is onto -/
theorem vanish_onto [FiniteDimensional K V] (A : Module.End K V) (Q : Finset K) (h : ∀ x ∈ Q, ∀ u, A u + x • u = 0 → u = 0) :
    Function.Surjective (aeval A (∏ x ∈ Q, (X + C x))) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact fun v => ⟨v, by simp⟩
  | insert x Q hx ih =>
    rw [prod_insert hx, map_mul, Module.End.coe_mul]
    refine Function.Surjective.comp (LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero _).mpr fun u hu => ?_))
      (ih fun y hy => h y (mem_insert_of_mem hy))
    exact h x (mem_insert_self _ _) u (by simpa [Algebra.algebraMap_eq_smul_one] using hu)
end Good
open MvPolynomial in
/-- C del + Σ X v · P v is a nonzero polynomial whatever del is, once some P u ≠ 0 -/
theorem packed_ne_zero {υ σ : Type*} [Fintype υ] [DecidableEq υ] [DecidableEq σ] (del : K) (P : υ → MvPolynomial σ K) (u : υ) (h : P u ≠ 0) :
    (MvPolynomial.C del + ∑ v, MvPolynomial.X (Sum.inl v) * rename Sum.inr (P v) : MvPolynomial (υ ⊕ σ) K) ≠ 0 := by
  intro e
  have key : ∀ a : υ → K, MvPolynomial.C del + ∑ v, MvPolynomial.C (a v) * P v = 0 := by
    intro a
    have := congrArg (MvPolynomial.aeval (R := K) (Sum.elim (fun v => (MvPolynomial.C (a v) : MvPolynomial σ K)) MvPolynomial.X)) e
    simpa [bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] using this
  have h0 := key 0
  have h1 := key (Pi.single u 1)
  simp at h0
  rw [Finset.sum_eq_single u (by intro b _ hb; simp [hb]) (by simp)] at h1
  simp [h0] at h1
  exact h h1
/-- on a set S where M has no root, some e of degree below |S| gives M * e any values on S -/
theorem tails [DecidableEq K] (S : Finset K) (M : K[X]) (hM : ∀ x ∈ S, M.eval x ≠ 0) (v : K → K) :
    ∃ e : K[X], e.degree < S.card ∧ ∀ x ∈ S, (M * e).eval x = v x := by
  refine ⟨Lagrange.interpolate S id (fun x => v x / M.eval x), Lagrange.degree_interpolate_lt _ (Set.injOn_id _), fun x hx => ?_⟩
  have := Lagrange.eval_interpolate_at_node (v := id) (fun x => v x / M.eval x) (Set.injOn_id _) hx
  simp only [id] at this
  rw [eval_mul, this]; field_simp [hM x hx]
/-- indices run from the top coefficient down; M reaches every z -/
theorem maskrows {V W : Type*} [AddCommGroup V] [AddCommGroup W] (ξ : V → V) (Φ : W → V) (γ : V → W) (c : W ≃ W)
    (G : ℕ → V) (Q0 : V) (z : ℕ → W) :
    ∃ (M : ℕ → W) (Q : ℕ → V), Q 0 = Q0 ∧ ∀ j, Q (j + 1) = G j + Φ (M j) + ξ (Q j) ∧ γ (Q j) + c (M j) = z j := by
  let Q : ℕ → V := fun n => Nat.rec Q0 (fun j q => G j + Φ (c.symm (z j - γ q)) + ξ q) n
  exact ⟨fun j => c.symm (z j - γ (Q j)), Q, rfl, fun j => ⟨rfl, by simp⟩⟩
end LeafStepLemmas
#print axioms LeafStepLemmas.eq_round
#print axioms LeafStepLemmas.eq_ident
#print axioms LeafStepLemmas.halve_round
#print axioms LeafStepLemmas.halve_ident
#print axioms LeafStepLemmas.tail_round
#print axioms LeafStepLemmas.ring_round
#print axioms LeafStepLemmas.ring_ident
#print axioms LeafStepLemmas.pack
#print axioms LeafStepLemmas.adder
#print axioms LeafStepLemmas.rank_degree_step
#print axioms LeafStepLemmas.foldMask_onto
#print axioms LeafStepLemmas.foldMask_kernel
#print axioms LeafStepLemmas.foldMask_plane
#print axioms LeafStepLemmas.tri
#print axioms LeafStepLemmas.uniform
#print axioms LeafStepLemmas.schur_inj
#print axioms LeafStepLemmas.horner
#print axioms LeafStepLemmas.good
#print axioms LeafStepLemmas.vanish_onto
#print axioms LeafStepLemmas.mux
#print axioms LeafStepLemmas.packed_ne_zero
#print axioms LeafStepLemmas.tails
#print axioms LeafStepLemmas.maskrows
