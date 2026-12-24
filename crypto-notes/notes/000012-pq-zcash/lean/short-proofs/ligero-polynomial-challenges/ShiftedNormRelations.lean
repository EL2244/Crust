import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

open Polynomial Module Finset

namespace LigeroProximity

section Filtration
variable {F : Type*} [Field F] {J ι : Type*} [Fintype J]
variable (w : J → ℕ) (x : ι → F) (y : ι → J → F)

/-- evaluation functional of a point -/
noncomputable def phi (s : ι) : (J → F[X]) →ₗ[F] F where
  toFun u := ∑ o, (u o).eval (x s) * y s o
  map_add' u u' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.mul_sum, mul_assoc]

/-- relations of shifted norm < t vanishing on S -/
noncomputable def U (S : Finset ι) (t : ℕ) : Submodule F (J → F[X]) where
  carrier := {u | (∀ o n, t + w o ≤ n → (u o).coeff n = 0) ∧ ∀ s ∈ S, phi x y s u = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun o n h => by simp [ha o n h, hb o n h], fun s hs => by simp [ha' s hs, hb' s hs]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨fun o n h => by simp [ha o n h], fun s hs => by simp [ha' s hs]⟩

lemma mem_U {S : Finset ι} {t : ℕ} {u : J → F[X]} : u ∈ U w x y S t ↔
    (∀ o n, t + w o ≤ n → (u o).coeff n = 0) ∧ ∀ s ∈ S, phi x y s u = 0 := Iff.rfl

lemma U_anti {S S' : Finset ι} (h : S ⊆ S') (t : ℕ) : U w x y S' t ≤ U w x y S t :=
  fun _ hu => ⟨hu.1, fun s hs => hu.2 s (h hs)⟩

lemma U_succ (S : Finset ι) (t : ℕ) : U w x y S t ≤ U w x y S (t+1) :=
  fun _ hu => ⟨fun o n h => hu.1 o n (by omega), hu.2⟩

noncomputable def ambEquiv (t : ℕ) :
    U w x y ∅ t ≃ₗ[F] (∀ o, degreeLT F (t + w o)) where
  toFun u o := ⟨u.1 o, by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]; exact fun n h => u.2.1 o n h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun o => (f o).1, fun o n h => by
    have := (f o).2
    rw [mem_degreeLT, degree_lt_iff_coeff_zero] at this; exact this n h, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Module.Finite F (degreeLT F n) :=
  Module.Finite.equiv (degreeLTEquiv F n).symm

instance (S : Finset ι) (t : ℕ) : FiniteDimensional F (U w x y S t) :=
  haveI : FiniteDimensional F (U w x y ∅ t) := Module.Finite.equiv (ambEquiv w x y t).symm
  Submodule.finiteDimensional_of_le (U_anti w x y (Finset.empty_subset S) t)

lemma finrank_amb (t : ℕ) :
    finrank F (U w x y ∅ t) = Fintype.card J * t + ∑ o, w o := by
  rw [(ambEquiv w x y t).finrank_eq, Module.finrank_pi_fintype]
  have : ∀ n, finrank F (degreeLT F n) = n := fun n => by
    rw [(degreeLTEquiv F n).finrank_eq]; simp
  simp [this, Finset.sum_add_distrib]

lemma finrank_split {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (A : Submodule F V) [FiniteDimensional F A] :
    finrank F (A.map f) + finrank F (A ⊓ LinearMap.ker f : Submodule F V) = finrank F A := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.finrank_map_subtype_eq A (Submodule.comap _ _), Submodule.map_comap_subtype]

/-- greedy choice of independent equations -/
lemma greedy (E : Finset ι) (t j : ℕ)
    (h : finrank F (U w x y E t) + j ≤ finrank F (U w x y ∅ t)) :
    ∃ S ⊆ E, S.card = j ∧ finrank F (U w x y S t) + j = finrank F (U w x y ∅ t) := by
  classical
  induction j with
  | zero => exact ⟨∅, by simp, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨S, hS, hc, hd⟩ := ih (by omega)
    have : ¬ U w x y S t ≤ U w x y E t := fun hle => by
      have := Submodule.finrank_mono hle; omega
    obtain ⟨u, hu, hu'⟩ := SetLike.not_le_iff_exists.1 this
    have : ∃ s ∈ E, phi x y s u ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hu' ⟨hu.1, hcon⟩
    obtain ⟨s, hs, hne⟩ := this
    have hsS : s ∉ S := fun h' => hne (hu.2 s h')
    refine ⟨insert s S, Finset.insert_subset hs hS, by rw [Finset.card_insert_of_notMem hsS, hc], ?_⟩
    have e1 : U w x y (insert s S) t = U w x y S t ⊓ LinearMap.ker (phi x y s) := by
      ext a; simp only [mem_U, Submodule.mem_inf, LinearMap.mem_ker, Finset.forall_mem_insert]; tauto
    have e2 := finrank_split (phi x y s) (U w x y S t)
    have e3 : finrank F ((U w x y S t).map (phi x y s)) = 1 := by
      have a1 := Submodule.finrank_le ((U w x y S t).map (phi x y s))
      rw [Module.finrank_self] at a1
      have a2 : finrank F ((U w x y S t).map (phi x y s)) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero]
        intro hb
        have : phi x y s u ∈ (U w x y S t).map (phi x y s) := ⟨u, hu, rfl⟩
        rw [hb] at this; exact hne ((Submodule.mem_bot F).1 this)
      omega
    rw [e1]; omega

/-- shifted leading coefficient -/
noncomputable def lead (t : ℕ) : (J → F[X]) →ₗ[F] (J → F) where
  toFun u o := (u o).coeff (t + w o)
  map_add' u u' := by ext o; simp
  map_smul' a u := by ext o; simp

noncomputable def mulX : (J → F[X]) →ₗ[F] (J → F[X]) where
  toFun u o := X * u o
  map_add' u u' := by funext o; simp [mul_add]
  map_smul' a u := by funext o; simp

noncomputable def L (S : Finset ι) (t : ℕ) : Submodule F (J → F) :=
  (U w x y S (t+1)).map (lead w t)

lemma U_ker (S : Finset ι) (t : ℕ) :
    U w x y S (t+1) ⊓ LinearMap.ker (lead w t) = U w x y S t := by
  ext u
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hu, h0⟩
    refine ⟨fun o n h => ?_, hu.2⟩
    rcases h.eq_or_lt with rfl | h
    · exact congrFun h0 o
    · exact hu.1 o n (by omega)
  · intro hu
    exact ⟨U_succ w x y S t hu, funext fun o => hu.1 o _ le_rfl⟩

lemma finrank_succ (S : Finset ι) (t : ℕ) :
    finrank F (U w x y S (t+1)) = finrank F (U w x y S t) + finrank F (L w x y S t) := by
  have := finrank_split (lead w t) (U w x y S (t+1))
  rw [U_ker] at this; unfold L; omega

lemma mulX_mem {S : Finset ι} {t : ℕ} {u : J → F[X]} (hu : u ∈ U w x y S t) :
    mulX u ∈ U w x y S (t+1) := by
  refine ⟨fun o n h => ?_, fun s hs => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show (X * u o).coeff (n+1) = 0
    rw [coeff_X_mul]; exact hu.1 o n (by omega)
  · have := hu.2 s hs
    change ∑ o, (u o).eval (x s) * y s o = 0 at this
    change ∑ o, (X * u o).eval (x s) * y s o = 0
    simp only [eval_mul, eval_X, mul_assoc, ← Finset.mul_sum, this, mul_zero]

omit [Fintype J] in
lemma lead_mulX (t : ℕ) (u : J → F[X]) : lead w (t+1) (mulX u) = lead w t u := by
  funext o
  show (X * u o).coeff (t + 1 + w o) = (u o).coeff (t + w o)
  rw [show t + 1 + w o = (t + w o) + 1 by omega, coeff_X_mul]

lemma L_mono (S : Finset ι) : Monotone (L w x y S) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨mulX u, mulX_mem w x y hu, lead_mulX w t u⟩

/-- W ↦ W + X W, iterated -/
noncomputable def Gen (W : Submodule F (J → F[X])) : ℕ → Submodule F (J → F[X])
  | 0 => W
  | n+1 => Gen W n ⊔ (Gen W n).map mulX

lemma U_step (S : Finset ι) (t : ℕ) (h : L w x y S (t+1) ≤ L w x y S t) :
    U w x y S (t+2) = U w x y S (t+1) ⊔ (U w x y S (t+1)).map mulX := by
  apply le_antisymm
  · intro u hu
    obtain ⟨u', hu', he⟩ := h ⟨u, hu, rfl⟩
    have : u - mulX u' ∈ U w x y S (t+1) := by
      rw [← U_ker]
      refine ⟨sub_mem hu (mulX_mem w x y hu'), ?_⟩
      show lead w (t+1) (u - mulX u') = 0
      rw [map_sub, lead_mulX, he, sub_self]
    exact Submodule.mem_sup.2 ⟨_, this, _, ⟨u', hu', rfl⟩, by simp⟩
  · refine sup_le (U_succ w x y S _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact mulX_mem w x y hu

lemma U_gen (S : Finset ι) (mu n : ℕ) (h : L w x y S (mu+n) ≤ L w x y S mu) :
    U w x y S (mu+n+1) = Gen (U w x y S (mu+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : L w x y S (mu+n) ≤ L w x y S mu := (L_mono w x y S (by omega)).trans h
    rw [Gen, ← ih h1]
    exact U_step w x y S (mu+n) (h.trans (L_mono w x y S (by omega)))

lemma finrank_sum (S : Finset ι) (t : ℕ) :
    finrank F (U w x y S t) = finrank F (U w x y S 0) + ∑ u ∈ range t, finrank F (L w x y S u) := by
  induction t with
  | zero => simp
  | succ t ih => rw [finrank_succ, Finset.sum_range_succ, ih]; ring

end Filtration

section Flag
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- a basis adapted to an increasing flag, with the sum of its levels -/
lemma flag_basis (L : ℕ → Submodule F V) (hL : Monotone L) (t : ℕ) :
    ∃ (s : Finset V) (m : V → ℕ), LinearIndepOn F id (s : Set V) ∧ (s : Set V) ⊆ L t ∧
      s.card = finrank F (L t) ∧ (∀ a ∈ s, a ∈ L (m a)) ∧
      ∑ a ∈ s, m a + ∑ u ∈ range (t+1), finrank F (L u) = (t+1) * s.card := by
  classical
  have key : ∀ (s : Finset V) (A : Submodule F V), LinearIndepOn F id (s : Set V) →
      (s : Set V) ⊆ A → ∃ s' : Finset V, s ⊆ s' ∧ LinearIndepOn F id (s' : Set V) ∧
        (s' : Set V) ⊆ A ∧ s'.card = finrank F A := by
    intro s A hs hA
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_linearIndepOn_id_extension hs hA
    have hfin : b.Finite := LinearIndependent.set_finite_of_isNoetherian hb4
    lift b to Finset V using hfin
    refine ⟨b, by exact_mod_cast hb2, hb4, hb1, ?_⟩
    have : Submodule.span F (b : Set V) = A :=
      le_antisymm (Submodule.span_le.2 hb1) hb3
    rw [← this, finrank_span_finset_eq_card hb4]
  induction t with
  | zero =>
    obtain ⟨s, -, h1, h2, h3⟩ := key ∅ (L 0) (by simp) (by simp)
    exact ⟨s, fun _ => 0, h1, h2, h3, fun a ha => h2 ha, by simp [h3]⟩
  | succ t ih =>
    obtain ⟨s, m, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨s', g0, g1, g2, g3⟩ := key s (L (t+1)) h1 (fun a ha => hL (Nat.le_succ t) (h2 ha))
    refine ⟨s', fun a => if a ∈ s then m a else t+1, g1, g2, g3, fun a ha => ?_, ?_⟩
    · by_cases h : a ∈ s
      · simpa [h] using h4 a h
      · simpa [h] using g2 ha
    · rw [← Finset.sum_sdiff g0, Finset.sum_range_succ _ (t+1), ← g3]
      have a1 : ∑ a ∈ s' \ s, (if a ∈ s then m a else t+1) = (s' \ s).card * (t+1) := by
        rw [Finset.sum_congr rfl (g := fun _ => t+1) (fun a ha => by
          simp [(Finset.mem_sdiff.1 ha).2])]; simp
      have a2 : ∑ a ∈ s, (if a ∈ s then m a else t+1) = ∑ a ∈ s, m a :=
        Finset.sum_congr rfl (fun a ha => by simp [ha])
      have a3 := Finset.card_sdiff_add_card_eq_card g0
      rw [a1, a2, ← a3]; nlinarith
end Flag

section Det
variable {F : Type*} [Field F] {J : Type*} [Fintype J] [DecidableEq J]

lemma coeff_prod_top {α : Type*} (s : Finset α) (f : α → F[X]) (n : α → ℕ)
    (h : ∀ a, (f a).natDegree ≤ n a) :
    (∏ a ∈ s, f a).natDegree ≤ ∑ a ∈ s, n a ∧
    (∏ a ∈ s, f a).coeff (∑ a ∈ s, n a) = ∏ a ∈ s, (f a).coeff (n a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨natDegree_mul_le.trans (add_le_add (h a) ih.1),
      by rw [coeff_mul_add_eq_of_natDegree_le (h a) ih.1, ih.2]⟩

lemma det_top (B : Matrix J J F[X]) (m w : J → ℕ) (h : ∀ i j, (B i j).natDegree ≤ m i + w j) :
    B.det.natDegree ≤ ∑ i, m i + ∑ j, w j ∧
    B.det.coeff (∑ i, m i + ∑ j, w j) = (Matrix.of fun i j => (B i j).coeff (m i + w j)).det := by
  have hs : ∀ σ : Equiv.Perm J, ∑ i, (m (σ i) + w i) = ∑ i, m i + ∑ j, w j := fun σ => by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ m]
  have hp := fun σ : Equiv.Perm J =>
    coeff_prod_top Finset.univ (fun i => B (σ i) i) (fun i => m (σ i) + w i) (fun i => h _ _)
  simp only [hs] at hp
  rw [Matrix.det_apply', Matrix.det_apply']
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]; exact (hp σ).1
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← C_eq_intCast, coeff_C_mul, (hp σ).2]; rfl

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Cramer minors of r rows of length r+1 whose shifted leading vectors are independent. -/
lemma minors (w : Option R → ℕ) (b : R → Option R → F[X]) (m : R → ℕ)
    (hb : ∀ i o, (b i o).natDegree ≤ m i + w o)
    (hli : LinearIndependent F (fun i o => (b i o).coeff (m i + w o))) :
    ∃ q : Option R → F[X], (∃ o, q o ≠ 0) ∧
      (∀ o, q o ≠ 0 → w o + (q o).natDegree ≤ ∑ i, m i + ∑ j, w j) ∧
      ∀ (a : F) (y : Option R → F), y ≠ 0 → (∀ i, ∑ o, (b i o).eval a * y o = 0) →
        ∀ o o', (q o).eval a * y o' = (q o').eval a * y o := by
  let B : Matrix (Option R) (Option R) F[X] := Matrix.of fun i => i.elim 0 b
  let q : Option R → F[X] := fun o => (B.updateRow none (Pi.single o 1)).det
  let m' : Option R → ℕ := fun i => i.elim 0 m
  have hm : ∑ i, m' i = ∑ i, m i := by simp [m']
  have hq : ∀ o, (B.updateRow none ((X ^ w o : F[X]) • Pi.single o 1)).det = X ^ w o * q o :=
    fun o => Matrix.det_updateRow_smul _ _ _ _
  have hd : ∀ o i j, ((B.updateRow none ((X ^ w o : F[X]) • Pi.single o 1)) i j).natDegree
      ≤ m' i + w j := by
    intro o i j
    cases i with
    | none =>
      by_cases h : j = o
      · subst h; simp [m']
      · simp [h]
    | some i => simpa [B, m'] using hb i j
  have ht := fun o => det_top _ m' w (hd o)
  simp only [hq, hm] at ht
  refine ⟨q, ?_, fun o ho => ?_, fun a y hy h0 o o' => ?_⟩
  · have : ∃ o, (Pi.single o 1 : Option R → F) ∉
        Submodule.span F (Set.range fun i o => (b i o).coeff (m i + w o)) := by
      by_contra hc; push Not at hc
      have htop : Submodule.span F (Set.range fun i o => (b i o).coeff (m i + w o)) = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun F (Option R)).span_eq, Submodule.span_le]
        rintro _ ⟨o, rfl⟩; simpa using hc o
      have := finrank_span_eq_card hli
      rw [htop] at this; simp at this
    obtain ⟨o, ho⟩ := this
    refine ⟨o, fun h0 => ?_⟩
    have h2 := (ht o).2
    rw [h0, mul_zero, coeff_zero] at h2
    have li := hli.option ho
    have : (Matrix.of fun i j => ((B.updateRow none ((X ^ w o : F[X]) • Pi.single o 1)) i j).coeff
        (m' i + w j)).row = fun i => Option.casesOn' i (Pi.single o 1 : Option R → F)
          (fun i o => (b i o).coeff (m i + w o)) := by
      funext i j
      cases i with
      | none =>
        by_cases h : j = o
        · subst h; simp [m', Matrix.row]
        · simp [h, Matrix.row]
      | some i => simp [B, m', Matrix.row]
    rw [← this, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, ← h2] at li
    exact not_isUnit_zero li
  · have := (ht o).1
    rwa [natDegree_mul (by simp) ho, natDegree_X_pow] at this
  · let Ba : Matrix (Option R) (Option R) F := B.map (evalRingHom a)
    have he : ∀ o, (q o).eval a = (Ba.updateRow none (Pi.single o 1)).det := fun o => by
      have := (evalRingHom a).map_det (B.updateRow none (Pi.single o 1))
      rw [coe_evalRingHom] at this
      rw [this]; congr 1
      ext i j
      cases i with
      | none => by_cases h : j = o <;> simp [h]
      | some i => simp [Ba]
    have hz : (Ba.updateRow none (y o' • (Pi.single o 1 : Option R → F) +
        (- y o) • (Pi.single o' 1 : Option R → F))).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨y, hy, ?_⟩
      funext i
      cases i with
      | none =>
        show (Ba.updateRow none _ none) ⬝ᵥ y = 0
        rw [Matrix.updateRow_self, add_dotProduct, smul_dotProduct, smul_dotProduct]
        simp [mul_comm]
      | some i => simpa [Ba, B, Matrix.mulVec, dotProduct] using h0 i
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      ← he, ← he] at hz
    linear_combination hz
end Det

section Structure
variable {F : Type*} [Field F] [DecidableEq F] {ι R : Type*} [Fintype R]

lemma seq_stab (δ : ℕ → ℕ) (hδ : Monotone δ) (e' sig : ℕ)
    (h : ∑ u ∈ range (e'+1), δ u + sig = (e'+1) * δ e') :
    δ (min sig e') = δ e' ∧
    ∑ u ∈ range (min sig e' + 1), δ u + sig = (min sig e' + 1) * δ e' := by
  rcases le_total e' sig with hle | hle
  · rw [min_eq_right hle]; exact ⟨rfl, h⟩
  · rw [min_eq_left hle]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show sig + n + 1 = (sig + 1) + n by ring, Finset.sum_range_add] at h
    have a1 : ∑ u ∈ range (sig+1), δ u ≤ (sig+1) * δ sig := by
      have := Finset.sum_le_card_nsmul (range (sig+1)) δ (δ sig)
        (fun u hu => hδ (by have := mem_range.1 hu; omega))
      simpa using this
    have a2 : ∑ u ∈ range n, δ (sig+1+u) ≤ n * δ (sig+n) := by
      have := Finset.sum_le_card_nsmul (range n) (fun u => δ (sig+1+u)) (δ (sig+n))
        (fun u hu => hδ (by have := mem_range.1 hu; omega))
      simpa using this
    have a3 : n * δ sig ≤ ∑ u ∈ range n, δ (sig+1+u) := by
      have := Finset.card_nsmul_le_sum (range n) (fun u => δ (sig+1+u)) (δ sig)
        (fun u hu => hδ (by omega))
      simpa using this
    have a4 : δ sig ≤ δ (sig+n) := hδ (by omega)
    have a5 : δ sig = δ (sig+n) := by
      by_contra hne
      have : δ sig + 1 ≤ δ (sig+n) := by omega
      nlinarith
    rw [a5] at a3
    exact ⟨a5, by nlinarith⟩

/-- column shifts: κ = k-1 on the g-coordinate (none), 0 on the a-coordinates -/
def wt (κ : ℕ) : Option R → ℕ := fun o => o.elim κ fun _ => 0
/-- extended point vector (-1, v) -/
def yv (v : ι → R → F) : ι → Option R → F := fun s o => o.elim (-1) (v s)

/-- coefficients of the a-part -/
noncomputable def proj (t : ℕ) : (Option R → F[X]) →ₗ[F] (R → Fin t → F) where
  toFun u i n := (u (some i)).coeff n
  map_add' u u' := by funext i n; simp
  map_smul' a u := by funext i n; simp

/-- the relaxed (rational) opening on the set E; κ = k-1 -/
def Opens (x : ι → F) (v : ι → R → F) (κ s0 : ℕ) (E : Finset ι) : Prop :=
  ∃ (p : F[X]) (g : R → F[X]), p ≠ 0 ∧ p.natDegree ≤ s0 ∧ (∀ i, (g i).natDegree ≤ s0 + κ) ∧
    ∀ s ∈ E, ∀ i, p.eval (x s) * v s i = (g i).eval (x s)

variable (x : ι → F) (v : ι → R → F) (κ : ℕ)

lemma sum_wt : ∑ o : Option R, wt κ o = κ := by simp [wt]

lemma finrank_U_le (E : Finset ι) (t : ℕ) (h : t + κ ≤ (E.image x).card) :
    finrank F (U (wt κ) x (yv v) E t) ≤ Fintype.card R * t := by
  have h1 := finrank_split (proj t) (U (wt κ) x (yv v) E t)
  have h2 : U (wt κ) x (yv v) E t ⊓ LinearMap.ker (proj t) = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, h0⟩
    have ha : ∀ i, u (some i) = 0 := fun i => by
      ext n
      by_cases hn : n < t
      · exact congrFun (congrFun h0 i) ⟨n, hn⟩
      · exact hu.1 (some i) n (by simp [wt]; omega)
    have hg : u none = 0 := by
      refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (E.image x) ?_ ?_
      · rw [degree_lt_iff_coeff_zero]
        exact fun n hn => hu.1 none n (by simp [wt]; omega)
      · intro a ha'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha'
        have := hu.2 s hs
        change ∑ o, (u o).eval (x s) * yv v s o = 0 at this
        simpa [ha, yv] using this
    show u = 0
    funext o; cases o with
    | none => exact hg
    | some i => exact ha i
  have h3 := Submodule.finrank_le ((U (wt κ) x (yv v) E t).map (proj t))
  rw [h2, finrank_bot] at h1
  have h4 : finrank F (R → Fin t → F) = Fintype.card R * t := by
    simp [Module.finrank_pi_fintype]
  omega

lemma opens_of_full (E : Finset ι) (e' s0 : ℕ) (h : s0 + κ < (E.image x).card)
    (hD : finrank F (L (wt κ) x (yv v) E e') = Fintype.card R)
    (hs : (e'+1) * Fintype.card R ≤
      ∑ u ∈ range (e'+1), finrank F (L (wt κ) x (yv v) E u) + s0) :
    Opens x v κ s0 E := by
  classical
  obtain ⟨s, m, h1, -, h3, h4, h5⟩ := flag_basis _ (L_mono (wt κ) x (yv v) E) e'
  rw [hD] at h3
  have eqv : R ≃ s := Fintype.equivOfCardEq (by simp [h3])
  have hb : ∀ i : R, ∃ u ∈ U (wt κ) x (yv v) E (m (eqv i) + 1),
      lead (wt κ) (m (eqv i)) u = eqv i := fun i => h4 _ (eqv i).2
  choose b hb1 hb2 using hb
  have hm : ∑ i, m (eqv i) ≤ s0 := by
    rw [Equiv.sum_comp eqv (fun a => m a), Finset.sum_coe_sort s m]
    rw [h3] at h5; omega
  obtain ⟨q, ⟨o, ho⟩, q2, q3⟩ := minors (wt κ) b (fun i => m (eqv i))
    (fun i o => natDegree_le_iff_coeff_eq_zero.2 fun n hn => (hb1 i).1 o n (by omega))
    (by
      have : (fun i o => (b i o).coeff (m (eqv i) + wt κ o)) = fun i => (eqv i).1 :=
        funext fun i => hb2 i
      rw [this]
      exact LinearIndependent.comp h1 eqv eqv.injective)
  rw [sum_wt] at q2
  have hv : ∀ s ∈ E, ∀ i, (q none).eval (x s) * v s i = (- q (some i)).eval (x s) := by
    intro s hs i
    have := q3 (x s) (yv v s) (fun h0 => by simpa [yv] using congrFun h0 none)
      (fun i => (hb1 i).2 s hs) none (some i)
    simpa [yv] using this
  have hdeg : ∀ i, (- q (some i)).natDegree ≤ s0 + κ := fun i => by
    rw [natDegree_neg]
    by_cases h0 : q (some i) = 0
    · simp [h0]
    · have := q2 _ h0; omega
  have hp : q none ≠ 0 := by
    intro hp
    cases o with
    | none => exact ho hp
    | some i =>
      apply ho
      rw [← neg_eq_zero]
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (E.image x) ?_ ((hdeg i).trans_lt h)
      intro a ha'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha'
      rw [← hv s hs i, hp]; simp
  refine ⟨q none, fun i => - q (some i), hp, ?_, hdeg, hv⟩
  have := q2 _ hp
  simp only [wt, Option.elim] at this; omega

/-- The case split of the bad-challenge bound (e = e'+1, N = κ+e). -/
theorem cases_of_large (E : Finset ι) (e' s0 : ℕ) (h : κ + (e'+1) + s0 < (E.image x).card) :
    Opens x v κ s0 E ∨
    (∃ S : Finset ι, S.card = κ + (e'+1) + s0 + 1 ∧
      U (wt κ) x (yv v) E (e'+1) ≤ U (wt κ) x (yv v) S (e'+1) ∧
      finrank F (U (wt κ) x (yv v) S (e'+1)) + (s0+1) = Fintype.card R * (e'+1)) ∨
    U (wt κ) x (yv v) E (e'+1) = ⊥ ∨
    ∃ (j sig : ℕ) (S : Finset ι), 1 ≤ j ∧ j < Fintype.card R ∧ j * (e'+1) + sig ≤ s0 ∧
      S.card = κ + (j+1) * (min sig e' + 1) + sig ∧
      U (wt κ) x (yv v) E (e'+1) =
        Gen (U (wt κ) x (yv v) S (min sig e' + 1)) (e' - min sig e') ∧
      finrank F (U (wt κ) x (yv v) E (e'+1)) + (j * (e'+1) + sig) = Fintype.card R * (e'+1) := by
  classical
  have amb : ∀ t, finrank F (U (wt κ) x (yv v) ∅ t) = (Fintype.card R + 1) * t + κ := fun t => by
    rw [finrank_amb, sum_wt, Fintype.card_option]
  have d0 : finrank F (U (wt κ) x (yv v) E 0) = 0 := by
    have := finrank_U_le x v κ E 0 (by omega); omega
  have dsum := fun t => finrank_sum (wt κ) x (yv v) E t
  simp only [d0, zero_add] at dsum
  have hLm := L_mono (wt κ) x (yv v) E
  have hfull := opens_of_full x v κ E e' s0 (by omega)
  have hbig := finrank_U_le x v κ E (e'+1+(s0+1)) (by omega)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, ∀ u, finrank F (L (wt κ) x (yv v) E u) = δ u := ⟨_, fun _ => rfl⟩
  have hmono : Monotone δ := fun a b hab => by
    rw [← hδ, ← hδ]; exact Submodule.finrank_mono (hLm hab)
  simp only [hδ] at dsum hfull
  set r := Fintype.card R
  by_cases c1 : finrank F (U (wt κ) x (yv v) E (e'+1)) + (s0+1) ≤ r * (e'+1)
  · obtain ⟨S, hS, hc, hd⟩ := greedy (wt κ) x (yv v) E (e'+1) (κ + (e'+1) + s0 + 1)
      (by rw [amb]; nlinarith)
    rw [amb] at hd
    exact Or.inr (Or.inl ⟨S, hc, U_anti _ _ _ hS _, by nlinarith⟩)
  have hD : δ e' ≤ r := by
    by_contra hc
    rw [dsum, Finset.sum_range_add, ← dsum] at hbig
    have a3 : (s0+1) * (r+1) ≤ ∑ u ∈ range (s0+1), δ (e'+1+u) := by
      have := Finset.card_nsmul_le_sum (range (s0+1)) (fun u => δ (e'+1+u)) (r+1)
        (fun u hu => by have := hmono (show e' ≤ e'+1+u by omega); omega)
      simpa using this
    nlinarith
  have a1 : ∑ u ∈ range (e'+1), δ u ≤ (e'+1) * δ e' := by
    have := Finset.sum_le_card_nsmul (range (e'+1)) δ (δ e')
      (fun u hu => hmono (by have := mem_range.1 hu; omega))
    simpa using this
  rcases hD.eq_or_lt with hD | hD
  · exact Or.inl (hfull hD (by rw [dsum] at c1; nlinarith))
  by_cases c2 : δ e' = 0
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [← Submodule.finrank_eq_zero, dsum]; rw [c2] at a1; omega
  obtain ⟨sig, hsig⟩ := Nat.exists_eq_add_of_le a1
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hD.le
  obtain ⟨b1, b2⟩ := seq_stab δ hmono e' sig hsig.symm
  have hmu : min sig e' ≤ e' := min_le_right _ _
  generalize hmu' : min sig e' = mu at *
  have hrho : finrank F (U (wt κ) x (yv v) E (e'+1)) + (j * (e'+1) + sig) = r * (e'+1) := by
    rw [dsum, hj]; nlinarith
  have hcod : finrank F (U (wt κ) x (yv v) E (mu+1)) + (κ + (j+1) * (mu + 1) + sig) =
      finrank F (U (wt κ) x (yv v) ∅ (mu+1)) := by
    rw [amb, dsum, hj]; nlinarith
  obtain ⟨S, hS, hc, hd⟩ := greedy (wt κ) x (yv v) E (mu+1) _ hcod.le
  have hUS : U (wt κ) x (yv v) E (mu+1) = U (wt κ) x (yv v) S (mu+1) :=
    Submodule.eq_of_le_of_finrank_eq (U_anti _ _ _ hS _) (by omega)
  have hLe : L (wt κ) x (yv v) E mu = L (wt κ) x (yv v) E e' :=
    Submodule.eq_of_le_of_finrank_eq (hLm hmu) (by rw [hδ, hδ, b1])
  refine Or.inr (Or.inr (Or.inr ⟨j, sig, S, by omega, by omega, by omega, ?_, ?_, hrho⟩))
  · rw [hmu']; exact hc
  · rw [hmu', ← hUS, ← U_gen (wt κ) x (yv v) E mu (e' - mu)
      (by rw [Nat.add_sub_cancel' hmu, hLe]), Nat.add_sub_cancel' hmu]
end Structure

section Count
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G]

open Classical in
/-- challenges lying in V ⊗ G, for V of codimension at least ρ (empty otherwise) -/
noncomputable def Ev (G : Type*) [AddCommGroup G] [Module F G] [Fintype G] {e : ℕ}
    (V : Submodule F (R → Fin e → F)) (ρ : ℕ) : Finset (R → Fin e → G) :=
  univ.filter fun c => finrank F V + ρ ≤ Fintype.card R * e ∧
    ∀ f : G →ₗ[F] F, (fun i t => f (c i t)) ∈ V

omit [DecidableEq F] in
lemma card_Ev {e : ℕ} (V : Submodule F (R → Fin e → F)) (ρ : ℕ) :
    ((Ev G V ρ).card : ℚ) ≤
      (Fintype.card G : ℚ) ^ (Fintype.card R * e) / (Fintype.card G : ℚ) ^ ρ := by
  classical
  have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  by_cases h : finrank F V + ρ ≤ Fintype.card R * e
  swap
  · have : Ev G V ρ = ∅ := by simp [Ev, h]
    rw [this]; simp only [card_empty, Nat.cast_zero]; positivity
  have : Module.Finite F G := Module.Finite.of_finite
  let b := Module.finBasis F G
  let Φ : (Ev G V ρ) → (Fin (finrank F G) → V) := fun c l =>
    ⟨fun i t => b.coord l (c.1 i t), (mem_filter.1 c.2).2.2 _⟩
  have hΦ : Function.Injective Φ := by
    intro c c' hc
    ext i t
    refine b.ext_elem fun l => ?_
    exact congrFun (congrFun (congrArg Subtype.val (congrFun hc l)) i) t
  have h1 := Fintype.card_le_of_injective Φ hΦ
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Module.card_eq_pow_finrank (K := F) (V := V), ← pow_mul, mul_comm, pow_mul,
    ← Module.card_eq_pow_finrank (K := F) (V := G)] at h1
  rw [le_div_iff₀ (by positivity)]
  have h2 : (Ev G V ρ).card * Fintype.card G ^ ρ ≤ Fintype.card G ^ (Fintype.card R * e) :=
    (Nat.mul_le_mul_right _ h1).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right Fintype.card_pos h)
  exact_mod_cast h2

lemma card_biUnion_le_q {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (g : α → ℚ) (h : ∀ a ∈ s, ((f a).card : ℚ) ≤ g a) :
    ((s.biUnion f).card : ℚ) ≤ ∑ a ∈ s, g a := by
  have : ((s.biUnion f).card : ℚ) ≤ ∑ a ∈ s, ((f a).card : ℚ) := by
    exact_mod_cast Finset.card_biUnion_le
  exact this.trans (Finset.sum_le_sum h)

open Classical in
/-- E(z): the points where z(x) = Σ_i c_i(x) v_i. The polynomials z and c_i have coefficients in
the F-vector space G (an extension field, or η copies of F) and are given by coefficient lists. -/
noncomputable def agree (x : ι → F) (v : ι → R → F) {e N : ℕ}
    (c : R → Fin e → G) (z : Fin N → G) : Finset ι :=
  univ.filter fun s => ∑ t : Fin N, x s ^ (t : ℕ) • z t =
    ∑ i, v s i • ∑ t : Fin e, x s ^ (t : ℕ) • c i t

omit [Fintype F] [DecidableEq F] [DecidableEq R] [Fintype G] in
lemma mem_proj (x : ι → F) (v : ι → R → F) (κ e : ℕ) (c : R → Fin e → G) (z : Fin (κ + e) → G)
    (f : G →ₗ[F] F) :
    (fun i t => f (c i t)) ∈ (U (wt κ) x (yv v) (agree x v c z) e).map (proj e) := by
  classical
  have hc : ∀ {N : ℕ} (a : Fin N → F) (n : ℕ), N ≤ n →
      (∑ t : Fin N, monomial (t : ℕ) (a t)).coeff n = 0 := by
    intro N a n hn
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun t _ => by
      rw [coeff_monomial, ite_eq_right (by have := t.2; omega)]
  refine ⟨fun o => o.elim (∑ t : Fin (κ+e), monomial (t : ℕ) (f (z t)))
    (fun i => ∑ t : Fin e, monomial (t : ℕ) (f (c i t))), ⟨fun o n hn => ?_, fun s hs => ?_⟩, ?_⟩
  · cases o with
    | none => exact hc _ n (by simp [wt] at hn; omega)
    | some i => exact hc _ n (by simpa [wt] using hn)
  · have h := congrArg f (mem_filter.1 hs).2
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change ∑ o : Option R, eval (x s) (Option.elim o _ _) * yv v s o = 0
    rw [Fintype.sum_option]
    simp only [Option.elim, yv, eval_finsetSum, eval_monomial]
    simp only [mul_comm (f _), mul_comm _ (v s _)]
    rw [h]; ring
  · funext i n
    change (∑ t : Fin e, monomial (t : ℕ) (f (c i t))).coeff n = _
    rw [finsetSum_coeff, Finset.sum_eq_single n]
    · simp
    · intro t _ ht
      rw [coeff_monomial, ite_eq_right (fun h => ht (Fin.ext h))]
    · simp

/-- error bound: one term per (j, sig), with mu = min sig (e-1), and j < r -/
def pinError (n r k e s0 : ℕ) (Q : ℚ) : ℚ :=
  (n.choose (k + e - 1 + s0 + 1)) / Q ^ (s0 + 1) + 1 / Q ^ (r * e) +
  ∑ js ∈ (Ico 1 r ×ˢ range (s0 + 1)).filter (fun js => js.1 * e + js.2 ≤ s0),
    (n.choose (k - 1 + (js.1 + 1) * (min js.2 (e - 1) + 1) + js.2)) / Q ^ (js.1 * e + js.2)

open Classical in
/-- bad challenges: some response z has large agreement but no rational opening -/
noncomputable def Bad (G : Type*) [AddCommGroup G] [Module F G] [Fintype G]
    (x : ι → F) (v : ι → R → F) (k e s0 : ℕ) : Finset (R → Fin e → G) :=
  univ.filter fun c => ∃ z : Fin (k - 1 + e) → G,
    k + e - 1 + s0 < ((agree x v c z).image x).card ∧ ¬ Opens x v (k - 1) s0 (agree x v c z)

/-- **Bad-challenge bound**. -/
theorem bad_challenge_le (x : ι → F) (v : ι → R → F) (k e s0 : ℕ) (hk : 1 ≤ k) (he : 1 ≤ e) :
    ((Bad G x v k e s0).card : ℚ) / Fintype.card (R → Fin e → G) ≤
      pinError (Fintype.card ι) (Fintype.card R) k e s0 (Fintype.card G) := by
  classical
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hN : κ + 1 + (e' + 1) - 1 = κ + (e' + 1) := by omega
  let A1 : Finset (R → Fin (e'+1) → G) := (powersetCard (κ + (e'+1) + s0 + 1) univ).biUnion
    fun S => Ev G ((U (wt κ) x (yv v) S (e'+1)).map (proj (e'+1))) (s0+1)
  let A2 : Finset (R → Fin (e'+1) → G) := Ev (F := F) G ⊥ (Fintype.card R * (e'+1))
  let A3 : Finset (R → Fin (e'+1) → G) :=
    ((Ico 1 (Fintype.card R) ×ˢ range (s0 + 1)).filter
      (fun js => js.1 * (e'+1) + js.2 ≤ s0)).biUnion fun js =>
    (powersetCard (κ + (js.1+1) * (min js.2 e' + 1) + js.2) univ).biUnion fun S =>
      Ev G ((Gen (U (wt κ) x (yv v) S (min js.2 e' + 1)) (e' - min js.2 e')).map (proj (e'+1)))
        (js.1 * (e'+1) + js.2)
  have hsub : Bad G x v (κ+1) (e'+1) s0 ⊆ A1 ∪ A2 ∪ A3 := by
    intro c hc
    obtain ⟨z, hz, hno⟩ := (mem_filter.1 hc).2
    rw [hN] at hz
    have hm := mem_proj x v κ (e'+1) c z
    rcases cases_of_large x v κ (agree x v c z) e' s0 hz with
      h | ⟨S, h1, h2, h3⟩ | h | ⟨j, sig, S, h1, h2, h3, h4, h5, h6⟩
    · exact absurd h hno
    · refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨S, by simp [h1], ?_⟩))
      refine mem_filter.2 ⟨mem_univ _, ?_, fun f => Submodule.map_mono h2 (hm f)⟩
      have := Submodule.finrank_map_le (proj (e'+1)) (U (wt κ) x (yv v) S (e'+1))
      omega
    · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, by simp, fun f => ?_⟩))
      have := Submodule.map_mono (f := proj (e'+1)) h.le (hm f)
      rwa [Submodule.map_bot] at this
    · refine mem_union_right _ (mem_biUnion.2 ⟨(j, sig), ?_, mem_biUnion.2 ⟨S, by simp [h4], ?_⟩⟩)
      · simp only [mem_filter, mem_product, mem_Ico, mem_range]
        exact ⟨⟨⟨h1, h2⟩, by omega⟩, h3⟩
      · refine mem_filter.2 ⟨mem_univ _, ?_, fun f => Submodule.map_mono h5.le (hm f)⟩
        have := Submodule.finrank_map_le (proj (e'+1)) (U (wt κ) x (yv v) (agree x v c z) (e'+1))
        dsimp only
        rw [← h5]; omega
  set Q : ℚ := (Fintype.card G : ℚ) with hQ
  set M : ℚ := Q ^ (Fintype.card R * (e'+1)) with hM
  have hM0 : 0 < M := by positivity
  have hS : ∀ (t ρ : ℕ) (V : Finset ι → Submodule F (R → Fin (e'+1) → F)),
      (((powersetCard t univ).biUnion fun S => Ev G (V S) ρ).card : ℚ) ≤
        ((Fintype.card ι).choose t / Q ^ ρ) * M := fun t ρ V => by
    refine (card_biUnion_le_q _ _ (fun _ => M / Q ^ ρ) fun S _ => card_Ev (V S) ρ).trans ?_
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have c1 := hS (κ + (e'+1) + s0 + 1) (s0+1)
    fun S => (U (wt κ) x (yv v) S (e'+1)).map (proj (e'+1))
  have c2 : (A2.card : ℚ) ≤ 1 / M * M := (card_Ev _ _).trans (le_of_eq (by ring))
  have c3 : (A3.card : ℚ) ≤ _ := card_biUnion_le_q _ _ _ fun js _ => hS _ _ _
  rw [← Finset.sum_mul] at c3
  have c0 : ((Bad G x v (κ+1) (e'+1) s0).card : ℚ) ≤ A1.card + A2.card + A3.card := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hc : (Fintype.card (R → Fin (e'+1) → G) : ℚ) = M := by
    simp [hM, hQ, ← pow_mul, mul_comm]
  rw [hc, div_le_iff₀ hM0, pinError, hN, add_mul, add_mul]
  exact c0.trans (add_le_add (add_le_add c1 c2) c3)
end Count

section PolyForm
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]
variable {G : Type*} [Field G] [Algebra F G] [Fintype G]

open Classical in
/-- E(z) for an extension field G/F, with honest polynomials -/
noncomputable def agreeP (x : ι → F) (v : ι → R → F) (c : R → G[X]) (z : G[X]) : Finset ι :=
  univ.filter fun s => z.eval (algebraMap F G (x s)) =
    ∑ i, (c i).eval (algebraMap F G (x s)) * algebraMap F G (v s i)

omit [Fintype F] [DecidableEq F] [Algebra F G] in
lemma card_chal (e : ℕ) :
    Nat.card (R → degreeLT G e) = Fintype.card G ^ (Fintype.card R * e) := by
  rw [Nat.card_congr (Equiv.piCongrRight fun _ => (degreeLTEquiv G e).toEquiv)]
  simp [← pow_mul, mul_comm]

/-- **Bad-challenge bound** for G/F a finite extension field, c uniform in G[X]_{<e}^r. -/
theorem bad_challenge_poly (x : ι → F) (v : ι → R → F) (k e s0 : ℕ) (hk : 1 ≤ k) (he : 1 ≤ e) :
    (Nat.card {c : R → degreeLT G e // ∃ z ∈ degreeLT G (k + e - 1),
        k + e - 1 + s0 < ((agreeP x v (fun i => (c i).1) z).image x).card ∧
        ¬ Opens x v (k - 1) s0 (agreeP x v (fun i => (c i).1) z)} : ℚ)
      / Nat.card (R → degreeLT G e) ≤
      pinError (Fintype.card ι) (Fintype.card R) k e s0 (Fintype.card G) := by
  classical
  refine le_trans ?_ (bad_challenge_le (G := G) x v k e s0 hk he)
  have hc : Nat.card (R → degreeLT G e) = Fintype.card (R → Fin e → G) := by
    rw [card_chal]; simp [← pow_mul, mul_comm]
  rw [hc]
  gcongr
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun c => ⟨fun i => degreeLTEquiv G e (c.1 i), ?_⟩) ?_
  · obtain ⟨z, hz, h⟩ := c.2
    rw [show k + e - 1 = k - 1 + e by omega] at hz
    refine mem_filter.2 ⟨mem_univ _, degreeLTEquiv G _ ⟨z, hz⟩, ?_⟩
    have : agree x v (fun i => degreeLTEquiv G e (c.1 i)) (degreeLTEquiv G _ ⟨z, hz⟩) =
        agreeP x v (fun i => (c.1 i).1) z := by
      ext s
      simp only [agree, agreeP, mem_filter, mem_univ, true_and]
      rw [eval_eq_sum_degreeLTEquiv hz]
      simp only [eval_eq_sum_degreeLTEquiv (c.1 _).2, Algebra.smul_def, map_pow, mul_comm]
    rw [this]; exact h
  · intro c c' h
    ext1; funext i
    exact (degreeLTEquiv G e).injective (congrFun (congrArg Subtype.val h) i)
end PolyForm

end LigeroProximity
#print axioms LigeroProximity.bad_challenge_le
#print axioms LigeroProximity.bad_challenge_poly
