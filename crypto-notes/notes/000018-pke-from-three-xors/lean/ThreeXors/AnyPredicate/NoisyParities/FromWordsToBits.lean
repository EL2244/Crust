import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Probability.XorLemmaForGenerators
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! # From a table of words to a table of bits

The first bit of each word of a composed generator is, up to rare errors, a sum of products of lookups
(`hasBitTable_of_wordTable`). The XOR of 2^q independent copies lowers the advantage from 1/4 to 2^-E
(`cell_of_bitTable`).

This belongs to step 3 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- A `Cell` with only one copy: a pseudorandom table of bits, each of which is a sum of R products of K lookups except
with probability 2^-z. The pointers have b bits. -/
def HasBitTable (n b K R z s c : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (_ : Nonempty W) (Y : Type) (_ : Finite Y) (_ : Nonempty Y)
    (ptr : W → V n → Fin K → V b) (T : W → Y → V n → F2) (S : Y → Fin R → Fin K → V b → F2),
    HasCirc ptr c ∧ (∀ y, HasCirc (fun w => T w y) c) ∧ Pseudorandom s ε (fun ω : W × Y => (ω.1, T ω.1 ω.2)) ∧
    ∀ w x, ((unif Y).pr fun y => T w y x ≠ ∑ t, ∏ a, S y t a (ptr w x a)) ≤ 1 / 2 ^ z

/-- The test that the words at the pointers p have the values t, times a coefficient c, is a product of G lookups. The
lookups outside the range of e are padding. -/
theorem prod_lookups_eq_indicator {Sl X : Type} [Fintype Sl] {lo G : ℕ} (e : Sl ↪ Fin G) (a₀ : Fin G) (c : F2)
    (t : Sl → X) (y : V lo → X) (p : Sl → V lo) :
    (∏ a : Fin G, ((if a₀ = a then c else 1) *
        ∏ q, if e q = a then (if y (Function.extend e p 0 a) = t q then (1 : F2) else 0) else 1)) =
      if (fun q => y (p q)) = t then c else 0 := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, ite_eq_left (mem_univ _), Finset.prod_comm]
  have one (q : Sl) :
      (∏ a : Fin G, if e q = a then (if y (Function.extend e p 0 a) = t q then (1 : F2) else 0) else 1) =
        if y (p q) = t q then 1 else 0 := by
    rw [Finset.prod_ite_eq, ite_eq_left (mem_univ _), e.injective.extend_apply]
  rw [Finset.prod_congr rfl fun q _ => one q]
  by_cases h : (fun q => y (p q)) = t
  · rw [ite_eq_left h, Finset.prod_eq_one fun q _ => ite_eq_left (congrFun h q), mul_one]
  · obtain ⟨q, hq⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h, Finset.prod_eq_zero (mem_univ q) (ite_eq_right hq), mul_zero]

/-- Keep the first bit of each word. A function of K words of h bits is a sum of 2^(hK) products of lookups, one for
each value of the words. -/
theorem hasBitTable_of_wordTable {n lo K h h' s c G R z : ℕ} {ε : ℝ} (H : HasWordTable n lo K h h' s c (1 / 2 ^ z) ε)
    (h0 : 0 < h') (hG : K ≤ G) (G0 : 0 < G) (hR : 2 ^ (h * K) ≤ R) : HasBitTable n lo G R z s c ε := by
  obtain ⟨W, i1, i2, i3, Sl, i5, S, i6, i7, ptr, T, Φ, few, secure, circT, circPtr, rare⟩ := H
  -- Number the lookups, and the possible values t of the words at the pointers.
  obtain ⟨e⟩ : Nonempty (Sl ↪ Fin G) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨em⟩ : Nonempty ((Sl → V h) ↪ Fin R) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ few)).trans hR)
  -- The product for t tests each word against t, and its first lookup also carries the first bit of Φ at t.
  let o : Fin h' := ⟨0, h0⟩
  let S0 (y : (V lo → V h) × S) (t : Sl → V h) (a : Fin G) (v : V lo) : F2 :=
    (if (⟨0, G0⟩ : Fin G) = a then Φ y.2 t o else 1) * ∏ q, if e q = a then (if y.1 v = t q then (1 : F2) else 0) else 1
  refine ⟨W, i1, i2, i3, (V lo → V h) × S, inferInstance, inferInstance, fun w x => Function.extend e (ptr w x) 0,
    fun w y x => T w y.1 y.2 x o, fun y => Function.extend em (S0 y) 0, ?_, fun y => ?_, ?_, fun w x => ?_⟩
  -- Padding the pointers and keeping the first bits are projections, so they cost no gates and no advantage.
  · have pr : IsProj fun (Q : V n → Sl → V lo) (x : V n) (a : Fin G) => Function.extend e (Q x) 0 a := by
      refine IsProj.pi fun x => IsProj.pi fun a => ?_
      by_cases ha : ∃ σ, e σ = a
      · obtain ⟨σ, rfl⟩ := ha
        simp only [e.injective.extend_apply]
        fun_prop
      · simp only [Function.extend_apply' _ _ _ ha]
        exact IsProj.const _
    exact pr.comp_circ circPtr
  · exact IsProj.comp_circ (g := fun (q : V n → V h') (x : V n) => q x o) (by fun_prop) (circT y.1 y.2)
  · exact secure.map_proj (f := fun q : W × (V n → V h') => (q.1, fun x : V n => q.2 x o)) (by fun_prop)
      (law_pair_unif (X := fun a : W => a) (Y := fun _ (y : V n → V h') (x : V n) => y x o) law_id fun _ =>
        law_pi_unif (X := fun (_ : V n) (v : V h') => v o) fun _ => law_apply o)
  -- If the word is right, then so is its first bit, since only the product for the true values is not zero.
  · refine le_trans (Law.pr_mono _ fun y ne => ?_) (rare w x)
    refine fun eq => ne ?_
    beta_reduce
    rw [eq]
    have key : Φ y.2 (fun q => y.1 (ptr w x q)) o =
        ∑ t : Sl → V h, if (fun q => y.1 (ptr w x q)) = t then Φ y.2 t o else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
    rw [key]
    refine Fintype.sum_of_injective em em.injective _ _ (fun ρ hρ => ?_) fun t => ?_
    · beta_reduce
      rw [Function.extend_apply' (S0 y) _ _ hρ]
      exact Finset.prod_eq_zero (mem_univ ⟨0, G0⟩) rfl
    · beta_reduce
      rw [em.injective.extend_apply]
      convert (prod_lookups_eq_indicator e ⟨0, G0⟩ (Φ y.2 t o) t y.1 (ptr w x)).symm

/-- By the XOR lemma, the sum of 2^q independent copies has advantage 2^-E. The probability of an error grows by a
factor of at most 2^q. -/
theorem cell_of_bitTable {n b G R z q E K K' c c' : ℕ} (h : HasBitTable n b G R (z + q) (2 ^ K) c (1 / 4))
    (hE : E + n + q + 3 ≤ 2 ^ q) (hK : K' + 6 * E + 14 * (n + q) + 30 ≤ K) (hc : 2 ^ q * (c + 2 ^ n) ≤ c') :
    Cell n b G R (2 ^ q) z (2 ^ K') c' (1 / 2 ^ E) := by
  classical
  obtain ⟨W, i1, i2, i3, Y, i4, i5, ptr, T, S, circPtr, circT, secure, rare⟩ := h
  refine ⟨Fin (2 ^ q) → W, inferInstance, inferInstance, inferInstance, Fin (2 ^ q) → Y, inferInstance, inferInstance,
    fun w i => ptr (w i), fun w y => ∑ i, T (w i) (y i), fun y i => S (y i), ?_, fun y => ?_, ?_, fun w x => ?_⟩
  -- The circuits for the pointers and for the table run the copies side by side.
  · have := HasCirc.pi_const (δ := fun _ : Fin (2 ^ q) => V n → Fin G → V b)
        (f := fun (w : Fin (2 ^ q) → W) i => ptr (w i))
      fun i => circPtr.comp_proj (f := fun w : Fin (2 ^ q) → W => w i) (by fun_prop)
    rw [Fintype.card_fin] at this
    exact this.mono (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hc)
  · have := HasCirc.sum (β := V n → F2) (univ : Finset (Fin (2 ^ q)))
        (f := fun i (w : Fin (2 ^ q) → W) => T (w i) (y i))
      fun i _ => (circT (y i)).comp_proj (f := fun w : Fin (2 ^ q) → W => w i) (by fun_prop)
    exact this.mono (le_trans (le_of_eq (by simp)) hc)
  -- Security: write the table as a string, apply the XOR lemma, and write it as a table again.
  · obtain ⟨e⟩ : Nonempty (Fin (2 ^ n) ≃ V n) := ⟨Fintype.equivOfCardEq (by simp)⟩
    let E₀ : (V n → F2) ≃ V (2 ^ n) := Equiv.arrowCongr e.symm (.refl F2)
    have h1 : Pseudorandom (2 ^ K) (1 / 4) fun ω : W × Y => (ω.1, (fun j => T ω.1 ω.2 (e j) : V (2 ^ n))) :=
      secure.map_proj (f := fun z : W × (V n → F2) => (z.1, (fun j => z.2 (e j) : V (2 ^ n)))) (by fun_prop)
        (law_bijective ((Equiv.refl W).prodCongr E₀).bijective)
    have h2 := Pke.LocalGenerators.xor_lemma_for_generators _ _ _ (2 ^ q) (n + q) E K K' _ _
      (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega))
      (by omega) hK ((law_fst fun w : W => w).trans law_id) h1
    have h3 := h2.map_proj (f := fun z : (Fin (2 ^ q) → W) × V (2 ^ n) => (z.1, fun x : V n => z.2 (e.symm x)))
      (by fun_prop) (law_bijective ((Equiv.refl (Fin (2 ^ q) → W)).prodCongr E₀.symm).bijective)
    let E1 : (Fin (2 ^ q) → W) × (Fin (2 ^ q) → Y) ≃ (Fin (2 ^ q) → W × Y) :=
      ⟨fun p l => (p.1 l, p.2 l), fun p => (fun l => (p l).1, fun l => (p l).2), fun _ => rfl, fun _ => rfl⟩
    have h4 := h3.comp_key (law_bijective E1.bijective)
    convert h4 using 2 with ω
    refine Prod.ext rfl (funext fun x => Eq.symm ?_)
    show (∑ i : Fin (2 ^ q), fun j => T (ω.1 i) (ω.2 i) (e j)) (e.symm x) = (∑ i : Fin (2 ^ q), T (ω.1 i) (ω.2 i)) x
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Equiv.apply_symm_apply]
  -- Errors: the sum is wrong only if some copy is.
  · have one (i : Fin (2 ^ q)) :
        ((unif (Fin (2 ^ q) → Y)).pr fun y => T (w i) (y i) x ≠ ∑ t, ∏ a, S (y i) t a (ptr (w i) x a)) ≤
        1 / 2 ^ (z + q) := by
      have := rare (w i) x
      rw [← law_apply (K := fun _ : Fin (2 ^ q) => Y) i, pr_law] at this
      exact this
    refine (Law.pr_mono _ (E' := fun y => ∃ i, T (w i) (y i) x ≠ ∑ t, ∏ a, S (y i) t a (ptr (w i) x a))
        fun y ne => ?_).trans
      ((Law.pr_exists_le_card_mul_const _ one).trans (le_of_eq ?_))
    · by_contra no
      refine ne ?_
      beta_reduce
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Classical.byContradiction fun hh => no ⟨i, hh⟩
    · rw [Fintype.card_fin, pow_add]; push_cast; field_simp

end NoisyParity
