import SymmetricActions.Quantum.Takes

/-! # Uniform superpositions over sets

Every ideal state of the algorithm is the uniform superposition over some set: a classical string, the superposition over
a group, an orbit state, or several of these side by side. So we can reason about sets, with no amplitudes. -/

noncomputable section
namespace SymmetricActions.Quantum
open Matrix Function Complexity Shared.Quantum

variable {I J X Y Z : Type}

open Classical in
/-- The uniform superposition over `S`. -/
def flat (S : Set X) : Ket X := fun x => ((if x ∈ S then (√S.ncard)⁻¹ else 0 : ℝ) : ℂ)

theorem flat_image {f : X → Y} (hf : Injective f) (S : Set X) : flat (f '' S) = push f (flat S) :=
  eq_push hf (fun x => by by_cases h : x ∈ S <;> simp [flat, hf.eq_iff, Set.ncard_image_of_injective S hf, h])
    fun y h => by simp [flat, h]

theorem flat_prod (S : Set X) (T : Set Y) : flat (S ×ˢ T) = tensor (flat S) (flat T) := by
  ext ⟨x, y⟩
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [flat, hx, hy, Set.ncard_prod, mul_comm]

theorem flat_singleton [DecidableEq X] (x : X) : flat {x} = ket x := by
  ext y
  by_cases h : y = x <;> simp [flat, ket_def, h]

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem flat_univ : flat (Set.univ : Set X) = uniformKet X := by
  ext
  simp [flat, uniformKet]

open Classical in
theorem sum_ite_mem (S : Set X) (c : ℝ) : ∑ x, (if x ∈ S then c else 0) = S.ncard * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset]
  simp

theorem normSq_ofReal (a : X → ℝ) : normSq (fun x => (a x : ℂ)) = ∑ x, a x ^ 2 := by simp [normSq]

theorem normSq_flat_le (S : Set X) : normSq (flat S) ≤ 1 := by
  refine (normSq_ofReal _).trans_le (le_of_eq_of_le ?_ (div_self_le_one (S.ncard : ℝ)))
  rw [div_eq_mul_inv, ← sum_ite_mem]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp

variable [Bits X] [Bits Y] [Bits Z]

/-- One circuit of `s` gates turns the superposition over `S i` into that over `T i`. -/
def Turns (p s : ℕ) (S : I → Set X) (T : I → Set Y) : Prop := Takes p s (fun i => flat (S i)) fun i => flat (T i)

namespace Turns
variable {p s t : ℕ} {S S' : I → Set X} {T T' : I → Set Y} {U : I → Set Z}

section
omit [Fintype X] [Fintype Y]

theorem mono (h : Turns p s S T) (le : s ≤ t) : Turns p t S T := Takes.mono h le

theorem symm (h : Turns p s S T) : Turns p s T S := Takes.symm h

theorem comp (h : Turns p s S T) (f : J → I) : Turns p s (fun j => S (f j)) fun j => T (f j) := Takes.comp h f

theorem congr (h : Turns p s S T) (hS : ∀ i, S i = S' i) (hT : ∀ i, T i = T' i) : Turns p s S' T' := by
  rwa [← funext hS, ← funext hT]

end

variable [Faithful X] [Faithful Y] [Faithful Z]

theorem trans (h : Turns p s S T) (h' : Turns p t T U) : Turns p (s + t) S U := Takes.trans h h'

/-- Renaming the qubits. -/
theorem rename {e : X ≃ Y} (wiring : IsWiring e) (h : ∀ i x, x ∈ S i ↔ e x ∈ T i) : Turns p 0 S T :=
  (Takes.rename wiring).congr (fun _ => rfl) fun i => (flat_image e.injective _).symm.trans <|
    congrArg flat (Set.ext (e.surjective.forall.2 fun x => e.injective.mem_set_image.trans (h i x)))

theorem swap : Turns p 0 (fun i => S i ×ˢ T i) fun i => T i ×ˢ S i := rename .comm fun _ _ => and_comm

theorem assoc : Turns p 0 (fun i => (S i ×ˢ T i) ×ˢ U i) fun i => S i ×ˢ T i ×ˢ U i := rename .assoc fun _ _ => and_assoc

/-- A register on the right is left alone. -/
theorem left (h : Turns p s S T) : Turns p s (fun i => S i ×ˢ U i) fun i => T i ×ˢ U i :=
  (Takes.superpose h (fun i => flat (U i)) (fun _ => normSq_flat_le _) fun i _ => i).congr
    (fun _ => ((flat_prod ..).trans (funext fun _ => mul_comm ..)).symm)
    fun _ => ((flat_prod ..).trans (funext fun _ => mul_comm ..)).symm

/-- A register on the left is left alone. -/
theorem right (h : Turns p s S T) : Turns p s (fun i => U i ×ˢ S i) fun i => U i ×ˢ T i :=
  ((swap.trans h.left).trans swap).mono (by omega)

theorem graph {f : X → Y} (h : HasCirc f s) : Turns p (8 * s + len Y) S fun i => (fun x => (x, f x)) '' S i :=
  (Takes.graph h).congr (fun _ => rfl) fun _ => (flat_image (fun _ _ e => congrArg Prod.fst e) _).symm

/-- A bijection is applied in place: compute the image, and erase the argument by computing it back. -/
theorem reversible {f : X → Y} {g : Y → X} (hf : HasCirc f s) (hg : HasCirc g s)
    (forth : ∀ i, ∀ x ∈ S i, f x ∈ T i ∧ g (f x) = x) (back : ∀ i, ∀ y ∈ T i, g y ∈ S i ∧ f (g y) = y) :
    Turns p (16 * s + len X + len Y) S T := by
  refine (((graph hf).trans (rename .comm fun i (x, y) => ?_)).trans (graph hg).symm).mono (by omega)
  constructor
  · rintro ⟨_, h, ⟨⟩⟩
    exact ⟨f x, (forth i x h).1, Prod.ext rfl (forth i x h).2⟩
  · rintro ⟨y', h, e⟩
    obtain rfl : y = y' := (congrArg Prod.fst e).symm
    obtain rfl : g y = x := congrArg Prod.snd e
    exact ⟨g y, (back i y h).1, Prod.ext rfl (back i y h).2⟩

/-- Hadamard gates prepare the superposition over all strings. -/
theorem all_strings (ι : Type) [Fintype ι] [DecidableEq ι] :
    Turns p (2 * Fintype.card ι) (fun _ : I => (Set.univ : Set Unit)) fun _ => (Set.univ : Set (ι → Bool)) := by
  have blank : Turns p _ (fun _ : I => (Set.univ : Set Unit)) fun _ => {fun _ : ι => false} :=
    reversible (s := 0) (IsProj.const fun _ : ι => false).hasCirc (IsProj.const ()).hasCirc (fun _ _ _ => ⟨rfl, rfl⟩)
      fun _ _ h => ⟨trivial, h.symm⟩
  refine (blank.trans (t := Fintype.card ι) ((Takes.hadamard _).congr (fun _ => rfl) fun _ => ?_)).mono (by simp; omega)
  rw [flat_univ, flat_singleton]
  convert hadamardTransform_mulVec_zeros
  unfold zeros
  congr!

/-- A set that contains nearly everything is as good as everything. -/
theorem nearly_all [Nonempty X] {S : Set X} (h : (unif X).pr (· ∉ S) ≤ (1 / 2 ^ p) ^ 2 / 2) :
    Turns p 1 (fun _ : I => (Set.univ : Set X)) fun _ => S := by
  classical
  refine Takes.of_close fun _ => ?_
  have all : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have overlap : (unif X).pr (· ∈ S) ≤ (braket (flat Set.univ) (flat S)).re := by
    rw [Law.pr, ex_unif, Finset.sum_div, braket_def, Complex.re_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ S
    · have some : (0 : ℝ) < S.ncard := by exact_mod_cast (Set.ncard_pos S.toFinite).2 ⟨x, hx⟩
      have le : (S.ncard : ℝ) ≤ Fintype.card X := by simpa using Set.ncard_mono (Set.subset_univ S)
      simp only [flat, hx, Set.mem_univ, ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re, Set.ncard_univ, Nat.card_eq_fintype_card]
      calc (1 : ℝ) / Fintype.card X = (√(Fintype.card X))⁻¹ * (√(Fintype.card X))⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt all.le, one_div]
        _ ≤ _ := by gcongr
    · simp [flat, hx]
  rw [Law.pr_not] at h
  rw [normSq_sub]
  linarith [normSq_flat_le S, normSq_flat_le (Set.univ : Set X)]

end Turns

/-- The second register is spread over `C`, and where it holds `z` the first is spread over `S z`. -/
def entangled (S : Z → Set X) (C : Set Z) : Set (X × Z) := {q | q.2 ∈ C ∧ q.1 ∈ S q.2}

open Classical in
omit [Bits X] [Bits Z] in
theorem flat_entangled (S : Z → Set X) (C : Set Z) : flat (entangled S C) = fun q =>
    let weight (z : Z) : ℝ := if z ∈ C then (S z).ncard else 0
    (((√(weight q.2) / √(∑ z, weight z) : ℝ) : ℂ) • flat (S q.2)) q.1 := by
  have total : ((entangled S C).ncard : ℝ) = ∑ z, if z ∈ C then ((S z).ncard : ℝ) else 0 := by
    rw [← mul_one (Nat.cast _), ← sum_ite_mem, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_one (Nat.cast _), ← sum_ite_mem]
    by_cases hz : z ∈ C <;> simp [entangled, hz]
  ext ⟨x, z⟩
  simp only [flat, total, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  by_cases hz : z ∈ C <;> by_cases hx : x ∈ S z <;> simp [entangled, hz, hx]
  have some : (0 : ℝ) < (S z).ncard := by exact_mod_cast (Set.ncard_pos (S z).toFinite).2 ⟨x, hx⟩
  field_simp

/-- A circuit also works on a superposition of its inputs, if another register tells which input it is. -/
theorem Turns.superpose [Faithful X] [Faithful Y] [Faithful Z] {p s : ℕ} {S : I → Set X} {T : I → Set Y}
    (h : Turns p s S T) (sizes : ∀ i, (T i).ncard = (S i).ncard) (input : J → Z → I) (C : J → Set Z) :
    Turns p s (fun j => entangled (fun z => S (input j z)) (C j)) fun j => entangled (fun z => T (input j z)) (C j) := by
  classical
  let weight (j : J) (z : Z) : ℝ := if z ∈ C j then (S (input j z)).ncard else 0
  have nonneg (j z) : 0 ≤ weight j z := by simp only [weight]; split <;> positivity
  simp only [Turns, flat_entangled, sizes]
  refine Takes.superpose h (fun j z => ((√(weight j z) / √(∑ z, weight j z) : ℝ) : ℂ)) (fun j => ?_) input
  simp only [normSq_ofReal, div_pow, Real.sq_sqrt (nonneg _ _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nonneg _ _),
    ← Finset.sum_div]
  exact div_self_le_one _

end SymmetricActions.Quantum
