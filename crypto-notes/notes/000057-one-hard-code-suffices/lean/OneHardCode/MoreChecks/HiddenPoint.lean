import OneHardCode.Blocks.Hard
import OneHardCode.Degree.Monomials

/-!
# Masking a polynomial everywhere but at a secret point

The reduction must mask a polynomial and hardly change its value at a point `ξ` that it does not know. For each variable it
adds noise along the multiples of both `vₓ` and `vₓ + 1`. One of the two vanishes at `ξ`. That noise does not enter the value,
so it can serve as the noise of a MinRank instance, which makes the polynomial uniform along these multiples. Together they span
all polynomials that vanish at `ξ`.

A polynomial is the list of its coefficients, and a point is the list `ψ` of its monomials. The rows of `L k` are the multiples.
This is Step 3 in the proof of Lemma 17.4.
-/

noncomputable section
namespace OneHardCode.HiddenPoint
open Complexity Matrix Fintype Function

variable {Γ K J P X Y Z : Type} [Fintype Γ] [Fintype K] [Fintype J] [AddCommGroup P] [AddCommGroup Z]
  [AddCommGroup X] [Module F2 X] [AddCommGroup Y] [Module F2 Y] (L : K → Matrix J J F2) {ε : ℝ}

/-- The combination of the multiples with the coefficients `z`. -/
def along (z : K → J → Y) (j : J) : Y := ∑ k, ∑ i, L k i j • z k i

/-- The same, using only the families of multiples that vanish at `ψ`. -/
def vanishing (ψ : J → F2) (z : K → J → Y) : J → Y := along L fun k => if L k *ᵥ ψ = 0 then z k else 0

theorem along_add (z z' : K → J → Y) : along L (z + z') = along L z + along L z' :=
  funext fun j => by simp only [along, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem vanishing_add (ψ : J → F2) (z z' : K → J → Y) : vanishing L ψ (z + z') = vanishing L ψ z + vanishing L ψ z' :=
  (congrArg (along L) (funext fun k => by by_cases h : L k *ᵥ ψ = 0 <;> simp [h])).trans (along_add L _ _)

theorem value_along (z : K → J → Y) (ψ : J → F2) : codeword (along L z) ψ = ∑ k, codeword (z k) (L k *ᵥ ψ) := by
  simp only [codeword_def, along, mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm (ψ _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem value_vanishing (z : K → J → Y) (ψ : J → F2) : codeword (vanishing L ψ z) ψ = 0 :=
  (value_along L _ ψ).trans (Finset.sum_eq_zero fun k _ => by by_cases h : L k *ᵥ ψ = 0 <;> simp [h])

/-- The families that vanish at `ψ` span all polynomials that do. The constant monomial is `j₀`. -/
def Spans [DecidableEq J] (j₀ : J) (ψ : J → F2) : Prop :=
  ∀ j, (Pi.single j 1 + ψ j • Pi.single j₀ 1 : J → F2) ∈ Submodule.span F2 {f | ∃ k i, L k *ᵥ ψ = 0 ∧ f = L k i}

variable {L} in
theorem Spans.onto [DecidableEq J] {j₀ : J} {ψ : J → F2} (h : Spans L j₀ ψ) {y : J → Y} (zero : codeword y ψ = 0) :
    ∃ z, vanishing L ψ z = y := by
  classical
  let range := (AddMonoidHom.mk' _ (vanishing_add (Y := Y) L ψ)).range
  have scalar {f} (hf : f ∈ Submodule.span F2 {f : J → F2 | ∃ k i, L k *ᵥ ψ = 0 ∧ f = L k i}) :
      ∀ v : Y, (fun j => f j • v) ∈ range := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, i, quiet, rfl⟩ := hf
      refine fun v => ⟨Pi.single k (Pi.single i v), funext fun j => ?_⟩
      exact (Finset.sum_eq_single k (by simp +contextual) (by simp)).trans (by simp [quiet, Pi.single_apply])
    | zero => exact fun v => by simp only [Pi.zero_apply, zero_smul]; exact range.zero_mem
    | add f g _ _ hf hg => exact fun v => by simpa [add_smul] using! range.add_mem (hf v) (hg v)
    | smul c f _ hf => exact fun v => by simpa [smul_smul, mul_comm] using hf (c • v)
  have : y = ∑ j, fun j' => (Pi.single j 1 + ψ j • Pi.single j₀ 1 : J → F2) j' • y j := funext fun j' => by
    rw [codeword_def] at zero
    simp [Finset.sum_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, zero]
  exact (this ▸ range.sum_mem fun j _ => scalar (h j) (y j) : y ∈ range)

/-- **The hybrid argument.** A uniform polynomial `c i`, encoded by `act A` and with noise along all multiples, absorbs a
uniform polynomial that vanishes at `ψ i`. The test `F` may know the value of `c i` at that point. -/
theorem absorbs [Finite X] [Finite Y] {α : Law P} {noise : Law (J → Y)} {act : P → X →+ Y} (linear : ∀ x, Affine fun A => act A x)
    (hard : Pseudorandom ε (α.prod (noise.prod (unif (J → X)))) (fun p => p.1) fun p j => act p.1 (p.2.2 j) + p.2.1 j)
    (ψ : Γ → J → F2) (F : (Γ → X) → P × (Γ → J → Y) → Z) (hF : ∀ v, Affine (F v)) :
    ((noise.iid (Γ × K)).bind fun n => (unif (Γ → J → X)).bind fun c => α.map fun A =>
        F (fun i => codeword (c i) (ψ i)) (A, fun i j => act A (c i j) + along L (fun k => n (i, k)) j)) ∼[card (Γ × K) * ε]
      (noise.iid (Γ × K)).bind fun n => (unif (Γ → J → X)).bind fun c => α.bind fun A => law fun U : Γ × K → J → Y =>
        F (fun i => codeword (c i) (ψ i))
          (A, fun i j => act A (c i j) + along L (fun k => n (i, k)) j + vanishing L (ψ i) (fun k => U (i, k)) j) := by
  let out (n : Γ × K → J → Y) (c : Γ → J → X) (A : P) :=
    F (fun i => codeword (c i) (ψ i)) (A, fun i j => act A (c i j) + along L (fun k => n (i, k)) j)
  have many := hard.iid (σ := fun A => A) (Y := fun A (p : (J → Y) × (J → X)) j => act A (p.2 j) + p.1 j) (Γ × K)
    fun p => .pi fun j => (linear _).add (.const _)
  rw [Law.iid, Law.pi_prod, ← unif_pi] at many
  have encoding (x : X) : Affine fun p : P × (Γ × K → J → Y) => act p.1 x := (AffineIn.refl _).fst.map (linear x)
  refine (Near.process many ((noise.iid (Γ × K)).prod (unif (Γ → J → X)))
    (fun p x => out (fun k => if L k.2 *ᵥ ψ k.1 = 0 then x.2 k else p.1 k) p.2 x.1)
    fun p => AffineIn.map (by affine [along_add]) (hF _)).congr ?_ ?_
  · -- The secrets of the instances move `c` by a polynomial that vanishes at the point.
    have moved (n n' : Γ × K → J → Y) (S : Γ × K → J → X) (c A) :
        out (fun k => if L k.2 *ᵥ ψ k.1 = 0 then fun j => act A (S k j) + n' k j else n k) c A =
          out (fun k => if L k.2 *ᵥ ψ k.1 = 0 then n' k else n k) (c + fun i => vanishing L (ψ i) fun k => S (i, k)) A := by
      refine congrArg₂ F (by simp only [Pi.add_apply, codeword_add_left, value_vanishing, add_zero])
        (congrArg _ (funext₂ fun i j => ?_))
      simp only [Pi.add_apply, map_add, add_assoc, vanishing, along, map_sum, ← Finset.sum_add_distrib, ZMod.map_smul]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => ?_)
      split_ifs <;> simp
    calc _ = ((noise.iid (Γ × K)).bind fun n => (noise.iid (Γ × K)).map fun n' k => if L k.2 *ᵥ ψ k.1 = 0 then n' k else n k).bind
          fun n => α.bind fun A => (unif (Γ × K → J → X)).bind fun S =>
            (law fun c => c + fun i => vanishing L (ψ i) fun k => S (i, k)).map fun c => out n c A := by
          reorder using exact moved _ _ _ _ _
      _ = _ := by
          rw [Law.pi_resample]
          simp only [law_add_right]
          reorder
  · refine each% (noise.iid (Γ × K)) fun n _ => each% (unif (Γ → J → X)) fun c _ => each% α fun A _ =>
      (law_shift n _).symm.trans (law_congr fun U => ?_)
    refine congrArg (F _) (congrArg _ (funext₂ fun i j => ?_))
    rw [add_assoc, vanishing, ← Pi.add_apply (along _ _), ← along_add]
    refine congrArg (_ + along L · j) (funext fun k => ?_)
    by_cases h : L k *ᵥ ψ i = 0 <;> simp [h, add_comm]

/-! ## The multiples -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- For `some (x, τ)`, the multiples of `vₓ + τ` that have degree at most `d`. For `none`, all monomials. -/
def multiples (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Option (ι × F2) → Matrix (Small ι d) (Small ι d) F2
  | none => .of fun S => Pi.single S 1
  | some (x, τ) => .of fun S => if h : (insert x S.1).card ≤ d then Pi.single ⟨_, h⟩ 1 + τ • Pi.single S 1 else 0

theorem spans_zero (j₀ : Small ι d) : Spans (multiples ι d) j₀ 0 :=
  fun j => Submodule.subset_span ⟨none, j, mulVec_zero _, by simp [multiples]; rfl⟩

/-- The multiples of the `vₓ + ξ x` span all polynomials of degree at most `d` that vanish at `ξ`. -/
theorem spans_point (ξ : ι → F2) : Spans (multiples ι d) ⟨∅, Nat.zero_le d⟩ fun S => ∏ x ∈ S.1, ξ x := by
  have quiet (x) : multiples ι d (some (x, ξ x)) *ᵥ (fun S => ∏ x ∈ S.1, ξ x) = 0 := funext fun S => by
    change dite _ _ _ ⬝ᵥ _ = (0 : F2)
    split_ifs
    · simp only [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
      rw [Finset.insert_eq, F2.prod_union, Finset.prod_singleton, F2.module_add_self]
    · exact zero_dotProduct _
  rintro ⟨S, small⟩
  induction S using Finset.induction_on with
  | empty => simp [F2.module_add_self]
  | insert x S new ih =>
    have smaller := (Finset.card_le_card (S.subset_insert x)).trans small
    convert Submodule.add_mem _ (Submodule.smul_mem _ (ξ x) (ih smaller))
      (Submodule.subset_span ⟨_, ⟨S, smaller⟩, quiet x, (dite_eq_left small).symm⟩) using 1
    simp only [Finset.prod_insert new, smul_add, mul_smul]
    cancel_pairs

end OneHardCode.HiddenPoint
