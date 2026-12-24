import Shared.Algebra.MvPolynomial.Cube
import Shared.Complexity.Circuit.Bridge

/-! # Maps of constant degree have circuits of polynomial size

Everything that the parties and the simulator compute is a polynomial of degree at most 3 in the bits that they read. -/

noncomputable section

namespace RandomizedEncodings.Protocols

open Complexity Finset

variable {ι κ τ R S : Type} [CommRing R] [CommRing S] {d : ℕ}

/-- A polynomial of degree `d` is a combination of products of `d` factors, each a variable or 1. -/
theorem exists_monomials [Fintype ι] {X : Type} {v : X → ι → R} {f : X → R} (hf : HasDegreeLEIn v f d) :
    ∃ c : (Fin d → Option ι) → R, ∀ x, f x = ∑ m, c m * ∏ l, (m l).elim 1 (v x) := by
  let monomial (d) (m : Fin d → Option ι) (x : X) : R := ∏ l, (m l).elim 1 (v x)
  have span : f ∈ Submodule.span R (Set.range (monomial d)) := by
    induction hf using HasDegreeLEIn.induction with
    | const a d =>
      rw [show (fun _ => a) = a • monomial d fun _ => none from funext fun _ => by simp [monomial]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | add f g d _ _ hf hg => exact Submodule.add_mem _ hf hg
    | mul_coord f d i _ hf =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hf
      rw [show (fun x => f x * v x i) = ∑ m, c m • monomial (d + 1) (Fin.cons (some i) m) from funext fun x => by
        simp only [← hc, Finset.sum_apply, sum_mul]
        exact sum_congr rfl fun m _ => by simp [monomial, Fin.prod_univ_succ]; ring]
      exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 span
  exact ⟨c, fun x => by simp [← hc, Finset.sum_apply, monomial]⟩

/-- On bits the monomials are 0 or 1, so additive maps do not raise the degree. -/
theorem degree_map [Fintype ι] {f : (ι → Bool) → R} (L : R →+ S) (hf : HasCubeDegreeLE f d) :
    HasCubeDegreeLE (fun x => L (f x)) d := by
  obtain ⟨c, hc⟩ := hasCubeDegreeLE_iff_exists_sum.1 hf
  exact hasCubeDegreeLE_iff_exists_sum.2 ⟨fun s => L (c s), fun x => by simp [hc, cubePoint, prod_boole, apply_ite L]⟩

theorem degree_map_pi [Fintype ι] [Fintype τ] {F : (ι → Bool) → τ → R} (L : (τ → R) →+ S)
    (hF : ∀ i, HasCubeDegreeLE (fun x => F x i) d) : HasCubeDegreeLE (fun x => L (F x)) d := by
  classical
  exact (HasDegreeLEIn.sum (I := univ) fun i _ => degree_map (L.comp (.single (fun _ => R) i)) (hF i)).congr
    fun x => by simp [← map_sum, univ_sum_single]

/-- Each output bit of `F` has degree at most `d` over `F₂`. -/
def BitsOfDegree (F : (ι → Bool) → κ → Bool) (d : ℕ) : Prop := ∀ j, HasCubeDegreeLE (fun x => F2.ofBool (F x j)) d

theorem bitsOfDegree_wiring (w : κ → ι) : BitsOfDegree (fun x j => x (w j)) 1 := fun j => hasCubeDegreeLE_bit (w j)

theorem BitsOfDegree.mono {F : (ι → Bool) → κ → Bool} {e : ℕ} (h : BitsOfDegree F d) (hde : d ≤ e) :
    BitsOfDegree F e := fun j => HasDegreeLEIn.mono (h j) hde

theorem BitsOfDegree.mapInSize [Fintype ι] [Fintype κ] {F : (ι → Bool) → κ → Bool} {M : ℕ} (h : BitsOfDegree F d)
    (hι : Fintype.card ι < M) (hκ : Fintype.card κ ≤ M) (hd : d + 2 ≤ M) : MapInSize .binary F (M ^ (d + 2)) := by
  have factor : ∀ i : Option ι, HasCirc (fun x : ι → Bool => (i.elim 1 (cubePoint x) : F2)) 0
    | none => (IsProj.const 1).hasCirc
    | some i => (IsProj.apply i).ofBool.hasCirc
  refine (MapInSize.pi (s := M ^ d * M) fun j => ?_).mono ((Nat.mul_le_mul_right _ hκ).trans_eq (by ring))
  obtain ⟨c, hc⟩ := exists_monomials (h j)
  have sum := HasCirc.sum univ fun m _ =>
    ((IsProj.const (c m)).hasCirc (s := 0)).mul (HasCirc.prod univ fun l _ => factor (m l))
  exact (sum.toBool.congr fun x => by simp only [← hc, F2.toBool_ofBool]).inSize.mono
    (Nat.mul_le_mul (by simpa using Nat.pow_le_pow_left hι d) (by simp; omega))

end RandomizedEncodings.Protocols
