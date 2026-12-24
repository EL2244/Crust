import CircuitBounds.Seeded.Wires
import Shared.Algebra.Codes.Independence
import Shared.Algebra.Fields.Defs
/-!
# Bits of bounded independence

The generator of Section 11.1. The key is a random polynomial of degree less than `D` over a field of characteristic 2,
and the circuit evaluates it at the input. In the paper one polynomial gives many output bits. Here each output bit has
a polynomial of its own and they share the powers of the input, which costs the same.
-/
noncomputable section
namespace CircuitBounds
open Finset

namespace Generators
variable {X F J : Type} [Field F] {n m : ℕ} {A : Set (Wire X n)}

/-! ## Arithmetic in a field of bit strings -/

theorem exists_bits (n : ℕ) : Nonempty (GaloisField 2 (n + 1) ≃+ (Fin (n + 1) → Bool)) := by
  let bit : ZMod 2 ≃+ Bool := ⟨⟨fun x => x = 1, fun b => if b then 1 else 0, by decide, by decide⟩, by decide⟩
  exact ⟨(Module.finBasisOfFinrankEq (ZMod 2) _ (GaloisField.finrank 2 n.succ_ne_zero)).equivFun.toAddEquiv.trans
    (.piCongrRight fun _ => bit)⟩

theorem build_innerProduct {u v : Fin m → Wire X n} (hu : Set.range u ⊆ A) (hv : Set.range v ⊆ A) :
    Builds (Design.free X n).Step A (21 * m + 1) {fun x α => ∑ i, u i x α * v i x α} :=
  ((Builds.range (w := fun i x α => u i x α * v i x α) fun i =>
    .gate .and (hu ⟨i, rfl⟩) (hv ⟨i, rfl⟩) trivial fun _ _ => rfl).bind fun _ _ products =>
      Builds.sum _ (fun i => products ⟨i, rfl⟩) (Design.free_allows _)).le (by rw [Fintype.card_fin]; omega)

variable (bits : F ≃+ (Fin m → Bool))

/-- The bits of a field element, as wires. -/
abbrev bitsOf (z : X → Input n → F) : Set (Wire X n) := Set.range fun i x α => bits (z x α) i

theorem map_eq_innerProduct (φ : F → Bool) (additive : ∀ y z, φ (y + z) = φ y + φ z) (z : F) :
    φ z = ∑ i, bits z i * φ (bits.symm (Pi.single i 1)) := by
  let ψ : (Fin m → Bool) →+ Bool := AddMonoidHom.mk' (fun b => φ (bits.symm b)) fun _ _ => by rw [map_add, additive]
  calc φ z = ψ (∑ i, Pi.single i (bits z i)) := by rw [univ_sum_single]; exact congrArg φ (bits.symm_apply_apply z).symm
    _ = _ := (map_sum ψ _ _).trans <| sum_congr rfl fun i _ => by
      cases bits z i
      · exact (congrArg ψ (Pi.single_zero i)).trans (map_zero ψ)
      · rfl

variable {bits} {y z : X → Input n → F}

/-- One bit of the product with a constant from the seed. -/
theorem build_scaled (hz : bitsOf bits z ⊆ A) (c : X → F) (k : Fin m) :
    Builds (Design.free X n).Step A (23 * m) {fun x α => bits (c x * z x α) k} := by
  have row := Builds.range (A := A) (w := fun i x (_ : Input n) => bits (c x * bits.symm (Pi.single i 1)) k) fun _ =>
    Builds.seed (D := .free X n) trivial fun _ _ _ => rfl
  refine ((row.bind fun _ old row => build_innerProduct (hz.trans old) row).le ?_).congr fun x α =>
    map_eq_innerProduct bits (fun z => bits (c x * z) k) (by simp [mul_add]) _
  have := k.pos
  rw [Fintype.card_fin]
  omega

theorem build_product (hy : bitsOf bits y ⊆ A) (hz : bitsOf bits z ⊆ A) :
    Builds (Design.free X n).Step A (45 * m ^ 3) (bitsOf bits fun x α => y x α * z x α) := by
  refine (Builds.range (a := 45 * m ^ 2) fun k => ?_).le (le_of_eq (by rw [Fintype.card_fin]; ring))
  have row := Builds.range fun i => build_scaled hz (fun _ => bits.symm (Pi.single i 1)) k
  refine ((row.bind fun _ old row => build_innerProduct (hy.trans old) row).le ?_).congr fun x α =>
    map_eq_innerProduct bits (fun y => bits (y * z x α) k) (by simp [add_mul]) _
  rw [Fintype.card_fin]
  nlinarith [k.pos]

theorem build_powers (hz : bitsOf bits z ⊆ A) (D : ℕ) :
    Builds (Design.free X n).Step A (D * (45 * m ^ 3)) (⋃ r : Fin D, bitsOf bits fun x α => z x α ^ r.val) := by
  refine Builds.inOrder _ fun r S old earlier => ?_
  obtain ⟨_ | r, lt⟩ := r
  · refine (Builds.range fun i => Builds.seed trivial (by simp)).le ?_
    have := Nat.le_self_pow three_ne_zero m
    rw [Fintype.card_fin]
    omega
  · simpa only [pow_succ (z _ _)] using build_product (earlier ⟨r, by omega⟩ r.lt_succ_self) (hz.trans old)

/-- One bit of the value of each of several polynomials, whose coefficients come from the seed. -/
theorem build_values [Fintype J] {D : ℕ} (hz : bitsOf bits z ⊆ A) (c : X → J → Fin D → F) (k : Fin m) :
    Builds (Design.free X n).Step A (D * (45 * m ^ 3) + Fintype.card J * (D * (23 * m) + (20 * D + 1)))
      (Set.range fun j x α => bits (∑ r, c x j r * z x α ^ r.val) k) := by
  refine (build_powers hz D).bind fun _ _ powers => .range fun j => ?_
  have terms := Builds.range fun r => build_scaled (Set.iUnion_subset_iff.1 powers r) (c · j r) k
  exact ((terms.bind fun _ _ terms => Builds.sum _ (fun r => terms ⟨r, rfl⟩) (Design.free_allows _)).le (by simp)).congr
    fun x α => by rw [map_sum, Finset.sum_apply]

/-! ## Independence -/

/-- Any `D` values of independent random polynomials are independent, because they can be prescribed by interpolation. -/
theorem polynomials_kWiseUniform {I : Type} [Finite F] [Finite J] (π : F →+ Bool) (onto : Function.Surjective π)
    {point : I → F} (distinct : Function.Injective point) (D : ℕ) :
    (law fun (c : J → Fin D → F) (p : I × J) => π (∑ r, c p.2 r * point p.1 ^ r.val)).KWiseUniform D := by
  classical
  let values : (Fin D → F) →+ I → Bool := AddMonoidHom.mk' (fun c i => π (∑ r, c r * point i ^ r.val))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, add_mul, sum_add_distrib, map_add]
  have interpolate := (Law.kWiseUniform_addMonoidHom_iff values).1 (LinearCode.kWiseUniform_map_polynomial π onto distinct D)
  refine (Law.kWiseUniform_addMonoidHom_iff (AddMonoidHom.mk' (fun (c : J → Fin D → F) (p : I × J) => values (c p.2) p.1)
    fun _ _ => funext fun p => congrFun (map_add values _ _) p.1)).2 fun T few target => ?_
  choose c hc using fun j => interpolate (T.image Prod.fst) (card_image_le.trans few) fun i => target (i, j)
  exact ⟨c, fun p mem => hc p.2 p.1 (mem_image_of_mem _ mem)⟩

end Generators

open Generators in
/-- A seeded circuit whose outputs `G j`, on all inputs together, are `D`-wise independent when the key is uniform. -/
theorem exists_independent_bits : ∃ C : ℕ, ∀ (n D : ℕ) (J : Type) [Fintype J],
    ∃ (Key : Type) (_ : Fintype Key) (_ : Nonempty Key) (G : J → Wire Key n),
      (law fun key (p : Input n × J) => G p.2 key p.1).KWiseUniform D ∧
      HasSeededCircuit (Set.range G) (C * (D + 1) * (n + 1) * ((n + 1) ^ 2 + Fintype.card J)) := by
  classical
  refine ⟨45, fun n D J _ => ?_⟩
  obtain ⟨bits⟩ := exists_bits n
  let Key := J → Fin D → GaloisField 2 (n + 1)
  let point (α : Input n) := bits.symm (Fin.cons false α)
  refine ⟨Key, inferInstance, inferInstance, fun j key α => bits (∑ r, key j r * point α ^ r.val) 0, ?_, ?_⟩
  · exact polynomials_kWiseUniform (AddMonoidHom.mk' (bits · 0) (by simp)) (fun b => ⟨bits.symm fun _ => b, by simp⟩)
      (point := point) (bits.symm.injective.comp (Fin.cons_right_injective _)) D
  · have start : HasSeededCircuit (bitsOf bits fun (_ : Key) => point) (Fintype.card (Fin (n + 1)) * 1) := .range fun i => by
      cases i using Fin.cases with
      | zero => exact .seed trivial (by simp [point])
      | succ j => exact (Builds.input j trivial).congr (by simp [point])
    refine (start.bind fun _ _ known => build_values known id 0).le ?_
    have first : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow three_ne_zero _
    have each : D * (23 * (n + 1)) + (20 * D + 1) ≤ 45 * (D + 1) * (n + 1) := by nlinarith [Nat.zero_le (D * n)]
    rw [Fintype.card_fin]
    linarith [Nat.mul_le_mul_left (Fintype.card J) each]

end CircuitBounds
