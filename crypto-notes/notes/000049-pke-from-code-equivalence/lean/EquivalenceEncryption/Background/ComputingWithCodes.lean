import EquivalenceEncryption.Background.MonomialMatrices
import Shared.Complexity.PolyTime.Binary.ZMod

/-! # Linear algebra on codes takes polynomial time

`PTime e f` is the library's way to say that `f a` can be computed in polynomial time from the data `e a`, and `PDec` says the same
of a predicate. The theorems here are rules for the tactics `ptime` and `polytime`. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity LinearCode

section Basis
variable {p : OddPrime} {n : ℕ} {C D : Code p n} {X : Table p n} {v : Fin n → 𝔽 p}

/-- The reduced echelon basis, with zero rows inserted so that it is square. -/
def basis (C : Code p n) : Table p n := echelon C

theorem ofGenerator_basis (C : Code p n) : ofGenerator (basis C) = C := span_echelon C

theorem basis_mem (C : Code p n) (i : Fin n) : basis C i ∈ C := echelon_mem C i

theorem mem_iff_basis : v ∈ C ↔ ∃ x, x ᵥ* basis C = v := by
  conv_lhs => rw [← ofGenerator_basis C, ofGenerator_eq_range]
  exact Iff.rfl

theorem imageCode_eq_ofGenerator (C : Code p n) (X : Table p n) : C ⬝ X = ofGenerator (basis C * X) := by
  ext v
  rw [ofGenerator_eq_range, mem_imageCode]
  exact ⟨fun ⟨u, hu, e⟩ => (mem_iff_basis.1 hu).imp fun x hx => by simpa [← hx] using e,
    fun ⟨x, e⟩ => ⟨x ᵥ* basis C, mem_iff_basis.2 ⟨x, rfl⟩, by simpa using e⟩⟩

theorem mem_dual_iff_basis : v ∈ dual C ↔ basis C *ᵥ v = 0 := by
  conv_lhs => rw [← ofGenerator_basis C, dual_ofGenerator]
  exact Iff.rfl

theorem dual_eq_ofGenerator (C : Code p n) : dual C = ofGenerator (kernelProjection (basis C))ᵀ := by
  ext v
  rw [mem_dual_iff_basis, ofGenerator_eq_range]
  refine ⟨fun h => ⟨v, (vecMul_transpose ..).trans (kernelProjection_mulVec _ h)⟩, ?_⟩
  rintro ⟨x, rfl⟩
  rw [vecMulLinear_apply, vecMul_transpose, mulVec_mulVec, mul_kernelProjection, zero_mulVec]

theorem le_iff_basis : C ≤ D ↔ ∀ i, basis C i ∈ D :=
  ⟨fun h i => h (basis_mem C i), fun h => (ofGenerator_basis C).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 h))⟩

/-- Membership in the group, without a quantifier over permutations. -/
theorem Symmetry.contains_iff_entries {G : Symmetry} {M : Table p n} : G.Contains M ↔
    (∀ i, ∃ j, G.Allows (M i j) ∧ ∀ k, k ≠ j → M i k = 0) ∧ ∀ j, ∃ i, M i j ≠ 0 := by
  constructor
  · intro h
    obtain ⟨π, d, hd, rfl⟩ := h
    exact ⟨fun i => ⟨π i, by simp +contextual [monomialMatrix_apply, hd]⟩,
      fun j => ⟨π.symm j, by simp [monomialMatrix_apply, (hd _).ne_zero]⟩⟩
  · rintro ⟨rows, columns⟩
    choose f allowed zero using rows
    have onto : f.Surjective := fun j => (columns j).imp fun i ne => by_contra fun e => ne (zero i j (Ne.symm e))
    refine ⟨.ofBijective f (Finite.surjective_iff_bijective.1 onto), _, allowed, Matrix.ext fun i j => ?_⟩
    rw [monomialMatrix_apply]
    split_ifs with e
    exacts [congrArg (M i) e, zero i j e]

end Basis

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {n : α → ℕ}

/-! ## The field -/

@[ptime] theorem btime_prime (hp : PTime e p) : BTime e fun a => (p a).val := hp
@[ptime] theorem pfield_prime (hp : PTime e p) : PField e fun a => 𝔽 (p a) := PField.binaryCode (btime_prime hp)
@[ptime] theorem padd_prime (hp : PTime e p) : PAdd e fun a => 𝔽 (p a) := (pfield_prime hp).add
@[ptime] theorem pmul_prime (hp : PTime e p) : PMul e fun a => 𝔽 (p a) := (pfield_prime hp).mul
@[ptime] theorem pneg_prime (hp : PTime e p) : PNeg e fun a => 𝔽 (p a) := (pfield_prime hp).neg
@[ptime] theorem bounded_prime (hp : PTime e p) : Bounded e fun a => 𝔽 (p a) := (padd_prime hp).bounded

/-- The least non-negative representative of a field element, in binary. -/
@[ptime] theorem btime_val {x : ∀ a, 𝔽 (p a)} (hx : PTime e x) : BTime e fun a => (x a).val := hx

/-! ## Codes -/

variable {C D : ∀ a, Code (p a) (n a)} {X : ∀ a, Table (p a) (n a)} {v : ∀ a, Fin (n a) → 𝔽 (p a)}

@[ptime] theorem ptime_basis (hC : PTime e C) : PTime e fun a => basis (C a) := hC

@[ptime] theorem ptime_basis_row {i : ∀ a, Fin (n a)} (hC : PTime e C) (hi : PTime e i) : PTime e fun a => basis (C a) (i a) :=
  PTime.app (fun a i j => basis (C a) i j) i (ptime_basis hC).rows hi

@[ptime] theorem ptime_basis_entry {i j : ∀ a, Fin (n a)} (hC : PTime e C) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => basis (C a) (i a) (j a) :=
  PTime.app (fun a => basis (C a) (i a)) j (ptime_basis_row hC hi) hj

@[ptime] theorem bounded_code (hp : PTime e p) (hn : PTime e n) : Bounded e fun a => Code (p a) (n a) :=
  Bounded.of_codes (β := fun a => Table (p a) (n a)) (by polytime) (fun _ => basis) fun _ _ => rfl

@[ptime] theorem ptime_ofGenerator {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]
    {A : ∀ a, Matrix (ι a) (Fin (n a)) (𝔽 (p a))} (hp : PTime e p) (hn : PTime e n) (hA : PTime e A) :
    PTime e (β := fun a => Code (p a) (n a)) fun a => ofGenerator (A a) :=
  PTime.echelon (v := fun a i => A a i) (pfield_prime hp) (.fin hn) (by polytime) hA

@[ptime] theorem ptime_imageCode (hp : PTime e p) (hn : PTime e n) (hC : PTime e C) (hX : PTime e X) :
    PTime e fun a => C a ⬝ X a :=
  (ptime_ofGenerator hp hn (by polytime)).congr fun _ => imageCode_eq_ofGenerator ..

@[ptime] theorem ptime_dual (hp : PTime e p) (hn : PTime e n) (hC : PTime e C) :
    PTime e (β := fun a => Code (p a) (n a)) fun a => dual (C a) :=
  (ptime_ofGenerator hp hn (by polytime)).congr fun _ => dual_eq_ofGenerator _

@[ptime] theorem pdec_mem_code (hp : PTime e p) (hC : PTime e C) (hv : PTime e v) : PDec e fun a => v a ∈ C a :=
  (PDec.memSpan (v := fun a i => basis (C a) i) (pfield_prime hp) hC hv).congr fun a =>
    (SetLike.ext_iff.1 (ofGenerator_basis (C a)) _).symm

@[ptime] theorem pdec_le_code (hp : PTime e p) (hn : PTime e n) (hC : PTime e C) (hD : PTime e D) :
    PDec e fun a => C a ≤ D a :=
  PDec.congr (p := fun a => ∀ i, basis (C a) i ∈ D a) (by polytime) fun _ => le_iff_basis

@[ptime] theorem pdec_allows (G : Symmetry) {x : ∀ a, 𝔽 (p a)} (hp : PTime e p) (hx : PTime e x) :
    PDec e fun a => G.Allows (x a) := by
  cases G <;> simp only [Symmetry.Allows] <;> polytime

/-- A solution can be checked. -/
@[ptime] theorem pdec_solves (G : Symmetry) {I : ∀ a, Instance (p a) (n a)} (hp : PTime e p) (hn : PTime e n)
    (hI : PTime e I) (hX : PTime e X) : PDec e fun a => Solves G (I a) (X a) := by
  simp only [Solves, Symmetry.contains_iff_entries]
  polytime

end EquivalenceEncryption
