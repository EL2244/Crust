import Shared.Algebra.Groups.Cycles
import Shared.Algebra.Groups.FreeGroup
import Shared.Algebra.Groups.Permutations
import Shared.Algebra.Groups.WordLength
import Shared.Algebra.Representations.Orthogonality
import Shared.Algebra.Representations.Young.Coxeter
import Shared.Algebra.Representations.Young.HookLength

/-! # Groups and representations

Tests of the number of cycles of a permutation, the word length and diameter of a group, the braid groups, unitary
representations and Young diagrams. They give the values on known objects and relate the braid groups to the integers and
to the symmetric groups. -/

noncomputable section

open Finset Matrix

namespace Shared.Sanity.AlgebraGroups

/-! ## Cycles and word length -/

section Groups
open BraidGroup Group Equiv

/-- A transposition of three points has two cycles, a rotation has one, and the identity has three. -/
theorem numCycles_examples : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).numCycles = 2 ∧ (finRotate 3).numCycles = 1 ∧
    (1 : Equiv.Perm (Fin 3)).numCycles = 3 := by
  refine ⟨?_, ?_, by simp [Equiv.Perm.numCycles_one]⟩ <;> rw [Equiv.Perm.numCycles_eq_card_cycleType_add]
  · rw [(Equiv.Perm.isCycle_swap (by decide)).cycleType, Equiv.Perm.support_swap (by decide)]; rfl
  · rw [cycleType_finRotate, support_finRotate]; rfl

/-- In the integers with the generator 1, the length of `n` is `|n|`. -/
theorem wordLength_int (n : ℤ) : wordLength {Multiplicative.ofAdd (1 : ℤ)} (.ofAdd n) = n.natAbs := by
  have key (r : ℕ) : Multiplicative.ofAdd n ∈ wordBall {Multiplicative.ofAdd (1 : ℤ)} r ↔ n.natAbs ≤ r := by
    constructor
    · rintro ⟨w, hr, hw, e⟩
      refine le_trans ?_ hr
      clear hr
      induction w generalizing n with
      | nil => simp [show n = 0 from (congrArg Multiplicative.toAdd e).symm]
      | cons x w ih =>
        rw [List.forall_mem_cons] at hw
        have := ih w.prod.toAdd hw.2 rfl
        have sum : x.toAdd + w.prod.toAdd = n := by simpa using congrArg Multiplicative.toAdd e
        have : x.toAdd = 1 ∨ -x.toAdd = 1 := hw.1.imp (congrArg Multiplicative.toAdd) (congrArg Multiplicative.toAdd)
        rw [List.length_cons]
        omega
    · refine fun h => ⟨.replicate n.natAbs (.ofAdd n.sign), by simpa, fun s hs => ?_, ?_⟩
      · obtain ⟨h0, rfl⟩ := List.mem_replicate.1 hs
        obtain h | h := (Int.natAbs_ne_zero.1 h0).lt_or_gt
        · exact .inr (by simp [Int.sign_eq_neg_one_of_neg h])
        · exact .inl (by simp [Int.sign_eq_one_of_pos h])
      · rw [List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs]
  refine le_antisymm (wordLength_le_iff.2 ((key _).2 le_rfl)) (le_iInf₂ fun r hr => ?_)
  exact_mod_cast (key r).1 hr

/-- The diameter is infinite if the set does not generate the group, and it can be infinite for a set that does. -/
theorem diameter_eq_top : diameter {Multiplicative.ofAdd (1 : ℤ)} = ⊤ ∧
    ∀ {G : Type} [Group G] (S : Set G), Subgroup.closure S ≠ ⊤ → diameter S = ⊤ := by
  refine ⟨ENat.eq_top_iff_forall_ge.2 fun n => le_iSup_of_le (.ofAdd n) (by simp [wordLength_int]), fun S h => ?_⟩
  obtain ⟨g, hg⟩ := not_forall.1 (mt (Subgroup.eq_top_iff' _).2 h)
  exact top_unique (le_iSup_of_le g (not_not.1 (mt wordLength_ne_top_iff.1 hg)).ge)

/-! ## Braid groups -/

/-- The braid groups on no strand and on one strand are trivial. -/
theorem braidGroup_trivial {n : ℕ} (h : n ≤ 1) (g : BraidGroup n) : g = 1 :=
  DFunLike.congr_fun (PresentedGroup.ext (φ := MonoidHom.id (BraidGroup n)) (ψ := 1) fun i => absurd i.2 (by omega)) g

/-- The braid group on two strands is the group of integers. -/
theorem braidGroup_two : Function.Bijective (exponentSum 2) := by
  have inv : ((zpowersHom _ (σ (0 : Fin 1) : BraidGroup 2)).comp (exponentSum 2)) = .id _ :=
    PresentedGroup.ext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; simp [exponentSum_σ (n := 2) 0]
  exact ⟨Function.LeftInverse.injective (g := zpowersHom _ (σ (0 : Fin 1) : BraidGroup 2)) (DFunLike.congr_fun inv),
    fun k => ⟨σ (0 : Fin 1) ^ k.toAdd, by simp [← ofAdd_zsmul]⟩⟩

/-- A generator has infinite order. -/
theorem zpow_σ_eq_one_iff {n : ℕ} (i : Fin (n - 1)) (k : ℤ) : σ i ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  simpa using congrArg (fun g => (exponentSum n g).toAdd) h

/-- Every permutation of the strands comes from a braid. -/
theorem toPerm_surjective (n : ℕ) : Function.Surjective (toPerm n) := by
  cases n with
  | zero => exact fun g => ⟨1, Subsingleton.elim _ _⟩
  | succ n =>
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_swap_castSucc_succ, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨σ i, toPerm_σ _⟩

/-- The braids that do not permute the strands are the consequences of the squares of the generators. So setting these
squares to one turns the braid group into the symmetric group. -/
theorem ker_toPerm (n : ℕ) : (toPerm n).ker = Subgroup.normalClosure (Set.range fun i => σ i ^ 2) := by
  let N : Subgroup (BraidGroup n) := Subgroup.normalClosure (Set.range fun i => σ i ^ 2)
  refine le_antisymm (fun g hg => ?_) (Subgroup.normalClosure_le_normal ?_)
  · let s (i j : Fin n) : BraidGroup n ⧸ N := if h : i.val + 1 = j then (σ ⟨i, by omega⟩ : BraidGroup n) else 1
    obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_monoidHom_of_coxeter s
      (fun i j h => by
        simp only [s, dite_eq_left h, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
        exact Subgroup.subset_normalClosure ⟨_, sq _⟩)
      (fun i j k l h lt h' => by
        simp only [s, dite_eq_left h, dite_eq_left h', ← QuotientGroup.mk_mul]
        exact congrArg _ (commute (h.trans_lt lt)))
      fun i j k h h' => by
        simp only [s, dite_eq_left h, dite_eq_left h', ← QuotientGroup.mk_mul]
        exact congrArg _ (braid h)
    have comp : φ.comp (toPerm n) = QuotientGroup.mk' N := PresentedGroup.ext fun i =>
      (congrArg φ (toPerm_σ i)).trans ((hφ _ _ rfl).trans (dite_eq_left rfl))
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← comp, MonoidHom.comp_apply, hg, map_one]
  · rintro _ ⟨i, rfl⟩
    simp [sq]

/-- On three strands, neither the generators nor their squares commute. So neither the braid group nor the pure braid group
is commutative. -/
theorem braid_three_not_commute :
    let a : BraidGroup 3 := σ (0 : Fin 2)
    let b : BraidGroup 3 := σ (1 : Fin 2)
    a * b * a = b * a * b ∧ a * b ≠ b * a ∧ a ^ 2 * b ^ 2 ≠ b ^ 2 * a ^ 2 ∧ toPerm 3 (a ^ 2) = 1 ∧ toPerm 3 (b ^ 2) = 1 := by
  let f : BraidGroup 3 →* Perm (Fin 4) :=
    lift (n := 3) (![swap 0 1 * swap 1 2, swap 2 3 * swap 1 2] : Fin 2 → Perm (Fin 4)) (by decide) (by decide)
  refine ⟨braid rfl, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have := congrArg f h
    simp only [f, map_mul, lift_σ] at this
    exact absurd this (by decide)
  · have := congrArg f h
    simp only [f, map_mul, map_pow, lift_σ] at this
    exact absurd this (by decide)
  all_goals rw [map_pow, toPerm_σ, sq, Equiv.swap_mul_self]

end Groups

/-! ## Representations and tableaux -/

section Representations
open UnitaryRep

/-- Every representation of dimension one is irreducible. -/
theorem isIrreducible_unit {G : Type*} [Group G] (ρ : UnitaryRep G Unit) : ρ.IsIrreducible :=
  isIrreducible_of_forall_eq_smul_one fun A _ => ⟨A () (), by ext; simp⟩

/-- The trivial and the sign representation are not equivalent, and the permutation representation on two points is
reducible. -/
theorem two_points :
    ¬(UnitaryRep.trivial (Equiv.Perm (Fin 2))).Equivalent (UnitaryRep.sign (Fin 2)) ∧
      ¬(ofMulAction (Equiv.Perm (Fin 2)) (Fin 2)).IsIrreducible := by
  constructor
  · intro h
    have := congrFun h.character_eq (Equiv.swap 0 1)
    norm_num at this
  · intro h
    obtain e | e := h.eq_bot_or_eq_top (Submodule.span ℂ {1}) fun g v hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [ofMulAction_mulVec]
      exact hv
    · simpa using congrFun (Submodule.span_singleton_eq_bot.1 e) 0
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (e.ge (Submodule.mem_top (x := ![0, 1])))
      have h₀ := congrFun hc 0; have h₁ := congrFun hc 1
      simp_all

/-- The content grows along a row and falls along a column, below zero. -/
theorem content_examples : YoungDiagram.content (0, 2) = 2 ∧ YoungDiagram.content (2, 0) = -2 := by decide

/-- The partition `3 = 2 + 1` has the hook lengths 3, 1, 1, two standard tableaux and one cell below its first row. -/
theorem hook_example :
    let μ := YoungDiagram.ofRowLens [2, 1] (by decide)
    μ.hookLength (0, 0) = 3 ∧ μ.hookLength (0, 1) = 1 ∧ μ.hookLength (1, 0) = 1 ∧ μ.numTableaux = 2 ∧ μ.tail.card = 1 := by
  intro μ
  have := μ.numTableaux_mul_prod_hookLength
  rw [show ∏ x ∈ μ.cells, μ.hookLength x = 3 by decide, show μ.card.factorial = 6 by decide] at this
  exact ⟨by decide, by decide, by decide, by omega, by decide⟩

end Representations

end Shared.Sanity.AlgebraGroups
