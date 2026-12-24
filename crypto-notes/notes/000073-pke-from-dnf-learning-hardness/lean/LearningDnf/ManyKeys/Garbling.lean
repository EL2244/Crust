import LearningDnf.ManyKeys.GarblingHides

/-! # First stage: a generator whose low degrees are independent of the key

Add a uniform polynomial R of low degree to the garbled circuit. Then the value of R at the hidden point is pseudorandom.
Indeed R is the sum of this value and a polynomial that vanishes there, which is hidden. And the garbled circuit hides
constants, because X first + e vanishes at the hidden point for one value of e, and nobody can tell for which. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace LearningDnf.ManyKeys
open Pke Finset

/-- A random point and a random sum of lookups at affine views of ν bits, whose value at the point is a short sum of cylinder
intersections. If a uniform polynomial of degree T is added to the lookups, then its value at the point is pseudorandom. -/
structure Garbling (T f ν : ℕ) (Rest : Type) [Fintype Rest] (small L : ℕ) : Type 1 where
  Var : Type
  View : Type
  [vars : Fintype Var]
  [views : Fintype View]
  few_monomials : Fintype.card (Monomial T Var) ≤ small
  few_views : Fintype.card View ≤ small
  view : Blocks T f → View → (Var → F2) → V ν
  affine : ∀ y v, IsAffine (view y v)
  Ω : Coins
  point : Ω → Var → F2
  table : Ω → Tables (Blocks T f × Rest) Var
  mem : ∀ ω, table ω ∈ lookups (fun α : Blocks T f × Rest => view α.1) 0 0
  remainder : ∀ ω m, IsCylinderSum small fun y => table ω (y, m) (point ω)
  random : RandomGiven L (fun p : Ω × low (Blocks T f × Rest) Var T => table p.1 + p.2.1) fun p α => p.2.1 α (point p.1)

attribute [instance] Garbling.vars Garbling.views

variable {T f μ C L L' ℓ A nodes : ℕ}

/-- If a table hides constants, and hides the polynomials that vanish at a point, then it hides the value there of any
polynomial. -/
theorem randomGiven_of_hides {Col Var Secret Fresh : Type} [Fintype Col] [Fintype Var] [Finite Secret] [Nonempty Secret]
    [Finite Fresh] [Nonempty Fresh] {point : Secret → Var → F2} {table : Secret → Fresh → Tables Col Var}
    (vanishing : ∀ σ (Δ : Tables Col Var), (∀ α, DegLE (Δ α) T) → (∀ α, Δ α (point σ) = 0) →
      Alike (L + 2) (law fun ω => table σ ω + Δ) (law (table σ)))
    (constants : ∀ v : Col → F2, Alike (L + 3) (law fun p : Secret × Fresh => table p.1 p.2 + fun α _ => v α)
      (law fun p : Secret × Fresh => table p.1 p.2)) :
    RandomGiven L (fun p : (Secret × Fresh) × low Col Var T => table p.1.1 p.1.2 + p.2.1)
      fun p α => p.2.1 α (point p.1.1) := by
  have for_constants : RandomGiven (L + 2)
      (fun p : (Secret × Fresh) × (Col → F2) => table p.1.1 p.1.2 + fun α _ => p.2 α) Prod.snd := by
    refine Indist.law_prod' fun v => ?_
    rw [← law_fst (Ξ := Col → F2) (Ω := Secret × Fresh)]
    exact Indist.law_prod' fun v' =>
      Indist.map_proj (Alike.join (constants v) (Indist.symm (constants v'))) (f := (·, v)) (by fun_prop)
  refine for_constants.transfer ?_
  have uniform (p : Secret × Fresh) : (law fun (R : low Col Var T) α => R.1 α (point p.1)) = unif (Col → F2) :=
    law_of_surjective (AddMonoidHom.mk' (fun (R : low Col Var T) α => R.1 α (point p.1)) fun _ _ => rfl)
      fun v => ⟨⟨fun α _ => v α, fun _ => DegLE.const _⟩, rfl⟩
  rw [← law_comp_snd uniform]
  refine Indist.law_prod' fun R => Indist.law_prod fun σ => ?_
  have := Indist.map_shift (vanishing σ (R.1 - fun α _ => R.1 α (point σ))
    (fun α => ((R.2 α).add (DegLE.const (-R.1 α (point σ)))).congr fun X => sub_eq_add_neg (R.1 α X) _)
    fun α => sub_self (R.1 α (point σ)))
    (f := fun Q => (Q + fun α _ => R.1 α (point σ), fun α => R.1 α (point σ))) (by fun_prop)
  simpa only [law_map, add_assoc, sub_add_cancel] using this.symm

/-- **The garbled circuit hides constants.** This is where the hardness of the hint problem is used. -/
theorem garbled_hides_constants {Piece κ Rest : Type} [Fintype Piece] [Fintype κ] [Fintype Rest] [NeZero T]
    {H : HardInstances κ nodes L'} (G : SplitGenerator T f μ C Piece κ (Rest × Monomial (T + 1) (Coordinate H.Node κ)) L')
    (vanishing : ∀ σ (Δ : Tables (Blocks T f × Rest) (Coordinate H.Node κ)), (∀ α, DegLE (Δ α) T) →
      (∀ α, Δ α (hiddenPoint H σ) = 0) → Alike (L + 2) (law fun p => garbled G σ p + Δ) (law (garbled G σ)))
    (circuit : ∀ ξ α X, HasCirc (fun inst => garble G ξ inst α X) (2 ^ ℓ)) (le : L + ℓ + 5 ≤ L') (v : Blocks T f × Rest → F2) :
    Alike L (law fun p : H.Secret × (H.Node → F2 → κ → F2) × GarblingCoins G => garbled G p.1 p.2 + fun α _ => v α)
      (law fun p : H.Secret × (H.Node → F2 → κ → F2) × GarblingCoins G => garbled G p.1 p.2) := by
  let guess (e : F2) : Tables (Blocks T f × Rest) (Coordinate H.Node κ) := fun α X => v α * (X (H.first, none) + e)
  have right := Indist.law_prod
    (X := fun p : H.Secret × (H.Node → F2 → κ → F2) × GarblingCoins G => garbled G p.1 p.2 + guess (H.value p.1 H.first))
    (Y := fun p => garbled G p.1 p.2) fun σ => vanishing σ (guess (H.value σ H.first))
      (fun α => ((DegLE.const (d := 0) (v α)).mul ((DegLE.apply (H.first, none)).add (DegLE.const _))).mono
        (Nat.pos_of_neZero T))
      fun α => (congrArg (v α * ·) (ZModModule.add_self (H.value σ H.first))).trans (mul_zero (v α))
  have flip (e : F2) : (guess e + fun α _ => v α) = guess (e + 1) := funext₂ fun α X =>
    by simp only [guess, Pi.add_apply]; ring
  have wrong := right.map_shift (IsShift.id.add_const fun α _ => v α)
  simp only [law_map, add_assoc, flip] at wrong
  refine Alike.join (Alike.join wrong.symm ?_) (Alike.lower right (by omega))
  let regroup := Equiv.prodAssoc H.Secret (H.Node → F2 → κ → F2) (GarblingCoins G)
  rw [← law_equiv regroup, ← law_equiv regroup]
  refine Indist.law_prod' fun ξ => Alike.process (L := L + 2) H.hard (f := fun q => garble G ξ q.1 + guess q.2) (k := ℓ + 1)
    (.pi fun α => .pi fun X => HasCirc.localCirc ?_) (by omega)
  refine (HasCirc.op (fun a e => a + guess e α X) ((circuit ξ α X).comp_proj IsProj.id.fst)
    (IsProj.id.snd.hasCirc (s := 0))).mono ?_
  have := Nat.two_pow_pos ℓ
  rw [pow_succ]
  omega

/-- **The first stage.** Here A bounds the small numbers and 2^ℓ the moderate ones. -/
theorem exists_garbling {Piece κ Rest : Type} [Fintype Piece] [Nonempty Piece] [Fintype κ] [Fintype Rest] [NeZero T]
    (H : HardInstances κ nodes L')
    (generators : ∀ (Ad : Type) [Fintype Ad], Fintype.card Ad ≤ (2 ^ ℓ) ^ 5 → Nonempty (SplitGenerator T f μ C Piece κ Ad L'))
    (two : 2 ≤ A) (few_nodes : nodes ≤ A) (keys : Fintype.card κ ≤ A) (pieces : Fintype.card Piece ≤ A) (cylinders : C ≤ A)
    (monomials : (nodes * (Fintype.card κ + 1) + 1) ^ (T + 2) ≤ A)
    (small_le : A ≤ 2 ^ ℓ) (digests : 2 ^ μ ≤ 2 ^ ℓ) (blocks : Fintype.card (Blocks T f) ≤ 2 ^ ℓ)
    (rest : Fintype.card Rest ≤ 2 ^ ℓ) (le : L + 16 * ℓ + 8 ≤ L') : Nonempty (Garbling T f (T + 2 + μ) Rest (A ^ 4) L) := by
  have few := H.few.trans few_nodes
  have few_monomials (d : ℕ) (le : d ≤ T + 2) : Fintype.card (Monomial d (Coordinate H.Node κ)) ≤ A := by
    refine le_trans ?_ monomials
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ H.few)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) le)
  have two' := two.trans small_le
  have monomials' := (few_monomials (T + 1) (by omega)).trans small_le
  obtain ⟨G⟩ := generators (Rest × Monomial (T + 1) (Coordinate H.Node κ)) (by
    rw [Fintype.card_prod]; generalize 2 ^ ℓ = B at *; monomial_bound two')
  have vanishing (σ) (Δ) := garbled_hides (L := L + 5) (ℓ := ℓ * 7) σ G (by
    have := pieces.trans small_le
    have : Fintype.card (V μ) ≤ 2 ^ ℓ := by simpa using digests
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, mul_one, pow_mul]
    generalize 2 ^ ℓ = B at *; monomial_bound two')
    ((few.trans small_le).trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) (Δ := Δ)
  have constants := garbled_hides_constants (L := L + 3) (ℓ := ℓ * 16) G vanishing (fun ξ α X => pow_mul 2 ℓ 16 ▸
    garble_circuit G two' digests (keys.trans small_le) (pieces.trans small_le)
      (few.trans small_le) monomials' ξ α X) (by omega)
  have := few_monomials T (by omega)
  have := few_monomials (T + 1) (by omega)
  have := few_monomials (T + 2) le_rfl
  clear monomials'
  exact ⟨{
    Var := Coordinate H.Node κ
    View := Monomial (T + 2) (Coordinate H.Node κ) × H.Node × Piece
    few_monomials := by monomial_bound two
    few_views := by rw [Fintype.card_prod, Fintype.card_prod H.Node]; monomial_bound two
    view := viewOf G
    affine := isAffine_viewOf G
    Ω := .of (H.Secret × (H.Node → F2 → κ → F2) × GarblingCoins G)
    point := fun p => hiddenPoint H p.1
    table := fun p => garbled G p.1 p.2
    mem := fun _ => garble_mem G _ _
    remainder := fun p m => (garbled_at_hiddenPoint G p.1 p.2 m).mono (by monomial_bound two)
    random := randomGiven_of_hides (fun σ Δ degree zero => Alike.lower (vanishing σ Δ degree zero) (by omega)) constants }⟩

end LearningDnf.ManyKeys
