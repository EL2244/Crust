import MappingClasses.Periodic.Counting.Flow
import MappingClasses.Periodic.ConePoints
import MappingClasses.Periodic.Invariance

/-!
# The goal of a lift

Let `φ` be a lift of a non-trivial class whose `n`-th power is trivial. If `φ ^ n = 1`, then `φ` is a rotation. Its
centre need not lie in any particular triangle, so in its place we choose an arbitrary one, the *home* of `φ`, in a way
that conjugation by deck transformations respects. The *goal* of `φ` is its home if it is a rotation, and is otherwise
the direction in which the deck transformation `φ ^ n` moves.

We show that all but finitely many lifts move a given edge towards their goals. The only exceptions are rotations whose
homes have images on both sides of the edge, and there are finitely many rotations up to conjugation.
-/

noncomputable section

namespace MappingClasses.Lefschetz

open Equiv Triangulation

variable {T : Triangulation} {h φ δ : Perm Cusp} {S : Set (Perm Cusp)} {E M : Chord} {x y z : Cusp} {n : ℕ}

/-- The points of the surface under the centres of the rotations in `S`. -/
def fixedPoints (T : Triangulation) (S : Set (Perm Cusp)) (n : ℕ) : Set (Set (Perm Cusp)) :=
  T.conjClass '' {φ ∈ S | φ ^ n = 1}

/-- `S` is a set of lifts of the class `h` that is closed under conjugation by deck transformations. The class is not
trivial, but its `n`-th power is. -/
structure IsSelection (T : Triangulation) (h : Perm Cusp) (n : ℕ) (S : Set (Perm Cusp)) : Prop where
  isLift : IsLift T T h
  pos : 0 < n
  pow_mem : h ^ n ∈ T.deck
  notMem : h ∉ T.deck
  mem : ∀ φ ∈ S, φ * h⁻¹ ∈ T.deck
  conj_mem : ∀ φ ∈ S, ∀ δ ∈ T.deck, δ * φ * δ⁻¹ ∈ S

private theorem mem_conjClass_self : φ ∈ T.conjClass φ := ⟨1, one_mem _, by simp⟩

theorem conjClass_conj_eq (hδ : δ ∈ T.deck) : T.conjClass (δ * φ * δ⁻¹) = T.conjClass φ :=
  (conjClass_eq_iff.2 ⟨δ, hδ, rfl⟩).symm

/-- A deck transformation that conjugates a chosen member of the conjugacy class of `φ` to `φ`. It takes the base edge
`∞ → 0` to the home of `φ`. -/
def home (T : Triangulation) (φ : Perm Cusp) : Perm Cusp :=
  Classical.epsilon fun δ => δ ∈ T.deck ∧ δ⁻¹ * φ * δ = Classical.epsilon (· ∈ T.conjClass φ)

theorem home_spec (T : Triangulation) (φ : Perm Cusp) :
    home T φ ∈ T.deck ∧ (home T φ)⁻¹ * φ * home T φ = Classical.epsilon (· ∈ T.conjClass φ) :=
  have ⟨δ, hδ, eq⟩ := Classical.epsilon_spec (p := (· ∈ T.conjClass φ)) ⟨φ, mem_conjClass_self⟩
  Classical.epsilon_spec (p := fun δ => δ ∈ T.deck ∧ δ⁻¹ * φ * δ = _) ⟨δ⁻¹, inv_mem hδ, by rwa [inv_inv]⟩

open Classical in
/-- The goal of `φ`, as seen from the edge `E`. -/
def goal (T : Triangulation) (n : ℕ) (φ : Perm Cusp) (E : Chord) : Chord :=
  if φ ^ n = 1 then home T φ • (⊤, 0) else φ ^ n • E

namespace IsSelection

variable (H : IsSelection T h n S)
include H

private theorem preservesOrder (hφ : φ ∈ S) : PreservesOrder φ := by
  simpa using (H.isLift.deck_mul (H.mem φ hφ)).preservesOrder

theorem pow_mem_deck (hφ : φ ∈ S) : φ ^ n ∈ T.deck := by
  simpa using mul_mem (H.isLift.pow_mul_inv_mem (H.mem φ hφ) n) H.pow_mem

theorem mem_overgroup (hφ : φ ∈ S) : φ ∈ T.overgroup h :=
  (Triangulation.mem_overgroup H.isLift).2 ⟨1, by simpa using H.mem φ hφ⟩

/-- A rotation commutes with no deck transformation but the identity. -/
private theorem eq_one_of_conj_eq (hφ : φ ∈ S) (pow : φ ^ n = 1) (hδ : δ ∈ T.deck) (eq : δ * φ * δ⁻¹ = φ) : δ = 1 := by
  obtain ⟨ι, _, x, cones⟩ := IsPeriodic.exists_isConeSystem ⟨n, H.pos, H.pow_mem⟩ H.isLift
  have ne : φ ≠ 1 := fun one => H.notMem (by simpa [one] using H.mem φ hφ)
  obtain ⟨i, γ, hγ, k, rfl⟩ := cones.complete φ (H.mem_overgroup hφ) (isOfFinOrder_iff_pow_eq_one.2 ⟨n, H.pos, pow⟩) ne
  obtain ⟨-, m, root⟩ := cones.malnormal (i := i) (j := i) (k := k) (l := k)
    (mul_mem (mul_mem (inv_mem hγ) (Subgroup.mem_sup_left hδ)) hγ) (fun one => by simp [one] at ne)
    (by simpa [mul_assoc] using congrArg (γ⁻¹ * · * γ) eq)
  refine eq_one_of_pow_eq_one hδ (Nat.zero_lt_of_lt (cones.isRotation i).two_le) ?_
  rw [show δ = γ * x i ^ m * γ⁻¹ by simp [← root, mul_assoc], conj_pow, ← pow_mul, mul_comm m, pow_mul]
  simp [pow_orderOf_eq_one]

private theorem home_conj (hφ : φ ∈ S) (pow : φ ^ n = 1) (hδ : δ ∈ T.deck) : home T (δ * φ * δ⁻¹) = δ * home T φ := by
  obtain ⟨ha, a⟩ := home_spec T (δ * φ * δ⁻¹)
  obtain ⟨hb, b⟩ := home_spec T φ
  rw [conjClass_conj_eq hδ, ← b] at a
  generalize home T (δ * φ * δ⁻¹) = α at ha a
  have := H.eq_one_of_conj_eq hφ pow (mul_mem (mul_mem (inv_mem hδ) ha) (inv_mem hb))
    (by simpa [mul_assoc] using congrArg (δ⁻¹ * α * · * α⁻¹ * δ) a.symm)
  rwa [mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at this

private theorem farey_goal (hφ : φ ∈ S) (hE : Farey E.1 E.2) : Farey (goal T n φ E).1 (goal T n φ E).2 := by
  unfold goal
  split
  exacts [farey_smul (home_spec T φ).1 farey_base, farey_smul (H.pow_mem_deck hφ) hE]

theorem goal_conj (hφ : φ ∈ S) (hδ : δ ∈ T.deck) : goal T n (δ * φ * δ⁻¹) (δ • E) = δ • goal T n φ E := by
  by_cases pow : φ ^ n = 1
  · rw [goal, goal, ite_eq_left pow, ite_eq_left (by simp [conj_pow, pow]), H.home_conj hφ pow hδ, mul_smul]
  · rw [goal, goal, ite_eq_right pow, ite_eq_right (by simpa [conj_pow] using pow), conj_pow, mul_smul, mul_smul, inv_smul_smul]

/-- The goal lies on the same side of an edge, from whichever side we look. -/
theorem onLeft_goal_swap (hφ : φ ∈ S) (hE : Farey E.1 E.2) :
    OnLeft (goal T n φ E.swap) E.swap ↔ ¬ OnLeft (goal T n φ E) E := by
  rw [← onLeft_swap (H.farey_goal hφ hE) hE, goal, goal]
  split_ifs with pow
  · rfl
  have mem := H.pow_mem_deck hφ
  exact onLeft_swap_left (M := φ ^ n • E)
    (fun eq => hE.ne (eq_of_deck_swap mem (congrArg Prod.fst eq) (congrArg Prod.snd eq)))
    fun eq => pow (eq_one_of_mem_deck mem hE.ne (congrArg Prod.snd eq) (congrArg Prod.fst eq))

/-- Only finitely many lifts `δ * h` have `δ⁻¹ • E` in a given finite set. -/
theorem finite_smul_mem {F : Set Chord} (finite : F.Finite) (hE : Farey E.1 E.2) :
    {φ ∈ S | (φ * h⁻¹)⁻¹ • E ∈ F}.Finite :=
  .of_finite_image (f := fun φ => (φ * h⁻¹)⁻¹ • E) (finite.subset (by rintro _ ⟨φ, hφ, rfl⟩; exact hφ.2))
    fun φ a ψ b eq => by simpa using T.injOn_smul_chord hE.ne (inv_mem (H.mem φ a.1)) (inv_mem (H.mem ψ b.1)) eq

/-- All but finitely many lifts move a given edge towards their goals. -/
private theorem finite_not_reaches (hE : Farey E.1 E.2) :
    {φ ∈ S | OnLeft (goal T n φ E) E ∧ ¬ Reaches (φ • E) E}.Finite := by
  obtain ⟨F, finite, hF⟩ := IsPeriodic.exists_finite_torsion ⟨n, H.pos, H.pow_mem⟩ H.isLift
  have few (M : Chord) : {δ ∈ T.deck | δ⁻¹ • E ∈ between (⊤, 0) M}.Finite :=
    .of_finite_image (f := fun δ => δ⁻¹ • E) ((finite_between (⊤, 0) M).subset (by rintro _ ⟨φ, hφ, rfl⟩; exact hφ.2))
      fun φ a ψ b eq => inv_injective (T.injOn_smul_chord hE.ne (inv_mem a.1) (inv_mem b.1) eq)
  refine ((finite.image fun ψ => Classical.epsilon (· ∈ T.conjClass ψ)).biUnion fun ψ _ =>
    (Set.finite_lt_nat n).biUnion fun i _ => (few (ψ ^ i • (⊤, 0))).image fun δ => δ * ψ * δ⁻¹).subset ?_
  rintro φ ⟨hφ, left, away⟩
  have mem := H.pow_mem_deck hφ
  -- An exception is a rotation, and the edge separates its home from one of the images of its home.
  have pow : φ ^ n = 1 := by
    by_contra pow
    rw [goal, ite_eq_right pow] at left
    exact away (reaches_of_reaches_pow (H.preservesOrder hφ) mem hE
      (left.resolve_right fun eq => pow (eq_one_of_mem_deck mem hE.ne eq.1 eq.2)))
  rw [goal, ite_eq_left pow] at left
  obtain ⟨i, right⟩ := not_forall_not.1 (mt (reaches_of_pow_eq_one (H.preservesOrder hφ) H.pos pow
    (fun one => H.notMem (by simpa [one] using H.mem φ hφ)) hE.ne left) away)
  obtain ⟨γ, hγ, listed⟩ := hF φ (H.mem_overgroup hφ) (isOfFinOrder_iff_pow_eq_one.2 ⟨n, H.pos, pow⟩)
  obtain ⟨hδ, chosen⟩ := home_spec T φ
  generalize home T φ = δ at hδ chosen left right
  obtain ⟨j, lt, eq⟩ : ∃ j < n, φ ^ i = φ ^ j := by
    obtain ⟨j, lt, eq⟩ := Int.existsUnique_equiv_nat i (Int.natCast_pos.2 H.pos)
    exact ⟨j, by omega, by rw [zpow_eq_zpow_emod' i pow, ← eq, ← zpow_eq_zpow_emod' _ pow, zpow_natCast]⟩
  refine Set.mem_biUnion (x := δ⁻¹ * φ * δ⁻¹⁻¹) ⟨_, listed, by simp only [conjClass_conj_eq hγ, inv_inv, chosen]⟩
    (Set.mem_biUnion lt ⟨δ, ⟨hδ, farey_smul (inv_mem hδ) hE, ?_, ?_⟩, by simp [mul_assoc]⟩)
  · rwa [← onLeft_smul (preservesOrder_of_mem hδ), smul_inv_smul]
  · show OnLeft _ (δ⁻¹ • E.swap)
    rwa [conj_pow, inv_inv, mul_smul, mul_smul, onLeft_smul (preservesOrder_of_mem hδ).inv, ← eq]

/-- For all but finitely many lifts `δ * h`, the goal lies on the same side of the edge `E` as the triangle `δ • M`. -/
theorem finite_side_ne_goal (hM : Farey M.1 M.2) (hE : Farey E.1 E.2) :
    {φ ∈ S | side ((φ * h⁻¹) • M) E ≠ side (goal T n φ E) E}.Finite := by
  have half {E : Chord} (hE : Farey E.1 E.2) :
      {φ ∈ S | OnLeft (goal T n φ E) E ∧ OnLeft ((φ * h⁻¹) • M) E.swap}.Finite := by
    refine ((H.finite_not_reaches hE).union (H.finite_smul_mem (finite_between (h • E) M) hE)).subset ?_
    rintro φ ⟨hφ, left, right⟩
    have order := preservesOrder_of_mem (H.mem φ hφ)
    by_cases reaches : Reaches (φ • E) E
    · refine .inr ⟨hφ, farey_smul (inv_mem (H.mem φ hφ)) hE, ?_, ?_⟩
      · rw [← onLeft_smul order, smul_inv_smul, smul_smul, inv_mul_cancel_right]
        exact .inl reaches
      · show OnLeft _ ((φ * h⁻¹)⁻¹ • E.swap)
        rwa [← onLeft_smul order, smul_inv_smul]
    · exact .inl ⟨hφ, left, reaches⟩
  refine ((half hE).union (half (E := E.swap) hE.symm)).subset fun φ ⟨hφ, ne⟩ => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq, H.onLeft_goal_swap hφ hE, Prod.swap_swap,
    onLeft_swap (farey_smul (H.mem φ hφ) hM) hE]
  by_cases a : OnLeft ((φ * h⁻¹) • M) E <;> by_cases b : OnLeft (goal T n φ E) E <;> simp_all [side]

end IsSelection

/-- A lift has its goal at an edge only if it is a rotation and the edge is its home. -/
theorem IsSelection.goal_eq_iff (H : IsSelection T h n S) (hφ : φ ∈ S) (hE : Farey E.1 E.2) :
    goal T n φ E = E ↔ φ ^ n = 1 ∧ home T φ • (⊤, 0) = E := by
  unfold goal
  split_ifs with pow
  · exact (and_iff_right pow).symm
  · exact iff_of_false (fun eq => pow (T.injOn_smul_chord hE.ne (H.pow_mem_deck hφ) (one_mem _) eq)) fun a => pow a.1

/-- Over each fixed point there is just one rotation whose home is a given translate of the base edge. -/
theorem IsSelection.bijOn_conjClass (H : IsSelection T h n S) (hδ : δ ∈ T.deck) :
    Set.BijOn T.conjClass {φ ∈ S | goal T n φ (δ • (⊤, 0)) = δ • (⊤, 0)} (fixedPoints T S n) := by
  have key {φ} (hφ : φ ∈ S) : goal T n φ (δ • (⊤, 0)) = δ • (⊤, 0) ↔ φ ^ n = 1 ∧ home T φ = δ :=
    (H.goal_eq_iff hφ (farey_smul hδ farey_base)).trans
      (and_congr_right' ((T.injOn_smul_chord (a := (⊤, 0)) farey_base.ne).eq_iff (home_spec T φ).1 hδ))
  refine ⟨fun φ a => ⟨φ, ⟨a.1, ((key a.1).1 a.2).1⟩, rfl⟩, fun φ a ψ b eq => ?_, ?_⟩
  · have := (home_spec T φ).2
    rw [eq, ← (home_spec T ψ).2, ((key a.1).1 a.2).2, ((key b.1).1 b.2).2] at this
    simpa using this
  · rintro _ ⟨φ, ⟨hφ, pow⟩, rfl⟩
    have hγ := mul_mem hδ (inv_mem (home_spec T φ).1)
    have mem := H.conj_mem φ hφ _ hγ
    exact ⟨_, ⟨mem, (key mem).2 ⟨by rw [conj_pow, pow, mul_one, mul_inv_cancel],
      by rw [H.home_conj hφ pow hγ, inv_mul_cancel_right]⟩⟩, conjClass_conj_eq hγ⟩

end MappingClasses.Lefschetz
