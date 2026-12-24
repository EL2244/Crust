import Shared.Algebra.Groups.Cycles
import MappingClasses.Arcs.Frames

/-!
# An invariant cell structure, and its darts

A system of disjoint arcs that joins up all cusps cuts the surface into polygons. Its oriented edges in the universal
cover are called *darts*. There are three ways to move a dart: reverse it, pass to the next side of the face on its
left, or turn it about its tail. These moves lead from any dart to any other, so a group that preserves the system acts
freely.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A system of disjoint arcs that joins up all cusps, and is invariant under the group `G` of lifts. -/
structure Cellulation (T : Triangulation) (G : Subgroup (Perm Cusp)) where
  edges : Set Chord
  isLiftedSystem : T.IsLiftedSystem edges
  joined : ∀ x y, Joined edges x y
  deck_le : T.deck ≤ G
  preservesOrder : ∀ γ ∈ G, PreservesOrder γ
  apply_mem : ∀ γ ∈ G, ∀ {x y}, (x, y) ∈ edges → (γ x, γ y) ∈ edges

namespace Cellulation

variable {T : Triangulation} {G : Subgroup (Perm Cusp)} (C : Cellulation T G)

/-- An oriented edge in the universal cover. -/
@[ext] structure Dart where
  tail : Cusp
  head : Cusp
  mem : (tail, head) ∈ C.edges

/-- The group moves a dart by moving its two ends. -/
instance : MulAction G C.Dart where
  smul γ x := ⟨γ.1 x.tail, γ.1 x.head, C.apply_mem _ γ.2 x.mem⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The same edge in the other direction. -/
def rev : Perm C.Dart :=
  Function.Involutive.toPerm (fun x => ⟨x.head, x.tail, C.isLiftedSystem.swap_mem x.mem⟩) fun _ => rfl

theorem exists_tail_eq (p : Cusp) : ∃ x : C.Dart, x.tail = p := by
  obtain ⟨q, ne⟩ := exists_ne p
  cases C.joined q p with
  | refl => exact absurd rfl ne
  | tail _ mem => exact ⟨⟨_, _, C.isLiftedSystem.swap_mem mem⟩, rfl⟩

variable {C} {x y : C.Dart} {γ : G}

theorem tail_smul : (γ • x).tail = γ.1 x.tail := rfl
theorem head_smul : (γ • x).head = γ.1 x.head := rfl
@[simp] theorem tail_rev : (C.rev x).tail = x.head := rfl
@[simp] theorem head_rev : (C.rev x).head = x.tail := rfl
@[simp] theorem rev_rev : C.rev (C.rev x) = x := rfl
theorem rev_smul (γ : G) (x : C.Dart) : C.rev (γ • x) = γ • C.rev x := rfl

theorem Dart.ne (x : C.Dart) : x.tail ≠ x.head := C.isLiftedSystem.ne x.mem

theorem Dart.not_linked (x y : C.Dart) : ¬ Linked x.tail x.head y.tail y.head := C.isLiftedSystem.not_linked x.mem y.mem

/-- There are finitely many arcs, so if we repeat a move that commutes with `G`, we come back to a lift of the same
arc. -/
theorem exists_return {f : C.Dart → C.Dart} (injective : f.Injective) (comm : ∀ (γ : G) x, f (γ • x) = γ • f x)
    (x : C.Dart) : ∃ k, 0 < k ∧ ∃ γ : G, γ.1 ∈ T.deck ∧ γ • x = f^[k] x := by
  obtain ⟨i, j, lt, -, γ, mem, tail, head⟩ := C.isLiftedSystem.isArcSystem.exists_sameArc
    (fun i => ((f^[i] x).tail, (f^[i] x).head)) fun i _ => (f^[i] x).mem
  refine ⟨j - i, by omega, ⟨γ, C.deck_le mem⟩, mem, injective.iterate i ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' lt.le, Function.Commute.iterate_left (comm _) i x]
  exact Dart.ext tail head

/-! ## Around a face -/

/-- Turning as sharply to the left as possible at the head of each dart gives a permutation that commutes with `G`. -/
theorem exists_next (C : Cellulation T G) : ∃ next : Perm C.Dart, (∀ (γ : G) x, next (γ • x) = γ • next x) ∧
    ∀ x, (next x).tail = x.head ∧ IsCorner C.edges x.tail x.head (next x).head := by
  choose r corner using fun x : C.Dart => C.isLiftedSystem.exists_isCorner x.mem
  let f (x : C.Dart) : C.Dart := ⟨x.head, r x, (corner x).second⟩
  have comm (γ : G) (x : C.Dart) : f (γ • x) = γ • f x :=
    Dart.ext rfl <| (corner (γ • x)).unique ⟨(γ • x).mem, (γ • f x).mem, C.preservesOrder _ γ.2 (corner x).ccw,
      fun {z} mem ccw => (corner x).empty (z := γ.1⁻¹ z) (by simpa [head_smul] using C.apply_mem _ (inv_mem γ.2) mem)
        (by simpa [head_smul, tail_smul] using C.preservesOrder _ (inv_mem γ.2) ccw)⟩
  have injective : f.Injective := fun x y eq => by
    have head : x.head = y.head := congrArg Dart.tail eq
    have same : r x = r y := congrArg Dart.head eq
    have hx := (corner x).empty (z := y.tail) (head ▸ (C.rev y).mem)
    have hy := (corner y).empty (z := x.tail) (head ▸ (C.rev x).mem)
    exact Dart.ext (by by_picture [head, same, hx, hy, (corner x).ccw, (corner y).ccw]) head
  refine ⟨Equiv.ofBijective f ⟨injective, fun x => ?_⟩, comm, fun x => ⟨rfl, corner x⟩⟩
  obtain ⟨_ | k, pos, γ, -, eq⟩ := exists_return injective comm x
  · omega
  · exact ⟨γ⁻¹ • f^[k] x, by rw [comm, ← Function.iterate_succ_apply' f, ← eq, inv_smul_smul]⟩

/-- The next side of the face on the left. -/
def next (C : Cellulation T G) : Perm C.Dart := C.exists_next.choose

theorem next_smul (γ : G) (x : C.Dart) : C.next (γ • x) = γ • C.next x := C.exists_next.choose_spec.1 γ x

@[simp] theorem tail_next : (C.next x).tail = x.head := (C.exists_next.choose_spec.2 x).1

theorem isCorner_next (x : C.Dart) : IsCorner C.edges x.tail x.head (C.next x).head := (C.exists_next.choose_spec.2 x).2

/-- No dart points into the corner between a dart and the next. -/
theorem not_ccw_next (x y : C.Dart) : y.tail = x.head → ¬ Ccw (C.next x).head y.head x.tail :=
  fun eq => (isCorner_next x).empty (eq ▸ y.mem)

/-! ## Around a cusp -/

/-- The next dart with the same tail. Its head lies further counterclockwise. -/
def turn (C : Cellulation T G) : Perm C.Dart := (C.next * C.rev)⁻¹

@[simp] theorem next_rev_turn (x : C.Dart) : C.next (C.rev (C.turn x)) = x := (C.next * C.rev).apply_symm_apply x

theorem turn_smul (γ : G) (x : C.Dart) : C.turn (γ • x) = γ • C.turn x :=
  (C.next * C.rev).injective (by simp [rev_smul, next_smul])

@[simp] theorem tail_turn : (C.turn x).tail = x.tail := by
  simpa using (tail_next (x := C.rev (C.turn x))).symm

@[simp] theorem tail_turn_zpow (n : ℤ) : ((C.turn ^ n) x).tail = x.tail :=
  (Perm.SameCycle.apply_eq_of_invariant ⟨n, rfl⟩ fun _ => tail_turn).symm

@[simp] theorem tail_turn_pow (n : ℕ) : ((C.turn ^ n) x).tail = x.tail := tail_turn_zpow n

theorem ccw_turn (x : C.Dart) : Ccw x.tail x.head (C.turn x).head := by
  have ccw := (isCorner_next (C.rev (C.turn x))).ccw
  simp only [next_rev_turn, tail_rev, head_rev, tail_turn] at ccw
  by_picture [ccw]

theorem not_ccw_turn (x y : C.Dart) : y.tail = x.tail → ¬ Ccw x.head y.head (C.turn x).head := by
  simpa using not_ccw_next (C.rev (C.turn x)) y

theorem ccw_turn_pow (x : C.Dart) {n : ℕ} (pos : 0 < n) : Ccw x.tail x.head ((C.turn ^ n) x).head := by
  induction n, pos using Nat.le_induction with
  | base => simpa using ccw_turn x
  | succ n _ ih =>
    have step := ccw_turn ((C.turn ^ n) x)
    rw [tail_turn_pow] at step
    rw [pow_succ', Perm.mul_apply]
    by_picture [ih, step]

theorem ccw_turn_zpow (x : C.Dart) {i j : ℤ} (lt : i < j) :
    Ccw x.tail ((C.turn ^ i) x).head ((C.turn ^ j) x).head := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + i := ⟨(j - i).toNat, by omega⟩
  simpa [zpow_add] using ccw_turn_pow ((C.turn ^ i) x) (n := n) (by omega)

/-- Turning leads to all darts with the same tail, since only finitely many edges cross the chord between two heads. -/
theorem sameCycle_turn : C.turn.SameCycle x y ↔ x.tail = y.tail := by
  refine ⟨fun h => h.apply_eq_of_invariant fun _ => tail_turn, fun tail => ?_⟩
  by_cases head : x.head = y.head
  · exact Dart.ext tail head ▸ .refl ..
  wlog ccw : Ccw x.tail x.head y.head generalizing x y
  · exact (this tail.symm (Ne.symm head) (by by_picture [tail, head, ccw, x.ne, y.ne])).symm
  by_contra never
  have before (n : ℕ) : Ccw x.tail ((C.turn ^ n) x).head y.head := by
    induction n with
    | zero => exact ccw
    | succ n ih =>
      have ne : ((C.turn ^ (n + 1)) x).head ≠ y.head :=
        fun eq => never ⟨(n + 1 : ℕ), Dart.ext (by rwa [tail_turn_zpow]) eq⟩
      have step := ccw_turn ((C.turn ^ n) x)
      have empty := not_ccw_turn ((C.turn ^ n) x) y (by simp [tail])
      rw [tail_turn_pow] at step
      rw [pow_succ', Perm.mul_apply] at ne ⊢
      by_picture [ih, step, empty, ne]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (x.tail, ((C.turn ^ (n + 1)) x).head)) ?_ (fun n => ?_)
    (C.isLiftedSystem.finite_linked x.head y.head)
  · refine Function.Injective.of_lt_imp_ne fun i j lt eq => ?_
    have ordered := ccw_turn_zpow x (i := (i + 1 : ℕ)) (j := (j + 1 : ℕ)) (by omega)
    rw [zpow_natCast, zpow_natCast, (Prod.mk.inj eq).2] at ordered
    by_picture [ordered]
  · refine ⟨by simpa using ((C.turn ^ (n + 1)) x).mem, ?_⟩
    dsimp only
    by_picture [before (n + 1), ccw_turn_pow x (n := n + 1) n.succ_pos]

/-! ## All darts are connected -/

/-- Reversing edges and walking around faces leads from any dart to any other. -/
theorem Dart.induction {P : C.Dart → Prop} (x : C.Dart) (start : P x) (rev : ∀ y, P y → P (C.rev y))
    (next : ∀ y, P (C.next y) ↔ P y) (y : C.Dart) : P y := by
  have around {y z : C.Dart} (tail : y.tail = z.tail) : P y = P z :=
    (sameCycle_turn.2 tail).apply_eq_of_invariant fun y => propext <| by
      conv_rhs => rw [← next_rev_turn y, next]
      exact ⟨rev _, rev _⟩
  suffices ∀ p, Joined C.edges x.tail p → ∀ y : C.Dart, p = y.tail → P y from this _ (C.joined ..) y rfl
  intro p path
  induction path with
  | refl => exact fun y eq => around eq ▸ start
  | tail _ mem ih => exact fun y eq => around (y := C.rev ⟨_, _, mem⟩) eq ▸ rev _ (ih ⟨_, _, mem⟩ rfl)

/-- The group acts freely on the darts. -/
instance : IsCancelSMul G C.Dart := isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ x fixed => by
  have all := Dart.induction (P := fun y => γ • y = y) x fixed (fun y eq => by rw [← rev_smul, eq])
    fun y => by rw [← next_smul, C.next.injective.eq_iff]
  refine Subtype.ext (Equiv.ext fun p => ?_)
  obtain ⟨y, rfl⟩ := C.exists_tail_eq p
  exact congrArg Dart.tail (all y)

end Cellulation

end MappingClasses
