import MappingClasses.Periodic.Polygons
import MappingClasses.Periodic.Moves.Marks
import MappingClasses.Cover.Loops

/-!
# The quotient of a cell structure

We check that the darts of an invariant cell structure satisfy the axioms of a *dessin* (`Moves/Dessin`), which is all
that the group theory in `Moves` knows about the surface. The main point is that the faces form a tree.

The *mark* of a face, an edge or a cusp is the generator of its stabilizer that turns by the least positive angle. We
show that at a cusp it is a root of the peripheral loop.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T : Triangulation} {G : Subgroup (Perm Cusp)}

/-- `τ` runs once around the puncture of the quotient by `G` that lies under the cusp `p`. -/
structure Triangulation.IsRootOfLoop (T : Triangulation) (p : Cusp) (τ : G) : Prop where
  apply_eq : τ.1 p = p
  generates : ∀ γ : G, γ.1 p = p → ∃ i : ℤ, γ = τ ^ i
  exists_pow : ∃ e : ℕ, τ.1 ^ e = T.loop p
  orderOf_eq : orderOf τ = 0

namespace Cellulation

variable {C : Cellulation T G} {x y z : C.Dart}

/-! ## Functions with prescribed jumps -/

theorem behind_or_behind_rev (z x : C.Dart) : Behind z x ∨ Behind z (C.rev x) := by
  simp only [Behind, le_def, lt_def, tail_rev, head_rev]
  by_picture [x.ne, z.ne, x.not_linked z]

/-- Only one side of a face leads to another given face. -/
theorem eq_of_behind (same : C.next.SameCycle x y) (hx : Behind z x) (hy : Behind z y) : x = y := by
  by_contra ne
  have le := isPolygonal_next.le_rev same ne
  simp only [Behind, le_def, lt_def, tail_rev, head_rev] at le hx hy
  by_picture [x.ne, y.ne, le, z.ne, hx, hy]

variable {H : Type} [Group H] {jump : C.Dart → H} {a b : H}

/-- The product of the jumps on the direct way from the face of `z` to that of a dart. -/
inductive JumpsTo (jump : C.Dart → H) (z : C.Dart) : C.Dart → H → Prop
  | here {x : C.Dart} : C.next.SameCycle x z → JumpsTo jump z x 1
  | across {x y : C.Dart} {a : H} : C.next.SameCycle x y → Behind z y → JumpsTo jump z (C.rev y) a →
      JumpsTo jump z x (a * jump (C.rev y))

theorem JumpsTo.of_sameCycle (h : JumpsTo jump z x a) (same : C.next.SameCycle y x) : JumpsTo jump z y a := by
  cases h with
  | here same' => exact .here (same.trans same')
  | across same' behind h => exact .across (same.trans same') behind h

theorem JumpsTo.of_behind (h : JumpsTo jump z x a) (behind : Behind z x) :
    JumpsTo jump z (C.rev x) (a * (jump (C.rev x))⁻¹) := by
  cases h with
  | here same => exact (not_behind_self x (behind_congr same ▸ behind)).elim
  | across same behind' h => simpa [eq_of_behind same behind behind'] using h

theorem JumpsTo.unique (h : JumpsTo jump z x a) (h' : JumpsTo jump z x b) : a = b := by
  induction h generalizing b with
  | here same =>
    cases h' with
    | here => rfl
    | across same' behind => exact (not_behind_self _ (behind_congr (same.symm.trans same') ▸ behind)).elim
  | across same behind _ ih => rw [ih ((h'.of_sameCycle same.symm).of_behind behind), inv_mul_cancel_right]

/-- Since the faces form a tree, a function on them can have any prescribed jumps across the edges. -/
theorem exists_potential (antisymm : ∀ x, jump (C.rev x) = (jump x)⁻¹) :
    ∃ F : C.Dart → H, ∀ x, F (C.next x) = F x ∧ F (C.rev x) = F x * jump x := by
  obtain ⟨z, -⟩ := C.exists_tail_eq ⊤
  have rev {x a} (h : JumpsTo jump z x a) : JumpsTo jump z (C.rev x) (a * jump x) :=
    (behind_or_behind_rev z x).elim (fun behind => by simpa [antisymm] using h.of_behind behind)
      fun behind => .across (.refl ..) behind h
  have step := Perm.sameCycle_apply_self C.next
  choose F spec using Dart.induction (P := fun x => ∃ a, JumpsTo jump z x a) z ⟨1, .here (.refl ..)⟩
    (fun _ ⟨_, h⟩ => ⟨_, rev h⟩)
    fun x => exists_congr fun _ => ⟨(·.of_sameCycle (step x)), (·.of_sameCycle (step x).symm)⟩
  exact ⟨F, fun x => ⟨((spec _).of_sameCycle (step x)).unique (spec x), (spec _).unique (rev (spec x))⟩⟩

/-! ## The dessin -/

variable (C)

/-- There are finitely many orbits of darts. -/
theorem exists_finset_darts : ∃ F : Finset C.Dart, ∀ x, ∃ γ : G, γ • x ∈ F := by
  classical
  obtain ⟨label, same⟩ := C.isLiftedSystem.isArcSystem.exists_label
  have : Nonempty C.Dart := (C.exists_tail_eq ⊤).nonempty
  let f (x : C.Dart) := label (x.tail, x.head)
  refine ⟨Finset.univ.image f.invFun, fun x => ?_⟩
  obtain ⟨γ, mem, tail, head⟩ := (same _ x.mem _ (f.invFun (f x)).mem).1 (Function.invFun_eq (f := f) ⟨x, rfl⟩).symm
  exact ⟨⟨γ, C.deck_le mem⟩, Finset.mem_image.2 ⟨f x, Finset.mem_univ _, Dart.ext tail.symm head.symm⟩⟩

/-- The darts with their moves. -/
def dessin : Dessin G C.Dart where
  next := C.next
  rev := C.rev
  rev_rev _ := rfl
  next_smul := next_smul
  rev_smul := rev_smul
  free := inferInstance
  nonempty := (C.exists_tail_eq ⊤).nonempty
  finite := C.exists_finset_darts
  ideal x k eq := by_contra fun ne => (ccw_turn_pow x (Nat.pos_of_ne_zero ne)).ne₂₃ <| by
    rw [turn, inv_pow, Perm.inv_eq_iff_eq.2 eq.symm]
  connected x := by
    refine Dart.induction x .refl (fun _ h => h.tail (.inl rfl)) fun y => ⟨fun h => ?_, fun h => h.tail (.inr rfl)⟩
    obtain ⟨k, pos, eq⟩ := isPolygonal_next.exists_pow_apply_eq y
    rw [← eq]
    clear eq
    induction k, pos using Nat.le_induction with
    | base => simpa using h
    | succ k _ ih => exact ih.tail (.inr (by rw [pow_succ', Perm.mul_apply]))
  tree _ _ _ := exists_potential

theorem isPolygonal_σ : ∀ {s}, s ≠ 2 → IsPolygonal (C.dessin.σ s)
  | 0, _ => isPolygonal_next
  | 1, _ => isPolygonal_rev
  | 2, ne => (ne rfl).elim

/-- The least turn about the centre of the face of `x` if `s = 0`, about its midpoint if `s = 1`, and about its tail if
`s = 2`. -/
def mark (s : Fin 3) (x : C.Dart) : G := (exists_isMark (C.dessin.equivariant_σ s) C.exists_finset_darts x).choose

theorem isMark_mark (s : Fin 3) (x : C.Dart) : IsMark (C.dessin.σ s) x (C.mark s x) :=
  (exists_isMark (C.dessin.equivariant_σ s) C.exists_finset_darts x).choose_spec

theorem exists_eq_zpow_mark {s : Fin 3} {γ : G} (same : (C.dessin.σ s).SameCycle x (γ • x)) :
    ∃ i : ℤ, γ = C.mark s x ^ i :=
  (C.isMark_mark s x).exists_zpow (C.dessin.equivariant_σ s) C.dessin.free same

/-- The mark at a cusp runs once around the puncture of the quotient. -/
theorem isRootOfLoop_mark (x : C.Dart) : T.IsRootOfLoop x.tail (C.mark 2 x) := by
  have generates (γ : G) (fixed : γ.1 x.tail = x.tail) : ∃ i : ℤ, γ = C.mark 2 x ^ i :=
    C.exists_eq_zpow_mark (s := 2) (sameCycle_turn.2 fixed.symm)
  have isMark : IsMark C.turn x (C.mark 2 x) := C.isMark_mark 2 x
  refine ⟨(sameCycle_turn.1 isMark.sameCycle).symm, generates, ?_, isMark.orderOf_eq_zero turn_smul fun k eq =>
    by_contra fun ne => (ccw_turn_pow x (Nat.pos_of_ne_zero ne)).ne₂₃ (by rw [eq])⟩
  obtain ⟨i, eq⟩ := generates ⟨_, C.deck_le (T.loop_mem x.tail)⟩ (T.loop_apply_self _)
  obtain ⟨k, pos, step, -⟩ := isMark
  have nonneg : 0 ≤ i := le_of_not_gt fun neg => by
    have backwards := ccw_turn_zpow x (mul_neg_of_pos_of_neg (Int.natCast_pos.2 pos) neg)
    rw [zpow_mul, zpow_natCast, (Moves.Equivariant.pow turn_smul k).zpow_apply step, ← eq] at backwards
    exact backwards.asymm (T.ccw_loop x.ne.symm)
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
  exact ⟨e, by simpa using congrArg Subtype.val eq.symm⟩

end Cellulation

end MappingClasses
