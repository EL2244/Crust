import RelationGap.Statements
import RelationGap.Group.Peeling

/-!
# Section 6: the group and its perfect subgroups

The paper describes G by Bass–Serre theory, and finds its finitely generated perfect subgroups by induction along a line of
finite groups. Here the line is a tape on which G acts (`Group/Tape.lean`), and one consequence of Bass–Serre theory is
proved directly: a subgroup that meets every conjugate of A and of B trivially is free (`Group/Gluing.lean`). So a subgroup
that fixes a tape is free. A tape of two cells then shows that G is virtually free. On the endless tape, the paper's
induction shows that a finitely generated perfect subgroup does nothing (`Group/Peeling.lean`). So it is free, and a
perfect free group is trivial.
-/

open scoped commutatorElement MatrixGroups

namespace RelationGap

namespace G

theorem ofS₃_injective : Function.Injective ofS₃ :=
  (injective_iff_map_eq_one _).2 fun _ h => Tape.eq_one_of_ofS₃_smul (s := .blank ℤ) (by rw [h, one_smul])

theorem ofSL_injective : Function.Injective ofSL :=
  (injective_iff_map_eq_one _).2 fun _ h => Tape.eq_one_of_ofSL_smul (s := .blank ℤ) (by rw [h, one_smul])

/-- **Lemma 6.1 and Proposition 6.2.** The subgroup ⟨a, b⟩ is S₃. -/
theorem A_equiv : Nonempty (Subgroup.closure {(F.a : G), (F.b : G)} ≃* Equiv.Perm (Fin 3)) :=
  ⟨((MonoidHom.ofInjective ofS₃_injective).trans (MulEquiv.subgroupCongr range_ofS₃)).symm⟩

/-- The subgroup ⟨u, v⟩ is SL₂(𝔽₃). -/
theorem B_equiv : Nonempty (Subgroup.closure {(F.u : G), (F.v : G)} ≃* SL(2, ZMod 3)) :=
  ⟨((MonoidHom.ofInjective ofSL_injective).trans (MulEquiv.subgroupCongr range_ofSL)).symm⟩

theorem orderOf_a : orderOf a = 2 :=
  orderOf_eq_prime a_sq fun h => absurd (ofS₃_injective (by rw [ofS₃_a, h, map_one])) (by decide +kernel : S₃.a ≠ 1)

/-- There are finitely many tapes of two cells, so the stabilizer of one of them has finite index. -/
theorem isVirtuallyFree : IsVirtuallyFree G :=
  have s := Tape.blank (ZMod 2)
  ⟨MulAction.stabilizer G s,
    Subgroup.finiteIndex_of_le (H := (MulAction.toPermHom G (Tape (ZMod 2))).ker) fun _ h => DFunLike.congr_fun h s,
    Tape.isFreeGroup_of_fixes s fun _ => id⟩

theorem infinite : Infinite G :=
  have : Infinite (Abelianization G) := .of_surjective _ abelianization_G.some.surjective
  .of_surjective Abelianization.of QuotientGroup.mk_surjective

/-- **Proposition 6.5.** Every finitely generated perfect subgroup of G is trivial. -/
theorem eq_bot_of_perfect (P : Subgroup G) (fg : P.FG) (perfect : Group.IsPerfect P) : P = ⊥ :=
  have : IsFreeGroup P := Tape.isFreeGroup_of_fixes (.blank ℤ) (Tape.smul_eq_of_perfect fg _)
  have := subsingleton_of_perfect_of_free P
  P.eq_bot_of_subsingleton

theorem mem_commutator {w : F} : (w : G) ∈ commutator G ↔ height w = 1 :=
  mem_commutator_iff_height firstFour_mem_R le_rfl w

/-- The endless line is perfect. It contains a and b, and once these commute, nothing but t is left. -/
theorem commutator_perfect : Group.IsPerfect (commutator G) := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (Subgroup.commutator_le_self _) (QuotientGroup.mk_surjective.forall.2 fun w hw => ?_)
  let q := QuotientGroup.mk' ⁅commutator G, commutator G⁆
  have commute : Commute (q a) (q b) := commutatorElement_eq_one_iff_commute.1 <| (QuotientGroup.eq_one_iff ⁅a, b⁆).2 <|
    Subgroup.commutator_mem_commutator (mem_commutator.2 rfl) (mem_commutator.2 rfl)
  exact (QuotientGroup.eq_one_iff _).1 <|
    (eq_pow_height (f := q.comp (QuotientGroup.mk' R)) (relations.map q) commute w).trans (by simp [mem_commutator.1 hw])

end G

theorem shape_of_G : ShapeOfG := ⟨G.infinite, G.isVirtuallyFree, G.orderOf_a⟩

theorem vertex_groups : VertexGroups := ⟨G.A_equiv, G.B_equiv⟩

theorem abelianization_of_G : AbelianizationOfG := abelianization_G

theorem perfect_subgroups : PerfectSubgroups := ⟨G.eq_bot_of_perfect, G.commutator_perfect, G.mem_commutator.2 rfl⟩

end RelationGap
