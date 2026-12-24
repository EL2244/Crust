import Shared.Algebra.Groups.ReducedWords

/-! # Commuting elements of a free group -/

namespace SubgroupMembership

open FreeGroup (of lift)

variable {α G : Type} [Group G]

/-- What commutes with some elements commutes with all words in them. -/
theorem commute_lift {f : α → G} {c : G} (h : ∀ i, Commute (f i) c) (w : FreeGroup α) : Commute (lift f w) c := by
  induction w using FreeGroup.induction_on <;> simp [*]

/-- If `x w = w y` for letters `x` and `y`, then `w` can only begin with `x` or its inverse. -/
theorem head_eq_of_mul_eq [DecidableEq α] {x y : α} {w : FreeGroup α} (h : of x * w = w * of y) {l t}
    (word : w.toWord = l :: t) : x = l.1 := by
  by_contra ne
  have reduced : FreeGroup.IsReduced ((x, true) :: l :: t) :=
    FreeGroup.isReduced_cons_cons.2 ⟨fun e => absurd e ne, word ▸ FreeGroup.isReduced_toWord⟩
  have eq := congrArg FreeGroup.toWord h
  simp only [FreeGroup.toWord_mul, FreeGroup.toWord_of, word, List.singleton_append, reduced.reduce_eq] at eq
  have := (eq ▸ FreeGroup.reduce_sublist _ : List.Sublist ((x, true) :: l :: t) (l :: t ++ [(y, true)])).eq_of_length
  exact ne (congrArg Prod.fst (List.cons.inj (this (by simp))).1)

/-- A free group of rank at least two has no centre: a central word would begin with every letter. -/
theorem eq_one_of_central [Nontrivial α] {w : FreeGroup α} (central : ∀ v, v * w = w * v) : w = 1 := by
  classical
  by_contra nontrivial
  obtain ⟨l, t, word⟩ := List.exists_cons_of_ne_nil (mt FreeGroup.toWord_eq_nil_iff.1 nontrivial)
  obtain ⟨x, ne⟩ := exists_ne l.1
  exact ne (head_eq_of_mul_eq (central (of x)) word)

/-- A commutative free group has at most one generator. -/
theorem isCyclic_of_isFreeGroup [IsFreeGroup G] [IsMulCommutative G] : IsCyclic G := by
  classical
  have e := IsFreeGroup.mulEquiv G
  have : Subsingleton (IsFreeGroup.Generators G) :=
    ⟨fun x y => head_eq_of_mul_eq (y := x) (e.injective (by rw [map_mul, map_mul, mul_comm'])) (FreeGroup.toWord_of y)⟩
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty (IsFreeGroup.Generators G)
  · exact e.isCyclic.1 inferInstance
  · have := uniqueOfSubsingleton x
    exact e.isCyclic.1 inferInstance

/-- Commuting elements of a free group are powers of one element, since by the theorem of Nielsen and Schreier the
subgroup that they generate is free. -/
theorem exists_zpow_of_commute {u v : FreeGroup α} (h : Commute u v) :
    ∃ (w : FreeGroup α) (m n : ℤ), w ^ m = u ∧ w ^ n = v := by
  have : IsMulCommutative (Subgroup.closure {u, v}) := Subgroup.isMulCommutative_closure (by simp [Set.Pairwise, h, h.symm])
  obtain ⟨w, powers⟩ := (isCyclic_of_isFreeGroup (G := Subgroup.closure {u, v})).exists_generator
  obtain ⟨m, hm⟩ := powers ⟨u, Subgroup.subset_closure (.inl rfl)⟩
  obtain ⟨n, hn⟩ := powers ⟨v, Subgroup.subset_closure (.inr rfl)⟩
  exact ⟨w, m, n, congrArg Subtype.val hm, congrArg Subtype.val hn⟩

end SubgroupMembership
