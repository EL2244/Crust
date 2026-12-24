import Vrf.Transparency.Statement.Merkle
/-! # Paths in the prefix tree -/
noncomputable section
namespace Vrf.Transparency.Merkle
open Classical
variable {Pk Y D N : Type} {T : Tree Pk Y D N}
/-- No break between two lists of points. -/
structure Clean (T : Tree Pk Y D N) (l l' : List (Point Pk Y D N)) : Prop where
  inj : ∀ a ∈ l, ∀ b ∈ l', T.hash a = T.hash b → a = b
  left : ∀ a ∈ l, T.hash a ≠ T.zero
  right : ∀ a ∈ l', T.hash a ≠ T.zero
theorem clean {l l' : List (Point Pk Y D N)} (h : ∀ b ∈ suspects l l', ¬ T.Holds b) : Clean T l l' :=
  ⟨fun a ha b hb e => by_contra fun n => h (.clash a b)
      (List.mem_append_left _ (List.mem_map.2 ⟨(a, b), List.pair_mem_product.2 ⟨ha, hb⟩, rfl⟩)) ⟨n, e⟩,
    fun a ha => h (.zero a) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ ha))),
    fun a ha => h (.zero a) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ ha)))⟩
theorem Clean.symm {l l' : List (Point Pk Y D N)} (h : Clean T l l') : Clean T l' l :=
  ⟨fun a ha b hb e => (h.inj b hb a ha e.symm).symm, h.right, h.left⟩
theorem Clean.tail {a b} {l l' : List (Point Pk Y D N)} (h : Clean T (a :: l) (b :: l')) : Clean T l l' :=
  ⟨fun a ha b hb => h.inj a (.tail _ ha) b (.tail _ hb), fun a ha => h.left a (.tail _ ha), fun a ha => h.right a (.tail _ ha)⟩
theorem bottom_ne {π π' : Path Y D N} {b s l} (h : Clean T (T.bottom π).2 (T.climb π' ((b, s) :: l)).2) :
    (T.bottom π).1 ≠ (T.climb π' ((b, s) :: l)).1 := by
  intro e
  unfold Tree.bottom at h e
  split at e <;> rename_i q <;> simp only [*] at h
  · have := h.inj _ (.head _) _ (.head _) e; split at this <;> cases this
  · have := h.inj _ (.head _) _ (.head _) e; split at this <;> cases this
  · exact h.right _ (.head _) e.symm
theorem bottom_eq {π π' : Path Y D N} (y : π.y = π'.y) (o : π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y)
    (o' : π'.leaf = none → ∀ o ∈ π'.other, o.1 ≠ π'.y) (h : Clean T (T.bottom π).2 (T.bottom π').2)
    (e : (T.bottom π).1 = (T.bottom π').1) : π.leaf = π'.leaf := by
  obtain ⟨y, _ | d, s, u⟩ := π <;> obtain ⟨y', _ | d', s', u'⟩ := π' <;> cases y
  · rfl
  · rcases u with _ | u
    · exact absurd e.symm (h.right _ (.head _))
    · exact absurd (Point.leaf.inj (h.inj _ (.head _) _ (.head _) e)).1 (o rfl u rfl)
  · rcases u' with _ | u'
    · exact absurd e (h.left _ (.head _))
    · exact absurd (Point.leaf.inj (h.inj _ (.head _) _ (.head _) e)).1.symm (o' rfl u' rfl)
  · exact congrArg some (Point.wrap.inj (h.inj _ (.tail _ (.head _)) _ (.tail _ (.head _))
      (Point.leaf.inj (h.inj _ (.head _) _ (.head _) e)).2))
theorem climb_eq {π π' : Path Y D N} (y : π.y = π'.y) (o : π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y)
    (o' : π'.leaf = none → ∀ o ∈ π'.other, o.1 ≠ π'.y) (bs : List (Y → Bool)) (s s' : List N)
    (h : Clean T (T.climb π (bs.zip s)).2 (T.climb π' (bs.zip s')).2)
    (e : (T.climb π (bs.zip s)).1 = (T.climb π' (bs.zip s')).1) : π.leaf = π'.leaf := by
  induction bs generalizing s s' with
  | nil => exact bottom_eq y o o' h e
  | cons b bs ih =>
    rcases s with _ | ⟨a, s⟩ <;> rcases s' with _ | ⟨a', s'⟩
    · exact bottom_eq y o o' h e
    · exact absurd e (bottom_ne h)
    · exact absurd e.symm (bottom_ne h.symm)
    · refine ih s s' h.tail ?_
      have := h.inj _ (.head _) _ (.head _) e
      rw [y] at this
      split at this
      · exact (Point.node.inj this).2
      · exact (Point.node.inj this).1
theorem one_root_proof : OneRoot := by
  intro Pk Y D N T root pk pk' π π' a a' y nb
  have c := clean nb
  have := Point.root.inj (c.inj _ (.head _) _ (.head _) (a.2.2.trans a'.2.2.symm))
  exact ⟨this.1, climb_eq y a.2.1 a'.2.1 _ _ _ c.tail this.2⟩

theorem climb_sibs (π : Path Y D N) (s : List N) (l) : T.climb { π with sibs := s } l = T.climb π l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Tree.climb, ih]
theorem find_filter {l : List (Y × D)} {p : Y × D → Bool} {y : Y} (h : ∀ a, a.1 = y → p a) : find (l.filter p) y = find l y := by
  simp only [find, List.find?_filter]
  congr 2; funext a; by_cases q : a.1 = y <;> simp [q, h]
theorem path_ok (y : Y) (bs : List (Y → Bool)) (l : List (Y × D)) (nd : (l.map (·.1)).Nodup)
    (ap : ∀ a ∈ l, ∀ a' ∈ l, (∀ b ∈ bs, b a.1 = b a'.1) → a.1 = a'.1) :
    let π := T.path y bs l
    π.y = y ∧ π.leaf = find l y ∧ π.sibs.length ≤ bs.length ∧ (π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y) ∧
      (T.climb π (bs.zip π.sibs)).1 = T.node bs l := by
  induction bs generalizing l with
  | nil =>
    rcases l with _ | ⟨a, _ | ⟨a', l⟩⟩
    · simp [Tree.path, Tree.node, find, Tree.climb, Tree.bottom]
    · by_cases q : a.1 = y <;> simp [Tree.path, Tree.node, find, Tree.climb, Tree.bottom, q]
    · have := ap a (by simp) a' (by simp) (by simp); simp [this] at nd
  | cons b bs ih =>
    rcases l with _ | ⟨a, _ | ⟨a', l⟩⟩
    · simp [Tree.path, Tree.node, find, Tree.climb, Tree.bottom]
    · by_cases q : a.1 = y <;> simp [Tree.path, Tree.node, find, Tree.climb, Tree.bottom, q]
    · generalize hl : a :: a' :: l = L at nd ap
      have := ih (L.filter (b ·.1 = b y)) (nd.sublist (List.filter_sublist.map _)) fun u hu v hv e => by
        simp only [List.mem_filter, decide_eq_true_eq] at hu hv
        exact ap u hu.1 v hv.1 (List.forall_mem_cons.2 ⟨hu.2.trans hv.2.symm, e⟩)
      subst hl
      simp only [Tree.path, Tree.node, List.zip_cons_cons, Tree.climb, climb_sibs, List.length_cons] at this ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := this
      refine ⟨h1, h2.trans (find_filter fun u e => by simp [e]), by omega, h4, ?_⟩
      rw [h1, h5]; cases q : b y <;> simp
theorem complete_proof : Complete := by
  intro Pk Y D N T pk l y ap nd
  obtain ⟨h1, h2, h3, h4, h5⟩ := path_ok (T := T) y T.bits l nd fun a _ a' _ => ap _ _
  exact ⟨⟨h3, h4, by rw [h5]; rfl⟩, h1, h2⟩
theorem binds_proof : Binds := by
  intro Pk Y D N T pk pk' l πs y v ap nd ⟨π, m, a, e1, e2⟩ nb
  obtain ⟨h1, h2, h3⟩ := complete_proof Pk Y D N T pk l π.y ap nd
  have := one_root_proof Pk Y D N T _ pk' pk π _ a h1 h2.symm fun b hb => nb b (List.mem_flatMap.2 ⟨π, m, hb⟩)
  exact ⟨this.1, e1 ▸ e2 ▸ this.2.trans h3⟩
end Vrf.Transparency.Merkle
