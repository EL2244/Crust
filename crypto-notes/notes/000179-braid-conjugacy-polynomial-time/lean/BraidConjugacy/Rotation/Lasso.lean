import BraidConjugacy.Rotation.Face

/-!
# Lassos

Follow a loop `a` until it first meets itself, and return along its beginning. The result is a simple loop, a lasso.

A circular order does not say which self-crossing comes first. So we push a spine ahead of us as we go along `a`: each
edge that we meet is replaced by the two loops that lead to its ends. These are simple until `a` meets itself.
-/

noncomputable section

namespace BraidConjugacy.Rotation

variable {G : Type*} [Group G] [LinearOrder G] [CircularGroup G] {w : G → ℕ} {S S₀ : Set G} {a u v z : G}

/-- The edge from `u` to `v` is the first that `a` crosses: no edge enters the triangle with corners `1`, `u`, `v`. -/
structure FirstEdge (S : Set G) (a u v : G) : Prop where
  mem : u⁻¹ * v ∈ S
  one_lt : 1 < u
  left : u < a
  right : a < v
  clear_left : Clear S 1 u
  clear_right : Clear S 1 v

theorem IsSpine.clear_edge (hS : IsSpine S) (e : u⁻¹ * v ∈ S) : Clear S u v := by simpa using (hS.clear _ e).mul u

theorem IsSpine.clear_one_iff (hS : IsSpine S) : Clear S 1 a ↔ ∀ x y, x⁻¹ * y ∈ S → ¬ (1 < x ∧ x < a ∧ a < y) := by
  simp only [Clear, cross_one_iff, not_or]
  exact ⟨fun h x y e => (h x y e).1, fun h x y e => ⟨h x y e, h y x (by simpa using hS.inv_mem _ e)⟩⟩

theorem exists_firstEdge (hS : IsSpine S) (fin : (across S 1 a).Finite) (h : ¬ Clear S 1 a) :
    ∃ u v, FirstEdge S a u v := by
  let E : Set (G × G) := {e | e.1⁻¹ * e.2 ∈ S ∧ 1 < e.1 ∧ e.1 < a ∧ a < e.2}
  have fin : E.Finite := fin.subset fun e h => ⟨h.1, cross_one_iff.2 (.inl h.2)⟩
  obtain ⟨e, he, least⟩ := Set.exists_min_image E Prod.fst fin
    (Classical.byContradiction fun k => h (hS.clear_one_iff.2 fun x y e c => k ⟨(x, y), e, c⟩))
  obtain ⟨⟨u, v⟩, ⟨⟨mem, h₁, h₂, h₃⟩, (eq : u = e.1)⟩, greatest⟩ :=
    Set.exists_max_image {f | f ∈ E ∧ f.1 = e.1} Prod.snd (fin.subset fun _ h => h.1) ⟨e, he, rfl⟩
  have outermost (x y : G) (k : x⁻¹ * y ∈ S) : ¬ (1 < x ∧ x < u ∧ u < y) ∧ ¬ (1 < x ∧ x < v ∧ v < y) := by
    have l : 1 < x ∧ x < a ∧ a < y → u ≤ x := fun c => eq ▸ least (x, y) ⟨k, c⟩
    have g : 1 < x ∧ x < a ∧ a < y → x = u → y ≤ v := fun c i => greatest (x, y) ⟨⟨k, c⟩, i.trans eq⟩
    have c : ¬ Cross u v x y := hS.clear_edge mem x y k
    have : u < a ∧ a < v := ⟨h₂, h₃⟩
    by_picture [this, l, g, c]
  exact ⟨u, v, mem, h₁, h₂, h₃, hS.clear_one_iff.2 fun x y k => (outermost x y k).1,
    hS.clear_one_iff.2 fun x y k => (outermost x y k).2⟩

namespace FirstEdge

/-- Two copies of the first triangle can overlap only by passing right across each other, and then `a` crosses
itself. -/
theorem overlap (h : FirstEdge S a u v) (z : G) :
    (z ∈ crossings u u → z ∈ crossings a a) ∧ (z ∈ crossings v v → z ∈ crossings a a) ∧
      (z ∈ crossings u v → z ∈ crossings u u ∨ z ∈ crossings v v ∨ z = v ∧ z ∈ crossings a a) := by
  obtain ⟨mem, h₁, h₂, h₃, cu, cv⟩ := h
  have e : (z * u)⁻¹ * (z * v) ∈ S := by simpa [mul_assoc] using mem
  have o₁ := CircularGroup.cyc_mul z (.inl ⟨h₁, h₂⟩)
  have o₂ := CircularGroup.cyc_mul z (.inl ⟨h₁.trans h₂, h₃⟩)
  have c₁ := cu _ _ e
  have c₂ := cv _ _ e
  have c₃ := cu.mul z _ _ mem
  have c₄ := cv.mul z _ _ mem
  have one := CircularGroup.one_le (G := G)
  simp only [crossings, Set.mem_ofPred_eq, mul_one] at o₁ o₂ c₃ c₄ ⊢
  have moved : z * u = u → z = 1 := mul_eq_right.1
  by_picture [h₁, h₂, h₃, one (z * u), one (z * v), c₁, c₂, one z, moved, c₃, c₄, one (z * a), o₁, o₂]

/-- Unless `a` has met itself, we can replace the first edge by the two other sides of the first triangle. -/
theorem replace (hS : IsSpine S) (h : FirstEdge S a u v) (su : Simple u) (sv : Simple v) (nv : v ∉ crossings a a) :
    IsSpine (S \ {u⁻¹ * v, v⁻¹ * u} ∪ {u, u⁻¹, v, v⁻¹}) := by
  have uv : Apart u v := fun z c => by
    obtain k | k | ⟨rfl, k⟩ := (h.overlap z).2.2 c
    exacts [su z k, sv z k, nv k]
  have apart {p s : G} (c : Clear S 1 p) (hs : s ∈ S) : Apart p s := fun z => c z (z * s) (by simpa using hs)
  have new {p s : G} (hp : p ∈ ({u, u⁻¹, v, v⁻¹} : Set G)) (hu : Apart u s) (hv : Apart v s) : Apart p s := by
    obtain rfl | rfl | rfl | rfl := hp
    exacts [hu, hu.inv_left, hv, hv.inv_left]
  refine ⟨?_, fun s hs x y e => ?_, fun g => (Subgroup.closure_le _).2 (fun s hs => ?_) (hS.generates g)⟩
  · rintro s (⟨hs, ne⟩ | hs)
    · refine .inl ⟨hS.inv_mem s hs, fun k => ne ?_⟩
      simpa [inv_eq_iff_eq_inv, or_comm] using k
    · obtain rfl | rfl | rfl | rfl := hs <;> exact .inr (by simp)
  · suffices Apart s (x⁻¹ * y) by simpa [crossings] using this x
    obtain hs | hs := hs <;> obtain e | e := e
    · exact apart (hS.clear s hs.1) e.1
    · exact (new e (apart h.clear_left hs.1) (apart h.clear_right hs.1)).symm
    · exact new hs (apart h.clear_left e.1) (apart h.clear_right e.1)
    · exact new hs (new e su uv.symm).symm (new e uv sv).symm
  · set H := Subgroup.closure (S \ {u⁻¹ * v, v⁻¹ * u} ∪ {u, u⁻¹, v, v⁻¹})
    have hu : u ∈ H := Subgroup.subset_closure (.inr (by simp))
    have hv : v ∈ H := Subgroup.subset_closure (.inr (by simp))
    by_cases k : s ∈ ({u⁻¹ * v, v⁻¹ * u} : Set G)
    · obtain rfl | rfl := k
      exacts [H.mul_mem (H.inv_mem hu) hv, H.mul_mem (H.inv_mem hv) hu]
    · exact Subgroup.subset_closure (.inl ⟨hs, k⟩)

/-- Unless `a` has met itself, the first edge is not a copy of another side of the first triangle. -/
theorem notMem_sides (h : FirstEdge S a u v) (nu : u ∉ crossings a a) (nv : v ∉ crossings a a) :
    u⁻¹ * v ∉ ({u, u⁻¹, v, v⁻¹} : Set G) := by
  obtain ⟨mem, h₁, h₂, h₃, cu, cv⟩ := h
  have folded (z : G) (k : z = u ∧ z * u = v ∨ z = v ∧ z * v = u) : z ∈ crossings a a := by
    have e : (z * u)⁻¹ * (z * v) ∈ S := by simpa [mul_assoc] using mem
    have o₁ := CircularGroup.cyc_mul z (.inl ⟨h₁, h₂⟩)
    have o₂ := CircularGroup.cyc_mul z (.inl ⟨h₁.trans h₂, h₃⟩)
    have c₁ := cu _ _ e
    have c₂ := cv _ _ e
    have one := CircularGroup.one_le (G := G)
    simp only [crossings, Set.mem_ofPred_eq, mul_one] at o₁ o₂ ⊢
    by_picture [h₁, h₂, h₃, k, one (z * u), one (z * v), c₁, c₂, one (z * a), o₁, o₂]
  rintro (k | k | k | k)
  · exact nu (folded u (.inl ⟨rfl, (inv_mul_eq_iff_eq_mul.1 k).symm⟩))
  · exact (h₁.trans (h₂.trans h₃)).ne' (by simpa using k)
  · exact h₁.ne' (by simpa using k)
  · have k : u⁻¹ * v = v⁻¹ := k
    exact nv (folded v (.inr ⟨rfl, eq_mul_inv_iff_mul_eq.1 (inv_mul_eq_iff_eq_mul.1 k)⟩))

end FirstEdge

/-- The chord from `p` to `q` crosses the chord from `x` to `y` or shares an end with it. -/
def Touches (p q x y : G) : Prop := Cross p q x y ∨ x = p ∨ x = q ∨ y = p ∨ y = q

/-- The loops that follow `a`, then part of a loop of `S`, and then return along `a`. All our spines consist of such
loops, and there are finitely many. -/
def detours (S : Set G) (a : G) : Set G := {z | ∃ x y, x⁻¹ * y ∈ S ∧ Touches 1 a x y ∧ Touches z (z * a) x y}

theorem Touches.mul {p q x y : G} (h : Touches p q x y) (g : G) : Touches (g * p) (g * q) (g * x) (g * y) := by
  simpa only [Touches, mul_right_inj] using h.imp_left (·.mul g)

theorem inv_mem_detours (h : z ∈ detours S a) : z⁻¹ ∈ detours S a :=
  let ⟨x, y, e, h₁, h₂⟩ := h
  ⟨z⁻¹ * x, z⁻¹ * y, by simpa [mul_assoc] using e, by simpa using h₂.mul z⁻¹, by simpa using h₁.mul z⁻¹⟩

theorem IsLength.detours_finite (hw : IsLength w) (hS : S.Finite) (a : G) : (detours S a).Finite := by
  have ends : ({1, a} : Set G).Finite := (Set.finite_singleton a).insert 1
  have fin : {x | ∃ y, x⁻¹ * y ∈ S ∧ Touches 1 a x y}.Finite := by
    refine (((hw.across_finite hS 1 a).image Prod.fst).union (ends.union (ends.image2 (· * ·⁻¹) hS))).subset ?_
    rintro x ⟨y, e, h | h⟩
    · exact .inl ⟨(x, y), ⟨e, h⟩, rfl⟩
    · exact .inr ((or_assoc.2 h).imp id fun h => ⟨y, h, _, e, by simp⟩)
  refine (fin.image2 (· * ·⁻¹) fin).subset fun z ⟨x, y, e, h₁, h₂⟩ => ?_
  exact ⟨x, ⟨y, e, h₁⟩, z⁻¹ * x, ⟨z⁻¹ * y, by simpa [mul_assoc] using e, by simpa using h₂.mul z⁻¹⟩, by simp⟩

theorem FirstEdge.mem_detours (h : FirstEdge S a u v) (e : u⁻¹ * v ∈ detours S₀ a) (nu : u ∉ crossings a a)
    (nv : v ∉ crossings a a) (ua : u * a ≠ 1) (va : v * a ≠ 1) : u ∈ detours S₀ a ∧ v ∈ detours S₀ a := by
  obtain ⟨-, h₁, h₂, h₃, -, -⟩ := h
  obtain ⟨x, y, e, tu, tv⟩ := e
  replace tu : Touches u (u * a) (u * x) (u * y) := by simpa using tu.mul u
  replace tv : Touches v (v * a) (u * x) (u * y) := by simpa [mul_assoc] using tv.mul u
  replace e : (u * x)⁻¹ * (u * y) ∈ S₀ := by simpa [mul_assoc] using e
  suffices Cross 1 a (u * x) (u * y) from ⟨⟨_, _, e, .inl this, tu⟩, _, _, e, .inl this, tv⟩
  have l₁ : 1 < u * a := (CircularGroup.one_le _).lt_of_ne' ua
  have l₂ : u * a < a := lt_of_le_of_ne (le_of_not_gt fun k => nu (cross_one_iff.2 (.inl ⟨h₁, h₂, k⟩)))
    (by simpa using h₁.ne')
  have l₃ : a < v * a := lt_of_le_of_ne
    (le_of_not_gt fun k => nv (cross_one_iff.2 (.inr ⟨(CircularGroup.one_le _).lt_of_ne' va, k, h₃⟩)))
    (by simpa using (h₁.trans (h₂.trans h₃)).ne')
  have left : 1 < u * x ∧ u * x < a ∨ 1 < u * y ∧ u * y < a := by by_picture [h₁, h₂, l₁, l₂, tu]
  have right : a < u * x ∨ a < u * y := by by_picture [h₃, l₃, tv]
  by_picture [left, right]

/-- **Every loop that crosses itself has a simple self-crossing.** -/
theorem IsLength.exists_lasso [Group.FG G] (hw : IsLength w) (ha : ¬ Simple a) : ∃ y, y ∈ returns a a := by
  obtain ⟨S₀, fin₀, hS₀⟩ := hw.exists_spine
  have fin := hw.detours_finite fin₀ a
  have crossings_finite (u : G) : (crossings u u).Finite :=
    ((hw.across_finite (Set.finite_singleton u) 1 u).image Prod.fst).subset fun v h => ⟨(v, v * u), ⟨by simp, h⟩, rfl⟩
  by_contra none
  have simple {S : Set G} {u : G} (hS : IsSpine S) (c : Clear S 1 u) (sub : ∀ z ∈ crossings u u, z ∈ crossings a a) :
      Simple u := Classical.byContradiction fun h =>
    let ⟨y, hy⟩ := exists_lasso_of_clear hS (crossings_finite u) c h
    none ⟨y, sub y hy.1, hy.2⟩
  have first {S : Set G} (hS : IsSpine S) (sub : S ⊆ detours S₀ a) : ∃ u v, FirstEdge S a u v :=
    exists_firstEdge hS (hw.across_finite (fin.subset sub) 1 a) fun c => ha (simple hS c fun _ h => h)
  -- Without a lasso we could push the spine forever, but each step leaves fewer detours between `u` and `v`.
  have push (k : ℕ) : ∀ S u v, IsSpine S → S ⊆ detours S₀ a → FirstEdge S a u v →
      {z | z ∈ detours S₀ a ∧ u ≤ z ∧ z ≤ v}.ncard ≠ k := by
    induction k using Nat.strong_induction_on with | _ k ih => ?_
    rintro S u v hS sub h rfl
    have su := simple hS h.clear_left fun z => (h.overlap z).1
    have sv := simple hS h.clear_right fun z => (h.overlap z).2.1
    have nu : u ∉ crossings a a := fun c => none ⟨u, c, su⟩
    have nv : v ∉ crossings a a := fun c => none ⟨v, c, sv⟩
    have ne {u : G} (su : Simple u) : u * a ≠ 1 := fun e => ha (eq_inv_of_mul_eq_one_right e ▸ su.inv)
    obtain ⟨du, dv⟩ := h.mem_detours (sub h.mem) nu nv (ne su) (ne sv)
    have hS' := h.replace hS su sv nv
    have sub' : S \ {u⁻¹ * v, v⁻¹ * u} ∪ {u, u⁻¹, v, v⁻¹} ⊆ detours S₀ a := by
      rintro s (hs | hs)
      · exact sub hs.1
      · obtain rfl | rfl | rfl | rfl := hs
        exacts [du, inv_mem_detours du, dv, inv_mem_detours dv]
    obtain ⟨u', v', h'⟩ := first hS' sub'
    have l : u ≤ u' := le_of_not_gt fun k =>
      hS'.clear_one_iff.1 (hS'.clear u (.inr (by simp))) _ _ h'.mem ⟨h'.one_lt, k, h.left.trans h'.right⟩
    have r : v' ≤ v := le_of_not_gt fun k =>
      hS'.clear_one_iff.1 (hS'.clear v (.inr (by simp))) _ _ h'.mem ⟨h'.one_lt, h'.left.trans h.right, k⟩
    refine ih _ (Set.ncard_lt_ncard ⟨fun z hz => ⟨hz.1, l.trans hz.2.1, hz.2.2.trans r⟩, fun k => ?_⟩
      (fin.subset fun _ h => h.1)) _ u' v' hS' sub' h' rfl
    have uv := (h.left.trans h.right).le
    obtain rfl : u = u' := l.antisymm (k ⟨du, le_rfl, uv⟩).2.1
    obtain rfl : v' = v := r.antisymm (k ⟨dv, uv, le_rfl⟩).2.2
    exact h'.mem.elim (fun k => k.2 (.inl rfl)) (h.notMem_sides nu nv)
  have sub₀ : S₀ ⊆ detours S₀ a := fun s hs => ⟨1, s, by simpa using hs, by simp [Touches], by simp [Touches]⟩
  obtain ⟨u, v, h⟩ := first hS₀ sub₀
  exact push _ S₀ u v hS₀ sub₀ h rfl

end BraidConjugacy.Rotation
