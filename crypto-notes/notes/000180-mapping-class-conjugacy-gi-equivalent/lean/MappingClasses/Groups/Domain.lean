import MappingClasses.Groups.Holonomy

/-!
# Generators of the deck group

Choose one lift of every triangle. The deck transformations that pair the sides of these lifts generate the deck group,
so every homomorphism from it is a holonomy. The lifts can be chosen to fit together to a polygon, and then the pairings
of its sides are a free basis.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A fundamental domain: one lift of every triangle, among them the base triangle. -/
structure Domain (T : Triangulation) where
  /-- The beginning of the side that lies over `e`. -/
  corner : Fin T.size → Cusp
  lies_over : ∀ e, T.Over (corner e) (corner (T.next e)) e
  triangle : ∀ e, FareyTriangle (corner e) (corner (T.next e)) (corner (T.next (T.next e)))
  corner_base : corner ⟨0, T.size_pos⟩ = ⊤
  corner_next_base : corner (T.next ⟨0, T.size_pos⟩) = 0

namespace Domain

variable {T : Triangulation} (D : Domain T) {G : Type*} [Group G] {c : Fin T.size → G} {γ : Perm Cusp} {x y : Cusp}

/-- The deck transformation that carries the chosen triangle of `rev e` to the far side of `e`. -/
def pairing (e : Fin T.size) : Perm Cusp := Classical.epsilon fun γ =>
  γ ∈ T.deck ∧ γ (D.corner (T.rev e)) = D.corner (T.next e) ∧ γ (D.corner (T.next (T.rev e))) = D.corner e

private theorem pairing_spec (e : Fin T.size) : D.pairing e ∈ T.deck ∧
    D.pairing e (D.corner (T.rev e)) = D.corner (T.next e) ∧ D.pairing e (D.corner (T.next (T.rev e))) = D.corner e :=
  Classical.epsilon_spec ((D.lies_over (T.rev e)).exists_deck (D.lies_over e).rev)

theorem pairing_mem (e : Fin T.size) : D.pairing e ∈ T.deck := (D.pairing_spec e).1

theorem pairing_corner_rev (e : Fin T.size) : D.pairing e (D.corner (T.rev e)) = D.corner (T.next e) :=
  (D.pairing_spec e).2.1

theorem pairing_corner_next (e : Fin T.size) : D.pairing e (D.corner (T.next (T.rev e))) = D.corner e :=
  (D.pairing_spec e).2.2

theorem pairing_eq {e : Fin T.size} (hγ : γ ∈ modular) (h₁ : γ (D.corner (T.rev e)) = D.corner (T.next e))
    (h₂ : γ (D.corner (T.next (T.rev e))) = D.corner e) : D.pairing e = γ :=
  modular.ext (T.deck_le_modular (D.pairing_mem e)) hγ (D.lies_over (T.rev e)).farey.ne
    ((D.pairing_corner_rev e).trans h₁.symm) ((D.pairing_corner_next e).trans h₂.symm)

theorem isCocycle : T.IsCocycle D.pairing := fun e =>
  D.pairing_eq (inv_mem (T.deck_le_modular (D.pairing_mem e)))
    (by rw [T.rev_rev, Perm.inv_eq_iff_eq, D.pairing_corner_next])
    (by rw [T.rev_rev, Perm.inv_eq_iff_eq, D.pairing_corner_rev])

/-- The product of the pairings along a path carries a chosen triangle to the end of the path. -/
theorem develop_pairing {e : Fin T.size} (h : T.Over x y e) :
    T.develop D.pairing x y (D.corner e) = x ∧ T.develop D.pairing x y (D.corner (T.next e)) = y := by
  induction h with
  | base => rw [D.isCocycle.develops.base]; exact ⟨D.corner_base, D.corner_next_base⟩
  | rev h ih =>
    simpa only [D.isCocycle.develops.rev h, Perm.mul_apply, D.pairing_corner_rev, D.pairing_corner_next] using ih.symm
  | @next x y z e h t ih =>
    have t' := (D.triangle e).map (T.deck_le_modular (D.isCocycle.develop_mem D.pairing_mem h.farey))
    rw [ih.1, ih.2] at t'
    rw [D.isCocycle.develops.next t]
    exact ⟨ih.2, t'.unique t⟩

theorem develop_pairing_eq (hγ : γ ∈ T.deck) (e : Fin T.size) :
    T.develop D.pairing (γ (D.corner e)) (γ (D.corner (T.next e))) = γ :=
  have h := (D.lies_over e).map hγ
  T.deck_ext (D.isCocycle.develop_mem D.pairing_mem h.farey) hγ (D.lies_over e).farey.ne (D.develop_pairing h).1
    (D.develop_pairing h).2

/-- A deck transformation is the product of the pairings of the edges that it crosses. -/
theorem holonomy_eq_self (hγ : γ ∈ T.deck) : T.holonomy D.pairing γ = γ := by
  simpa only [D.corner_base, D.corner_next_base, Triangulation.holonomy] using D.develop_pairing_eq hγ ⟨0, T.size_pos⟩

/-- A peripheral loop, written in the generators. -/
theorem loop_corner {e : Fin T.size} {n : ℕ} (hn : MulAction.period (T.next * T.rev) e = n) :
    T.loop (D.corner e) = (T.readAround D.pairing e n)⁻¹ := by
  have one : T.develop D.pairing (D.corner e) (D.corner (T.next e)) = 1 := D.develop_pairing_eq T.deck.one_mem e
  simpa [one, D.holonomy_eq_self (T.loop_mem _)] using D.isCocycle.holonomy_loop (D.lies_over e) hn

/-- The pairings generate the deck group. -/
theorem closure_pairing : Subgroup.closure (Set.range D.pairing) = T.deck :=
  le_antisymm ((Subgroup.closure_le _).2 fun _ ⟨e, eq⟩ => eq ▸ D.pairing_mem e) fun _ hγ =>
    D.holonomy_eq_self hγ ▸ D.isCocycle.holonomy_mem (fun e => Subgroup.subset_closure ⟨e, rfl⟩) hγ

/-- A homomorphism is the holonomy of its values on the pairings. -/
theorem holonomy_hom (f : T.deck →* G) : (T.IsCocycle fun e => f ⟨D.pairing e, D.pairing_mem e⟩) ∧
    ∀ γ, T.holonomy (fun e => f ⟨D.pairing e, D.pairing_mem e⟩) γ.1 = f γ := by
  have hc : T.IsCocycle fun e => (⟨D.pairing e, D.pairing_mem e⟩ : T.deck) := fun e => Subtype.ext (D.isCocycle e)
  refine ⟨hc.map f, fun γ => (hc.holonomy_map f γ.2).trans (congrArg f (Subtype.ext ?_))⟩
  exact (hc.holonomy_map T.deck.subtype γ.2).symm.trans (D.holonomy_eq_self γ.2)

theorem hom_ext {f g : T.deck →* G} (h : ∀ e, f ⟨D.pairing e, D.pairing_mem e⟩ = g ⟨D.pairing e, D.pairing_mem e⟩) :
    f = g :=
  MonoidHom.ext fun γ => by rw [← (D.holonomy_hom f).2, ← (D.holonomy_hom g).2, funext h]

theorem holonomy_pairing (hc : T.IsCocycle c) (e : Fin T.size) :
    T.holonomy c (D.pairing e) = T.develop c (D.corner e) (D.corner (T.next e)) * c e *
      (T.develop c (D.corner (T.rev e)) (D.corner (T.next (T.rev e))))⁻¹ := by
  refine eq_mul_inv_of_mul_eq ?_
  rw [← hc.develop_apply (D.pairing_mem e) (D.lies_over _).farey, D.pairing_corner_rev, D.pairing_corner_next,
    hc.develops.rev (D.lies_over e)]

/-- If a cocycle is trivial on enough inner edges to connect the domain, then its holonomy takes the pairing of each
edge to what is written on that edge. -/
theorem holonomy_pairing_of_reach (hc : T.IsCocycle c) (reach : ∀ e,
    Relation.ReflTransGen (fun a b => b = T.next a ∨ b = T.rev a ∧ D.pairing a = 1 ∧ c a = 1) ⟨0, T.size_pos⟩ e)
    (e : Fin T.size) : T.holonomy c (D.pairing e) = c e := by
  have inside (e : Fin T.size) : T.develop c (D.corner e) (D.corner (T.next e)) = 1 := by
    induction reach e with
    | refl => rw [D.corner_base, D.corner_next_base, hc.develops.base]
    | @tail a _ _ step ih =>
      obtain rfl | ⟨rfl, one, one'⟩ := step
      · rw [hc.develops.next (D.triangle a), ih]
      · simpa [one, one', hc.holonomy_one, ih] using (D.holonomy_pairing hc a).symm
  simp [D.holonomy_pairing hc, inside]

/-- The chosen triangles fit together to a polygon. Its diagonals are the edges whose pairing is trivial. -/
def IsPolygon : Prop :=
  ∀ e, Relation.ReflTransGen (fun a b => b = T.next a ∨ b = T.rev a ∧ D.pairing a = 1) ⟨0, T.size_pos⟩ e

/-- The side pairings of a polygon are a free basis: they can be sent anywhere. -/
theorem IsPolygon.holonomy_pairing {D : Domain T} (hD : D.IsPolygon) (hc : T.IsCocycle c)
    (diagonal : ∀ e, D.pairing e = 1 → c e = 1) (e : Fin T.size) : T.holonomy c (D.pairing e) = c e := by
  refine D.holonomy_pairing_of_reach hc (fun e => Relation.ReflTransGen.mono (fun _ _ step => ?_) _ _ (hD e)) e
  exact step.imp_right (.imp_right fun one => ⟨one, diagonal _ one⟩)

end Domain

/-! ## Building a polygon, one triangle at a time -/

/-- A patch consists of triangles that hang together and lie over different triangles of `T`. It is given by the set `S`
of their oriented sides. -/
private structure IsPatch (T : Triangulation) (S : Cusp → Cusp → Prop) : Prop where
  base : S ⊤ 0
  farey : ∀ {x y}, S x y → Farey x y
  next : ∀ {x y z}, S x y → FareyTriangle x y z → S y z
  unique : ∀ {x y u v}, S x y → S u v → T.under x y = T.under u v → x = u
  connected : ∀ P : Cusp → Cusp → Prop, P ⊤ 0 → (∀ x y, S x y → S y x → P x y → P y x) →
    (∀ x y z, FareyTriangle x y z → P x y → P y z) → ∀ x y, S x y → P x y

/-- The three sides of a single triangle. -/
private theorem exists_sides (T : Triangulation) {a b : Cusp} (h : Farey a b) : ∃ S : Cusp → Cusp → Prop,
    S a b ∧ (∀ x y z, S x y → FareyTriangle x y z → S y z) ∧
    (∀ x y u v, S x y → S u v → T.under x y = T.under u v → x = u) ∧
    ∀ P : Cusp → Cusp → Prop, (∀ x y z, FareyTriangle x y z → P x y → P y z) → ∀ x y, S x y → (P x y ↔ P a b) := by
  obtain ⟨c, t⟩ : ∃ c, FareyTriangle a b c := ⟨_, h.triangle⟩
  refine ⟨fun x y => x = a ∧ y = b ∨ x = b ∧ y = c ∨ x = c ∧ y = a, .inl ⟨rfl, rfl⟩, ?_, ?_, fun P next => ?_⟩
  · rintro x y z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t'
    exacts [.inr (.inl ⟨rfl, t'.unique t⟩), .inr (.inr ⟨rfl, t'.unique t.rotate⟩),
      .inl ⟨rfl, t'.unique t.rotate.rotate⟩]
  · have ne {x y z : Cusp} (t : FareyTriangle x y z) : T.under y z ≠ T.under x y := T.under_next t ▸ T.next_ne _
    have := ne t
    have := ne t.rotate
    have := ne t.rotate.rotate
    clear ne
    grind
  · have := next _ _ _ t
    have := next _ _ _ t.rotate
    have := next _ _ _ t.rotate.rotate
    clear next
    grind

/-- A patch can be extended across a side, if the triangle there is not yet represented. -/
private theorem IsPatch.extend {T : Triangulation} {S : Cusp → Cusp → Prop} (hS : IsPatch T S) {a b : Cusp}
    (side : S a b) (new : ¬ ∃ x y, S x y ∧ T.under x y = T.under b a) :
    ∃ S', IsPatch T S' ∧ S' b a ∧ ∀ x y, S x y → S' x y := by
  obtain ⟨N, first, next, unique, around⟩ := exists_sides T (hS.farey side).symm
  have apart {x y u v : Cusp} (h : S x y) (h' : N u v) : T.under x y ≠ T.under u v := fun eq => new <|
    (around (fun u v => ∃ x y, S x y ∧ T.under x y = T.under u v) (fun u v w t ⟨x, y, h, eq⟩ =>
      ⟨_, _, hS.next h (hS.farey h).triangle, by rw [T.under_next t, T.under_next (hS.farey h).triangle, eq]⟩) u v h').1
      ⟨x, y, h, eq⟩
  refine ⟨fun x y => S x y ∨ N x y, ⟨.inl hS.base, ?_, fun h t => h.imp (hS.next · t) (next _ _ _ · t), ?_, ?_⟩,
    .inr first, fun _ _ => .inl⟩
  · rintro x y (h | h)
    exacts [hS.farey h, (around Farey (fun _ _ _ t _ => t.rotate.farey) x y h).2 (hS.farey side).symm]
  · rintro x y u v (h | h) (h' | h') eq
    exacts [hS.unique h h' eq, (apart h h' eq).elim, (apart h' h eq.symm).elim, unique _ _ _ _ h h' eq]
  · intro P base rev next
    have old := hS.connected P base (fun x y h h' => rev x y (.inl h) (.inl h')) next
    rintro x y (h | h)
    exacts [old x y h, (around P next x y h).2 (rev a b (.inl side) (.inr first) (old a b side))]

/-- A largest patch covers the surface. -/
private theorem exists_isPatch (T : Triangulation) : ∃ S, IsPatch T S ∧ ∀ e, ∃ x y, S x y ∧ T.under x y = e := by
  have some : ∃ S, IsPatch T S := by
    obtain ⟨S, first, next, unique, around⟩ := exists_sides T farey_base
    exact ⟨S, first, fun h => (around Farey (fun _ _ _ t _ => t.rotate.farey) _ _ h).2 farey_base, next _ _ _,
      unique _ _ _ _, fun P base _ next x y h => (around P next x y h).2 base⟩
  obtain ⟨S, hS, largest⟩ := exists_maximalFor_of_wellFoundedGT _ (fun S => {e | ∃ x y, S x y ∧ T.under x y = e}) some
  have closed {a b : Cusp} (side : S a b) : ∃ x y, S x y ∧ T.under x y = T.under b a := by_contra fun new =>
    let ⟨_, hS', added, old⟩ := hS.extend side new
    new (largest hS' (fun _ ⟨x, y, h, eq⟩ => ⟨x, y, old x y h, eq⟩) ⟨b, a, added, rfl⟩)
  refine ⟨S, hS, fun e => ?_⟩
  induction T.connected (T.under ⊤ 0) e with
  | refl => exact ⟨_, _, hS.base, rfl⟩
  | tail _ step ih =>
    obtain ⟨x, y, h, rfl⟩ := ih
    obtain rfl | rfl := step
    exacts [T.under_rev (hS.farey h) ▸ closed h,
      ⟨_, _, hS.next h (hS.farey h).triangle, T.under_next (hS.farey h).triangle⟩]

namespace Triangulation

variable (T : Triangulation) {G E : Type*} [Group G] [Group E]

/-- Every surface has a fundamental polygon. -/
theorem exists_isPolygon : ∃ D : Domain T, D.IsPolygon := by
  obtain ⟨S, hS, onto⟩ := exists_isPatch T
  choose s t side under using onto
  have first {x y : Cusp} (h : S x y) : s (T.under x y) = x := hS.unique (side _) h (under _)
  have second {x y : Cusp} (h : S x y) : s (T.next (T.under x y)) = y :=
    T.under_next (hS.farey h).triangle ▸ first (hS.next h (hS.farey h).triangle)
  obtain rfl : t = fun e => s (T.next e) := funext fun e => by rw [← second (side e), under]
  have triangle (e : Fin T.size) : FareyTriangle (s e) (s (T.next e)) (s (T.next (T.next e))) := by
    have t := (hS.farey (side e)).triangle
    have third := second (hS.next (side e) t)
    rw [T.under_next t, under] at third
    exact third ▸ t
  let D : Domain T := ⟨s, fun e => over_iff.2 ⟨hS.farey (side e), under e⟩, triangle, T.under_base ▸ first hS.base,
    T.under_base ▸ second hS.base⟩
  refine ⟨D, fun e => ?_⟩
  rw [← under e, ← T.under_base]
  refine hS.connected (fun x y => Relation.ReflTransGen _ (T.under ⊤ 0) (T.under x y)) .refl (fun x y h h' ih => ?_)
    (fun x y z t ih => ih.tail (.inl (T.under_next t))) _ _ (side e)
  have rev := T.under_rev (hS.farey h)
  exact ih.tail (.inr ⟨rev, D.pairing_eq (one_mem _) (rev ▸ (first h').trans (second h).symm)
    (rev ▸ (second h').trans (first h).symm)⟩)

/-- Every homomorphism from the deck group is a holonomy. -/
theorem exists_isCocycle (f : T.deck →* G) : ∃ c : Fin T.size → G, T.IsCocycle c ∧ ∀ γ, T.holonomy c γ.1 = f γ :=
  let ⟨D, _⟩ := T.exists_isPolygon
  ⟨_, D.holonomy_hom f⟩

/-- A homomorphism from the deck group can be lifted to any extension. -/
theorem exists_hom_lift (f : T.deck →* G) (π : E →* G) (onto : ∀ γ, ∃ a, π a = f γ) :
    ∃ g : T.deck →* E, ∀ γ, π (g γ) = f γ := by
  obtain ⟨D, -⟩ := T.exists_isPolygon
  obtain ⟨hf, holonomy⟩ := D.holonomy_hom f
  choose a ha using fun e => onto ⟨D.pairing e, D.pairing_mem e⟩
  have hc : T.IsCocycle fun e => if e < T.rev e then a e else (a (T.rev e))⁻¹ := fun e => by
    obtain lt | lt := lt_or_gt_of_ne (T.rev_ne e) <;> simp [T.rev_rev, lt, lt.not_gt]
  refine ⟨hc.hom, fun γ => ?_⟩
  rw [hc.hom_apply, ← hc.holonomy_map π γ.2, ← holonomy]
  congr 1
  funext e
  split
  exacts [ha e, by rw [map_inv, ha]; exact inv_eq_iff_eq_inv.2 (hf e)]

end Triangulation

end MappingClasses
