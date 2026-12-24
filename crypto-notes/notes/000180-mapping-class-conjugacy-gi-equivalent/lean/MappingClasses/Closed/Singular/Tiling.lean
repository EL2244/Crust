import MappingClasses.Circle.Order

/-!
# Tilings by ideal triangles

The paper finds the singular points of a pseudo-Anosov class in a grid of two curves. We find them in a fixed tiling of
the closed surface by ideal triangles. The *tiles* are the complementary regions of a maximal lamination, and the
*leaves* are their sides. This file says what we need to know about the tiling, in terms of the circle at infinity, and
`Spun` constructs one.

Any three points of the circle have exactly one *median*, the tile whose corners alternate with them. It is their median
in the tree that is dual to the tiling.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv

variable {α : Type*} [order : LinearOrder α]

/-- `z` lies on the arc from `a` to `b`, which includes `a` and not `b`. -/
def OnArc (a b z : α) : Prop := z = a ∨ Ccw a z b

section
variable (Tile : α → α → α → Prop)

/-- `z` is a corner of a tile. -/
def Corner (z : α) : Prop := ∃ b c, Tile z b c

/-- The chord between `a` and `b` is a side of a tile. -/
def Leaf (a b : α) : Prop := ∃ c, Tile a b c ∨ Tile b a c

/-- The arc `S` contains a corner, and its last point in counterclockwise order, if it has one, is not a corner. -/
structure Ample (S : Set α) : Prop where
  corner : ∃ z ∈ S, Corner Tile z
  later : ∀ z ∈ S, Corner Tile z → ∃ z' ∈ S, ∃ o ∉ S, Ccw o z z'

/-- The corners of the tile `a`, `b`, `c` alternate with `x`, `y`, `z`. A corner that coincides with one of these points
counts as coming after it. -/
structure IsMedian (x y z a b c : α) : Prop where
  tile : Tile a b c
  fst : OnArc x y a
  snd : OnArc y z b
  trd : OnArc z x c

end

/-- `Tile a b c` says that `a`, `b`, `c` are the corners of a triangle, in counterclockwise order, in a tiling of the
plane that `G` preserves. There are at most `K` orbits of such triples, and only the identity fixes a leaf. -/
structure IsTiling (G : Subgroup (Perm α)) (Tile : α → α → α → Prop) (K : ℕ) : Prop where
  preservesOrder : ∀ γ ∈ G, PreservesOrder γ
  ccw : ∀ {a b c}, Tile a b c → Ccw a b c
  rotate : ∀ {a b c}, Tile a b c → Tile b c a
  not_linked : ∀ {a b c a' b' c'}, Tile a b c → Tile a' b' c' → ¬ Linked a b a' b'
  map : ∀ {γ a b c}, γ ∈ G → Tile a b c → Tile (γ a) (γ b) (γ c)
  free : ∀ {γ a b c}, γ ∈ G → Tile a b c → γ a = a → γ b = b → γ = 1
  few : ∃ F : Finset (α × α × α), F.card ≤ K ∧ ∀ a b c, Tile a b c → ∃ γ ∈ G, (γ a, γ b, γ c) ∈ F
  dense : ∀ {x y}, x ≠ y → ∃ z, Corner Tile z ∧ Ccw x z y
  /-- Sperner's lemma: if the circle is cut into three ample arcs, then some tile has a corner in each. -/
  exists_tile : ∀ {A B C : Set α}, (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, Ccw a b c) → (∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C) →
    Ample Tile A → Ample Tile B → Ample Tile C → ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, Tile a b c

variable {G : Subgroup (Perm α)} {Tile : α → α → α → Prop} {K : ℕ} {γ ψ : Perm α} {a b c d p x y z : α}

omit order in
theorem Leaf.symm (h : Leaf Tile a b) : Leaf Tile b a := h.imp fun _ => Or.symm

/-- Let a map move all corners. Then an invariant arc that contains a corner is ample, since its last point would be
fixed. -/
theorem ample_of_invariant {S : Set α} (hψ : PreservesOrder ψ) (moves : ∀ z, Corner Tile z → ψ z ≠ z)
    (invariant : ∀ z, ψ z ∈ S ↔ z ∈ S) (corner : Corner Tile x) (hx : x ∈ S) (hp : p ∉ S) : Ample Tile S := by
  refine ⟨⟨x, hx, corner⟩, fun z hz corner => ?_⟩
  have hz' := (invariant z).2 hz
  obtain lt | eq | lt := ccw_trichotomy (p := p) (x := ψ z) (y := z) (fun h => hp (h ▸ hz')) fun h => hp (h ▸ hz)
  · exact ⟨ψ⁻¹ z, (invariant _).1 (by simpa using hz), ψ⁻¹ p, mt (invariant _).2 (by simpa using hp),
      by simpa using hψ.inv lt⟩
  · exact absurd eq (moves z corner)
  · exact ⟨ψ z, hz', p, hp, lt⟩

/-- If two triples have the same median, then a point of one can stand in for the corresponding point of the other. -/
theorem IsMedian.ccw {x' y' z' : α} (h : IsMedian Tile x y z a b c) (h' : IsMedian Tile x' y' z' a b c) (o : Ccw x y z)
    (o' : Ccw x' y' z') : Ccw x' y z ∧ Ccw x y' z ∧ Ccw x y z' := by
  have sides {x y z : α} (h : IsMedian Tile x y z a b c) (o : Ccw x y z) :
      Ccw a b c ∧ (x = a ∨ Ccw c x a) ∧ (y = b ∨ Ccw a y b) ∧ (z = c ∨ Ccw b z c) := by
      by_picture [o, h.fst, h.snd, h.trd]
  obtain ⟨abc, hx, hy, hz⟩ := sides h o
  obtain ⟨-, hx', hy', hz'⟩ := sides h' o'
  exact ⟨by by_picture [abc, hx', hy, hz], by by_picture [abc, hx, hy', hz], by by_picture [abc, hx, hy, hz']⟩

namespace IsTiling

variable (t : IsTiling G Tile K)
include t

/-- Being a tiling depends only on the cyclic order, and not on where the circle is opened into a line. -/
theorem reopen {o : LinearOrder α} (same : @Ccw α o = @Ccw α order) : @IsTiling α o G Tile K := by
  have ample {S : Set α} (h : Ample Tile S) : @Ample α order Tile S := @Ample.mk α order _ _ h.1 (same ▸ h.2)
  obtain ⟨preserves, ccw, rotate, not_linked, map, free, few, dense, exists_tile⟩ := t
  simp only [PreservesOrder, Linked, ← same] at preserves ccw not_linked dense exists_tile
  exact ⟨preserves, ccw, rotate, not_linked, map, free, few, dense,
    fun ccw cover hA hB hC => exists_tile ccw cover (ample hA) (ample hB) (ample hC)⟩

theorem corner (h : Leaf Tile a b) : Corner Tile a := by
  obtain ⟨c, h | h⟩ := h
  exacts [⟨_, _, h⟩, ⟨_, _, t.rotate h⟩]

theorem map_leaf (hγ : γ ∈ G) (h : Leaf Tile a b) : Leaf Tile (γ a) (γ b) :=
  h.elim fun c h => ⟨γ c, h.imp (t.map hγ) (t.map hγ)⟩

theorem unlinked (h : Leaf Tile a b) (h' : Leaf Tile c d) : ¬ Linked a b c d := by
  obtain ⟨_, h | h⟩ := h <;> obtain ⟨_, h' | h'⟩ := h' <;> by_picture [t.not_linked h h']

theorem ample_onArc (h : x ≠ y) : Ample Tile {z | OnArc x y z} := by
  obtain ⟨c, corner, hc⟩ := t.dense h
  refine ⟨⟨c, .inr hc, corner⟩, fun z (hz : OnArc x y z) _ => ?_⟩
  obtain ⟨z', -, hz'⟩ := t.dense (show z ≠ y by by_picture [h, hz])
  exact ⟨z', show OnArc x y z' by by_picture [hz, hz'], y, show ¬ OnArc x y y by by_picture [h], hz'.rotate.rotate⟩

/-- Any three points have a median. -/
theorem exists_median (h : Ccw x y z) : ∃ a b c, IsMedian Tile x y z a b c := by
  obtain ⟨a, ha, b, hb, c, hc, tile⟩ := t.exists_tile (A := {p | OnArc x y p}) (B := {p | OnArc y z p})
    (C := {p | OnArc z x p})
    (fun a (ha : OnArc x y a) b (hb : OnArc y z b) c (hc : OnArc z x c) => by by_picture [h, ha, hb, hc])
    (fun p => show OnArc x y p ∨ OnArc y z p ∨ OnArc z x p by by_picture [h])
    (t.ample_onArc h.ne₁₂) (t.ample_onArc h.ne₂₃) (t.ample_onArc h.ne₁₃.symm)
  exact ⟨a, b, c, tile, ha, hb, hc⟩

theorem map_median (hγ : γ ∈ G) (h : IsMedian Tile x y z a b c) : IsMedian Tile (γ x) (γ y) (γ z) (γ a) (γ b) (γ c) :=
  have keeps {x y z : α} (h : OnArc x y z) : OnArc (γ x) (γ y) (γ z) := h.imp (congrArg γ) (t.preservesOrder γ hγ ·)
  ⟨t.map hγ h.tile, keeps h.fst, keeps h.snd, keeps h.trd⟩

theorem rotate_median (h : IsMedian Tile x y z a b c) : IsMedian Tile y z x b c a :=
  ⟨t.rotate h.tile, h.snd, h.trd, h.fst⟩

theorem median_unique {a' b' c' : α} (o : Ccw x y z) (h : IsMedian Tile x y z a b c)
    (h' : IsMedian Tile x y z a' b' c') : a' = a := by
  have le {a b c a' b' c' : α} (h : IsMedian Tile x y z a b c) (h' : IsMedian Tile x y z a' b' c') : ¬ Ccw y a a' := by
    by_picture [o, h.fst, h'.fst, h.snd, h'.trd, t.not_linked h.tile (t.rotate (t.rotate h'.tile))]
  by_picture [o.ne₁₂, h.fst, h'.fst, le h h', le h' h]

/-- A member of `G` that fixes three points fixes their median, so it is trivial. -/
theorem eq_one_of_fixes (hγ : γ ∈ G) (o : Ccw x y z) (hx : γ x = x) (hy : γ y = y) (hz : γ z = z) : γ = 1 := by
  obtain ⟨a, b, c, h⟩ := t.exists_median o
  have h' := t.map_median hγ h
  rw [hx, hy, hz] at h'
  exact t.free hγ h.tile (t.median_unique o h h')
    (t.median_unique o.rotate (t.rotate_median h) (t.rotate_median h'))

/-- Every triple has a translate whose median is in a fixed list. -/
theorem exists_medians : ∃ F : Finset (α × α × α), F.card ≤ K ∧
    ∀ x y z, Ccw x y z → ∃ r ∈ F, ∃ γ ∈ G, IsMedian Tile (γ x) (γ y) (γ z) r.1 r.2.1 r.2.2 :=
  t.few.imp fun _ ⟨few, all⟩ => ⟨few, fun _ _ _ o =>
    let ⟨a, b, c, h⟩ := t.exists_median o
    let ⟨γ, hγ, mem⟩ := all a b c h.tile
    ⟨_, mem, γ, hγ, t.map_median hγ h⟩⟩

/-- The strip between the leaves `p₁ w₁` and `p₂ w₂` is filled by tiles. Take a Dedekind cut between `w₁` and `w₂`, with
the points `L` below it. Then some tile of the strip has a corner `q` below the cut, a corner `w` above it, and its
third corner `p` at the other end of the strip. -/
theorem exists_straddling {p₁ w₁ p₂ w₂ : α} (low : Leaf Tile p₁ w₁) (high : Leaf Tile p₂ w₂) (h₁ : Ccw p₁ w₁ w₂)
    (h₂ : Ccw p₂ w₁ w₂) {L : Set α} (lower : ∀ x ∈ L, ∀ y ∉ L, x < y) (more : ∀ x ∈ L, ∃ y ∈ L, x < y) (mem : w₁ ∈ L)
    (notMem : w₂ ∉ L) : ∃ p q w, Tile p q w ∧ (p = p₁ ∨ OnArc p₂ p₁ p) ∧ w₁ ≤ q ∧ q ∈ L ∧ w ∉ L ∧ w ≤ w₂ := by
  have lt := lower _ mem _ notMem
  obtain ⟨q, hq, w, hw, p, hp : OnArc p₂ w₁ p, tile⟩ := t.exists_tile (A := {z | w₁ ≤ z ∧ z ∈ L})
    (B := {z | z ∉ L ∧ z ≤ w₂ ∨ Ccw w₂ z p₂}) (C := {z | OnArc p₂ w₁ z})
    (fun a ha b hb c (hc : OnArc p₂ w₁ c) => by
      by_picture [lt, h₂, ha.1, lower _ ha.2 _ notMem, hb.imp_left (And.imp_left (lower a ha.2 b)), hc])
    (fun z => by
      obtain h | h | h : w₁ ≤ z ∧ z ≤ w₂ ∨ Ccw w₂ z p₂ ∨ OnArc p₂ w₁ z := by by_picture [lt, h₂]
      exacts [(em (z ∈ L)).imp (⟨h.1, ·⟩) (.inl <| .inl ⟨·, h.2⟩), .inr (.inl (.inr h)), .inr (.inr h)])
    ⟨⟨w₁, ⟨le_rfl, mem⟩, t.corner low.symm⟩, fun z hz _ =>
      let ⟨z', mem', h⟩ := more z hz.2
      ⟨z', ⟨hz.1.trans h.le, mem'⟩, w₂, fun h => notMem h.2, .inr (.inl ⟨h, lower _ mem' _ notMem⟩)⟩⟩
    ⟨⟨w₂, .inl ⟨notMem, le_rfl⟩, t.corner high.symm⟩, fun z hz _ => by
      have out : ¬ (w₁ ∉ L ∧ w₁ ≤ w₂ ∨ Ccw w₂ w₁ p₂) := fun h => h.elim (·.1 mem) h₂.rotate.rotate.asymm
      obtain hz | hz := hz
      · obtain ⟨z', -, hz'⟩ := t.dense h₂.ne₁₃.symm
        exact ⟨z', .inr hz', w₁, out, by by_picture [lower _ mem _ hz.1, hz.2, h₂, hz']⟩
      · obtain ⟨z', -, hz'⟩ := t.dense hz.ne₂₃
        exact ⟨z', .inr (by by_picture [hz, hz']), w₁, out, by by_picture [hz, hz', h₂]⟩⟩
    (t.ample_onArc h₂.ne₁₂)
  have q_lt := lower _ hq.2 _ notMem
  obtain ⟨w_notMem, w_le⟩ := hw.resolve_right
    (by by_picture [hq.1, q_lt, h₂, t.unlinked high (c := q) (d := w) ⟨_, .inl tile⟩])
  exact ⟨p, q, w, t.rotate (t.rotate tile),
    by by_picture [lower _ mem _ w_notMem, w_le, h₁, h₂, hp, t.unlinked low high,
      t.unlinked low (c := w) (d := p) ⟨_, .inl (t.rotate tile)⟩], hq.1, hq.2, w_notMem, w_le⟩

end IsTiling

end MappingClasses.Singular
