import FourSphere.Homotopy.Equivalence
import FourSphere.Homotopy.Gluing

/-!
# Van Kampen's theorem

If two open sets with a path connected intersection cover a space, then its fundamental group is the pushout of theirs.
The reason is that holonomies on the two sets glue, and do so in only one way.
-/
noncomputable section

namespace FourSphere

open Set Function Holonomy Monoid Monoid.Coprod

variable {E G G₁ G₂ : Type} [TopologicalSpace E] [Group G] [Group G₁] [Group G₂] {X A B W : Set E} {w : E}

/-- The loops in a subspace at one of its points. -/
abbrev Loop (hw : w ∈ X) : Type := Path (⟨w, hw⟩ : X) ⟨w, hw⟩

/-- The open subsets `A` and `B` cover `X`, and meet in the path connected set `W`. -/
structure IsSplitting (X A B W : Set E) : Prop where
  left : IsOpenIn A X
  right : IsOpenIn B X
  cover : X ⊆ A ∪ B
  inter : ∀ x, x ∈ W ↔ x ∈ A ∧ x ∈ B
  connected : IsPathConnected W

namespace IsSplitting

variable (s : IsSplitting X A B W)
include s

theorem subset_left : W ⊆ A := fun x hx => ((s.inter x).1 hx).1

theorem subset_right : W ⊆ B := fun x hx => ((s.inter x).1 hx).2

theorem isOpenIn_cond : ∀ i, IsOpenIn (cond i A B) X | true => s.left | false => s.right

theorem exists_mem_cond (x : E) (hx : x ∈ X) : ∃ i, x ∈ cond i A B := (s.cover hx).elim (⟨true, ·⟩) (⟨false, ·⟩)

theorem isPathConnected (hA : IsPathConnected A) (hB : IsPathConnected B) : IsPathConnected X :=
  let ⟨w, hw⟩ := s.connected.nonempty
  s.cover.antisymm (union_subset s.left.subset s.right.subset) ▸ hA.union hB ⟨w, (s.inter w).1 hw⟩

theorem isPathConnected_left (hX : IsPathConnected X) : IsPathConnected A := by
  obtain ⟨w, hw⟩ := s.connected.nonempty
  have inW {y} (hy : y ∈ W) : JoinedIn A w y := (s.connected.joinedIn w hw y hy).mono s.subset_left
  refine ⟨w, s.subset_left hw, fun y hy => Path.induction_on_cover s.isOpenIn_cond s.exists_mem_cond
    (P := fun {x y} _ => (↑x ∈ A → JoinedIn A w x) → ↑y ∈ A → JoinedIn A w y) ?_ (fun _ _ f g h => g (f h)) (fun _ => id)
    (hX.path ⟨w, s.left.subset (s.subset_left hw)⟩ ⟨y, s.left.subset hy⟩) (fun _ => inW hw) hy⟩
  rintro (_ | _) x y p mem h hy
  · exact inW ((s.inter y).2 ⟨hy, p.target_mem mem⟩)
  · exact (h (p.source_mem mem)).trans ⟨p.map continuous_subtype_val, mem⟩

/-- Holonomies that agree on the loops of the overlap can be glued. -/
theorem exists_glue (hw : w ∈ W) (a : Holonomy A G) (b : Holonomy B G)
    (agree : ∀ p : Loop hw, a.hol (p.mono s.subset_left) = b.hol (p.mono s.subset_right)) :
    ∃ m : Holonomy X G, (∀ p : Loop (s.subset_left hw), m.hol (p.mono s.left.subset) = a.hol p) ∧
      ∀ p : Loop (s.subset_right hw), m.hol (p.mono s.right.subset) = b.hol p := by
  obtain ⟨c, one, hc⟩ := (b.restrict s.subset_right).exists_gauge_of_loops
    (a.restrict s.subset_left) s.connected ⟨w, hw⟩ agree
  obtain ⟨m, hm⟩ := Holonomy.exists_glue s.isOpenIn_cond s.exists_mem_cond (fun | true => a | false => b.gauge c) (by
    rintro (_ | _) (_ | _) x y p mem
    · rfl
    · exact (hc _ _ (p.restrict fun t => (s.inter _).2 ⟨mem t, (p t).2⟩)).symm
    · exact hc _ _ (p.restrict fun t => (s.inter _).2 ⟨(p t).2, mem t⟩)
    · rfl)
  exact ⟨m, fun p => congrArg (·.hol p) (hm true),
    fun p => (congrArg (·.hol p) (hm false)).trans (show (b.gauge c).hol p = _ by simp [one])⟩

/-- The loops in the two sets determine a holonomy on all loops. -/
theorem hol_eq (hA : IsPathConnected A) (hB : IsPathConnected B) (hw : w ∈ W) {m k : Holonomy X G}
    (left : ∀ p : Loop (s.subset_left hw), k.hol (p.mono s.left.subset) = m.hol (p.mono s.left.subset))
    (right : ∀ p : Loop (s.subset_right hw), k.hol (p.mono s.right.subset) = m.hol (p.mono s.right.subset))
    (p : Loop (s.left.subset (s.subset_left hw))) : k.hol p = m.hol p := by
  classical
  obtain ⟨a, a₁, ha⟩ := (m.restrict s.left.subset).exists_gauge_of_loops (k.restrict s.left.subset) hA _ left
  obtain ⟨b, b₁, hb⟩ := (m.restrict s.right.subset).exists_gauge_of_loops (k.restrict s.right.subset) hB _ right
  let c (x : E) : G := if x ∈ A then a x else b x
  have onA {x} (hx : x ∈ A) : c x = a x := ite_eq_left hx
  have onB {x} (hx : x ∈ B) : c x = b x := ite_eq_right_iff.2 fun hx' => by
    let q := s.connected.path ⟨w, hw⟩ ⟨x, (s.inter x).2 ⟨hx', hx⟩⟩
    have eq : (a w)⁻¹ * _ * a x = (b w)⁻¹ * _ * b x :=
      (ha _ _ (q.mono s.subset_left)).symm.trans (hb _ _ (q.mono s.subset_right))
    rw [a₁, b₁] at eq
    exact mul_left_cancel eq
  refine (ext_of_cover (m' := m.gauge c) s.isOpenIn_cond s.exists_mem_cond ?_ p).trans
    (by simp [onA (s.subset_left hw), a₁])
  rintro (_ | _) x y q mem
  · rw [gauge_hol, onB (q.source_mem mem), onB (q.target_mem mem)]
    exact hb _ _ (q.restrict mem)
  · rw [gauge_hol, onA (q.source_mem mem), onA (q.target_mem mem)]
    exact ha _ _ (q.restrict mem)

/-- **Van Kampen's theorem.** A group that is the pushout of the groups of `A` and `B` marks their union. -/
theorem vanKampen (hw : w ∈ W) {a : Holonomy A G₁} {b : Holonomy B G₂} (ha : a.IsMarking) (hb : b.IsMarking)
    (f₁ : G₁ →* G) (f₂ : G₂ →* G)
    (agree : ∀ p : Loop hw, f₁ (a.hol (p.mono s.subset_left)) = f₂ (b.hol (p.mono s.subset_right)))
    (generate : ∀ g, g ∈ f₁.range ⊔ f₂.range)
    (universal : ∀ (H : Type) [Group H] (g₁ : G₁ →* H) (g₂ : G₂ →* H),
      (∀ p : Loop hw, g₁ (a.hol (p.mono s.subset_left)) = g₂ (b.hol (p.mono s.subset_right))) →
      ∃ g : G →* H, (∀ x, g₁ x = g (f₁ x)) ∧ ∀ x, g₂ x = g (f₂ x)) :
    ∃ m : Holonomy X G, m.IsMarking ∧ (∀ p : Loop (s.subset_left hw), m.hol (p.mono s.left.subset) = f₁ (a.hol p)) ∧
      ∀ p : Loop (s.subset_right hw), m.hol (p.mono s.right.subset) = f₂ (b.hol p) := by
  obtain ⟨m, left, right⟩ := s.exists_glue hw (a.map f₁) (b.map f₂) agree
  have hX := s.isPathConnected ha.isPathConnected hb.isPathConnected
  have mem := s.left.subset (s.subset_left hw)
  refine ⟨m, .of_loops hX ⟨w, mem⟩ (fun p one => ?_) fun g => ?_, left, right⟩
  · obtain ⟨H, _, u, hu⟩ := hX.exists_isMarking
    obtain ⟨g₁, h₁⟩ := ha.exists_hom (u.restrict s.left.subset) ⟨w, s.subset_left hw⟩
    obtain ⟨g₂, h₂⟩ := hb.exists_hom (u.restrict s.right.subset) ⟨w, s.subset_right hw⟩
    obtain ⟨g, e₁, e₂⟩ := universal H g₁ g₂ fun p => (h₁ _).symm.trans (h₂ (p.mono s.subset_right))
    have eq : u.hol p = (m.map g).hol p := s.hol_eq (m := m.map g) ha.isPathConnected hb.isPathConnected hw
      (fun p => ((h₁ p).trans (e₁ _)).trans (congrArg g (left p).symm))
      (fun p => ((h₂ p).trans (e₂ _)).trans (congrArg g (right p).symm)) p
    exact hu.injective (by simp [eq, one])
  · suffices le : f₁.range ⊔ f₂.range ≤ (m.toHom ⟨w, mem⟩).range by
      obtain ⟨⟨p⟩, hp⟩ := le (generate g⁻¹)
      exact ⟨p, inv_injective hp⟩
    have loop (p : Loop mem) : m.hol p ∈ (m.toHom ⟨w, mem⟩).range := inv_mem_iff.1 ⟨.fromPath (.mk p), rfl⟩
    refine sup_le ?_ ?_ <;> rintro _ ⟨g, rfl⟩
    · obtain ⟨p, rfl⟩ := ha.surjective ⟨w, s.subset_left hw⟩ ⟨w, s.subset_left hw⟩ g
      simpa only [left, map_hol] using loop (p.mono s.left.subset)
    · obtain ⟨p, rfl⟩ := hb.surjective ⟨w, s.subset_right hw⟩ ⟨w, s.subset_right hw⟩ g
      simpa only [right, map_hol] using loop (p.mono s.right.subset)

/-- If the overlap is simply connected, the group of the union is the free product. -/
theorem exists_coprod (hW : IsSimplyConnected W) (hw : w ∈ W) {a : Holonomy A G₁} {b : Holonomy B G₂} (ha : a.IsMarking)
    (hb : b.IsMarking) :
    ∃ m : Holonomy X (G₁ ∗ G₂), m.IsMarking ∧ (∀ p : Loop (s.subset_left hw), m.hol (p.mono s.left.subset) = inl (a.hol p)) ∧
      ∀ p : Loop (s.subset_right hw), m.hol (p.mono s.right.subset) = inr (b.hol p) :=
  s.vanKampen hw ha hb inl inr
    (fun p => (hW.hol_eq_one ((a.map (inl : G₁ →* G₁ ∗ G₂)).restrict s.subset_left) p).trans
      (hW.hol_eq_one ((b.map (inr : G₂ →* G₁ ∗ G₂)).restrict s.subset_right) p).symm)
    (by simp) fun _ _ g₁ g₂ _ => ⟨Coprod.lift g₁ g₂, by simp, by simp⟩

/-- If the overlap has the same group as `B`, then `A` has the same group as the union. -/
theorem isPiOneIso (h : IsPiOneIso id W B) (connected : IsPathConnected A ∨ IsPathConnected X) : IsPiOneIso id A X := by
  obtain ⟨w, hw⟩ := s.connected.nonempty
  obtain ⟨G, _, a, ha⟩ := (connected.elim id s.isPathConnected_left).exists_isMarking
  obtain ⟨H, _, b, hb, hb'⟩ := h.exists_marking
  obtain ⟨f, hf⟩ := hb'.exists_hom (a.restrict s.subset_left) ⟨w, hw⟩
  obtain ⟨m, hm, left, -⟩ := s.vanKampen hw ha hb (.id G) f hf (fun g => Subgroup.mem_sup_left ⟨g, rfl⟩)
    fun _ _ g₁ g₂ agree => ⟨g₁, fun _ => rfl, fun g => by
      obtain ⟨p, rfl⟩ := hb'.surjective ⟨w, hw⟩ ⟨w, hw⟩ g
      exact (agree p).symm.trans (congrArg g₁ (hf p))⟩
  exact .of_induces (f := .id G) (.of_loops ha.isPathConnected ⟨w, s.subset_left hw⟩ (.inclusion s.left.subset) left) ha hm
    bijective_id

/-- The union of two simply connected open sets with a connected overlap is simply connected. -/
theorem isSimplyConnected (hA : IsSimplyConnected A) (hB : IsSimplyConnected B) : IsSimplyConnected X := by
  obtain ⟨w, hw⟩ := s.connected.nonempty
  have hX := s.isPathConnected hA.isPathConnected hB.isPathConnected
  refine hX.isSimplyConnected fun G _ m => ?_
  obtain ⟨a, -, ha⟩ := (m.map 1).exists_gauge_of_loops m hX _ (s.hol_eq hA.isPathConnected hB.isPathConnected hw
    (hA.hol_eq_one (m.restrict s.left.subset)) (hB.hol_eq_one (m.restrict s.right.subset)))
  exact ⟨a, by simpa using ha⟩

end IsSplitting

end FourSphere
