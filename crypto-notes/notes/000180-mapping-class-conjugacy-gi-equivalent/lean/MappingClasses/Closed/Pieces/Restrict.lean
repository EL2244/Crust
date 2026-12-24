import MappingClasses.Closed.Pieces.Cut
import MappingClasses.Closed.Pieces.Action

/-!
# Restricting a closed class to the pieces

A class that preserves a curve system usually moves the curve on which we have put the puncture. The proof of Lemma
8.5(d) therefore cuts the surface once for each position of the puncture. We see instead that the pieces do not depend
on it. The walls of a piece face each other, and every other wall of the system lies behind one of them. So they are
determined by the cyclic order and by any one of them. Hence the class maps the walls of a piece onto those of another,
and since these walls are the cusps of the pieces, this map is the restriction.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T T' : Triangulation} {W : Set T.Circle} {W' : Set T'.Circle} {I I' E E' : Type}
  {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'}

namespace Triangulation

/-- Each end of the wall `w` is an end of the wall `v`, or lies on its left. -/
def Circle.Hides (v w : T.Circle) : Prop := ¬ Ccw v.rev w v ∧ ¬ Ccw v.rev w.rev v

/-- The walls in `B` bound a region between the walls in `W`, and have it on their right. -/
structure BoundsRegion (W B : Set T.Circle) : Prop where
  subset : B ⊆ W
  facing : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → Ccw v.rev w w.rev ∧ Ccw v.rev w.rev v
  hides : ∀ w ∈ W, ∃ v ∈ B, v.Hides w

/-- Each wall has only one region on its right. -/
theorem BoundsRegion.subset_of_mem {B B' : Set T.Circle} {u : T.Circle} (h : BoundsRegion W B) (h' : BoundsRegion W B')
    (hu : u ∈ B) (hu' : u ∈ B') : B ⊆ B' := fun x hx => by
  by_cases xu : u = x
  · exact xu ▸ hu'
  have fx := h.facing u hu x hx xu
  obtain ⟨y, hy, yx⟩ := h'.hides x (h.subset hx)
  have fy := h'.facing u hu' y hy (by rintro rfl; by_picture [fx, yx])
  obtain ⟨z, hz, zy⟩ := h.hides y (h'.subset hy)
  have fz := h.facing u hu z hz (by rintro rfl; by_picture [fy, zy])
  have first : ¬ Ccw u x y ∧ Ccw u x y.rev := by by_picture [fx, fy, yx]
  have second : ¬ Ccw u y z ∧ ¬ Ccw u z.rev y.rev := by by_picture [fy, fz, zy]
  obtain rfl : z = x := by
    by_contra ne
    by_picture [fz, h.facing z hz x hx ne, fx, fy, first, second]
  rwa [show z = y by by_picture [fx, fy, first, second]]

theorem BoundsRegion.image {B : Set T.Circle} (h : BoundsRegion W B) {m : T.Circle ≃ T'.Circle}
    (order : PreservesOrder m) (rev : ∀ x, (m x).rev = m x.rev) (image : ∀ x, m x ∈ W' ↔ x ∈ W) :
    BoundsRegion W' (m '' B) where
  subset := by
    rintro _ ⟨x, hx, rfl⟩
    exact (image x).2 (h.subset hx)
  facing := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ne
    simpa only [rev, order.ccw_iff] using h.facing x hx y hy (mt (congrArg m) ne)
  hides w hw := by
    obtain ⟨w, rfl⟩ := m.surjective w
    obtain ⟨v, hv, hides⟩ := h.hides w ((image w).1 hw)
    exact ⟨_, ⟨v, hv, rfl⟩, by simpa only [Circle.Hides, rev, order.ccw_iff] using hides⟩

theorem IsWallSystem.apply_mem_iff (hW : T.IsWallSystem W) (b : T.pi) (x : T.Circle) : b.1 x ∈ W ↔ x ∈ W :=
  ⟨fun h => hW.mem_of_sameCurve h (.symm ⟨b, b.2, rfl⟩), fun h => hW.apply_mem x h b b.2⟩

end Triangulation

namespace ClosedCut

variable [T.IsClosed] (C : ClosedCut T W piece pieceOf cusp opp) (C' : ClosedCut T' W' piece' pieceOf' cusp' opp')
  {i : I} {j : I'} {p q : Cusp} {φ u g : Perm Cusp}

/-- The wall of `q` lies on the right of the wall of `p`. For the push along the former takes the latter to a wall of
the same curve, and these two face each other. -/
private theorem ccw_wall (ne : p ≠ q) : Ccw (C.wall i p).rev (C.wall i q) (C.wall i p) ∧
    Ccw (C.wall i p).rev (C.wall i q).rev (C.wall i p) := by
  have h := C.isPiece i
  have hγ := C.isCurve i p
  have sub := h.system.saturate_subset (Set.singleton_subset_iff.2 (C.rim_mem i p))
  have region (r) : regionRight (T.saturate {C.rim i p}) (C.rim i r) =
      regionOf (T.curvesOver W C.arc) (C.collapse i) ∩ T.saturate {C.rim i p} := by
    rw [(h.regionOf_eq_regionRight_iff (C.rim_mem i r)).2 ⟨r, Set.ext fun _ => C.collapse_eq_iff⟩]
    exact Set.ext fun β => ⟨fun k => ⟨⟨sub k.1, k.2⟩, k.1⟩, fun k => ⟨k.2, k.1.2⟩⟩
  have wall := (hγ.isCurveSystem.mem_walls_iff (γ := C.rim i ((piece i).loop q p))
    (hγ.isCurveSystem.isRegion_regionRight (subset_saturate rfl))).2
    ⟨⟨_, rfl, .inl (h.sameCurve_rim (loop_mem ..) p)⟩, by rw [region, region]⟩
  obtain ⟨-, facing, -⟩ := (hγ.axis_eq_or_adjacent wall).resolve_left
    fun eq => ((piece i).ccw_loop ne).ne₂₃ (C.wall_injective i eq).symm
  rw [← ClosedCut.wall, ← ClosedCut.wall, ← C.chart_wall (loop_mem ..), C.chart_loop] at facing
  have mem := pi_le_mod (C.wall i q).push_mem_pi
  simp only [Circle.Facing, Circle.rev_rev] at facing
  rw [Circle.rev_apply mem] at facing
  have key {z} (fixed : (C.wall i q).push z = z) : Ccw (C.wall i p).rev z (C.wall i p) := by
    have same := (preservesOrder_of_mem_mod mem).ccw_iff (x := (C.wall i p).rev) (y := z) (z := C.wall i p)
    rw [fixed] at same
    by_picture [facing, same]
  exact ⟨key (Circle.push_apply_self _), key (Circle.push_apply_rev _)⟩

/-- Two walls of a piece face each other: each lies on the right of the other. -/
theorem facing (ne : p ≠ q) :
    Ccw (C.wall i p).rev (C.wall i q) (C.wall i q).rev ∧ Ccw (C.wall i p).rev (C.wall i q).rev (C.wall i p) := by
  by_picture [C.ccw_wall (i := i) ne, C.ccw_wall (i := i) ne.symm]

/-- `C.Leads w v` says that a path through the regions, which first crosses `v` from right to left and never turns back,
reaches the wall `w`. -/
private inductive Leads (w : T.Circle) : T.Circle → Prop
  | self {v} : v = w ∨ v = w.rev → Leads w v
  | step {v i p q} (b : T.pi) : v.rev = b.1 (C.wall i p) → p ≠ q → Leads w (b.1 (C.wall i q)) → Leads w v

private theorem exists_leads {w : T.Circle} (b : T.pi)
    (h : C.Leads w (b.1 (C.wall i p)) ∨ C.Leads w (b.1 (C.wall i p)).rev) : ∃ q, C.Leads w (b.1 (C.wall i q)) := by
  obtain h | h := h
  · exact ⟨p, h⟩
  obtain eq | @⟨_, j, p', q', b', eq, -, h⟩ := h
  · exact ⟨p, .self (eq.symm.imp (by simpa using congrArg Circle.rev ·) (by simpa using congrArg Circle.rev ·))⟩
  rw [Circle.rev_rev] at eq
  obtain ⟨rfl, g, hg, e, -⟩ := C.exists_chart_eq (i := j) (j := i) (p := p') (q := p) (b⁻¹ * b').2 (by simp [← eq])
  exact ⟨g q', by simpa [← C.chart_wall hg, e] using h⟩

/-- The walls of a piece bound a region of the closed surface. -/
theorem boundsRegion (i : I) : BoundsRegion W (Set.range (C.wall i)) where
  subset := by
    rintro _ ⟨p, rfl⟩
    exact C.wall_mem i p
  facing := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ ne
    exact C.facing (mt (congrArg _) ne)
  hides w hw := by
    -- A path to `w` leaves the region through some wall, and each wall on this path hides the next.
    obtain ⟨q, leads⟩ := C.exists_leads (w := w) 1 <| C.wall_induction (P := fun v => C.Leads w v ∨ C.Leads w v.rev)
      (fun b hb i p q ih => by
        obtain ⟨r, leads⟩ := C.exists_leads ⟨b, hb⟩ ih
        exact (em (q = r)).imp (fun eq => by rwa [eq]) fun ne => .step ⟨b, hb⟩ (Circle.rev_rev _) ne leads)
      (fun v _ ih => by rwa [Circle.rev_rev, or_comm]) hw (C.wall_mem i ⊤) (.inl (.self (.inl rfl)))
    refine ⟨(1 : T.pi).1 (C.wall i q), ⟨q, rfl⟩, ?_⟩
    generalize (1 : T.pi).1 (C.wall i q) = v at leads
    induction leads with
    | self eq => obtain rfl | rfl := eq <;> simp only [Circle.Hides, Circle.rev_rev] <;> by_picture []
    | @step v i p q b eq ne _ ih =>
      have facing := C.facing (i := i) ne
      have order := preservesOrder_of_mem_mod (pi_le_mod b.2)
      replace facing := And.intro (order facing.1) (order facing.2)
      simp only [← Circle.rev_apply (pi_le_mod b.2), ← eq, Circle.rev_rev] at facing
      by_picture [facing, ih]

variable [T'.IsClosed]

private theorem chart_of_walls {m : T.Circle ≃ T'.Circle} {Φ : T.pi → T'.pi} (comm : ∀ b x, (Φ b).1 (m x) = m (b.1 x))
    (walls : ∀ p, m (C.wall i p) = C'.wall j (u p)) (hg : g ∈ (piece i).deck) :
    u * g * u⁻¹ ∈ (piece' j).deck ∧ Φ (C.chart i g) = C'.chart j (u * g * u⁻¹) := by
  have moves (p) : (Φ (C.chart i g)).1 (C'.wall j (u p)) = C'.wall j (u (g p)) := by
    rw [← walls, comm, C.chart_wall hg, walls]
  obtain ⟨-, g', hg', eq, -⟩ := C'.exists_chart_eq (Φ _).2 (moves ⊤)
  obtain rfl : g' = u * g * u⁻¹ := eq_mul_inv_of_mul_eq <| Equiv.ext fun p =>
    C'.wall_injective j ((C'.chart_wall hg' _).symm.trans (eq ▸ moves p))
  exact ⟨hg', Subtype.ext eq.symm⟩

/-- A restriction is given by what the class does to the walls of the piece. -/
theorem restricts_of_walls (hφ : IsLift T T' φ) {b : T'.pi}
    (walls : ∀ p, hφ.circle (C.wall i p) = b.1 (C'.wall j (u p))) :
    C.atlas.Restricts C'.atlas hφ.onPi i j u b := by
  let m := hφ.circle.trans b.1⁻¹
  let Φ (a : T.pi) := b⁻¹ * hφ.onPi a * b
  have comm (a x) : (Φ a).1 (m x) = m (a.1 x) := by simp [Φ, m]
  have walls (p) : m (C.wall i p) = C'.wall j (u p) := by simp [m, walls]
  have forth {g} (hg : g ∈ (piece i).deck) := C.chart_of_walls C' comm walls hg
  have back {g} (hg : g ∈ (piece' j).deck) := C'.chart_of_walls C (j := i) (u := u⁻¹) (m := m.symm)
    (Φ := fun a => hφ.onPi.symm (b * a * b⁻¹))
    (fun a x => m.injective (by rw [← comm]; simp only [Φ, MulEquiv.apply_symm_apply]; simp))
    (fun p => m.injective (by simp [walls])) hg
  refine ⟨.of_loop (fun g => ⟨fun hg => by simpa [mul_assoc] using (back hg).1, fun hg => (forth hg).1⟩) fun p => ?_,
    fun g hg => by simp [atlas, ← (forth hg).2, Φ, ← mul_assoc]⟩
  obtain ⟨mem, eq⟩ := forth ((piece i).loop_mem p)
  refine C'.chart_inj mem (loop_mem ..) (eq.symm.trans ?_)
  exact (Circle.conj_push_eq_iff (b := b⁻¹) (hφ.onPi_push_wall (C.chart_loop i p)) (C'.chart_loop ..)).2 (walls p)

/-- A class that takes one wall of a region to a wall of another takes the whole region there. -/
theorem exists_walls (hφ : IsLift T T' φ) (image : ∀ x, hφ.circle x ∈ W' ↔ x ∈ W) {b : T'.pi}
    (eq : hφ.circle (C.wall i p) = b.1 (C'.wall j q)) :
    ∃ u : Perm Cusp, ∀ p, hφ.circle (C.wall i p) = b.1 (C'.wall j (u p)) := by
  have h := (C.boundsRegion i).image hφ.preservesOrder_circle hφ.rev_circle image
  have h' := (C'.boundsRegion j).image (preservesOrder_of_mem_mod (pi_le_mod b.2)) (Circle.rev_apply (pi_le_mod b.2))
    (C'.system.apply_mem_iff b)
  have (r : Cusp) : ∃ s, hφ.circle (C.wall i r) = b.1 (C'.wall j s) := by
    obtain ⟨_, ⟨s, rfl⟩, e⟩ := h.subset_of_mem h' ⟨_, ⟨p, rfl⟩, eq⟩ ⟨_, ⟨q, rfl⟩, rfl⟩ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨s, e.symm⟩
  choose u walls using this
  refine ⟨.ofBijective u ⟨fun r s e => C.wall_injective i (hφ.circle.injective (by rw [walls, walls, e])),
    fun s => ?_⟩, walls⟩
  obtain ⟨_, ⟨r, rfl⟩, e⟩ := h'.subset_of_mem h ⟨_, ⟨q, rfl⟩, rfl⟩ ⟨_, ⟨p, rfl⟩, eq⟩ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact ⟨r, C'.wall_injective j (b.1.injective ((walls r).symm.trans e))⟩

/-- A class that respects the curve systems can be restricted to each piece. -/
theorem exists_restricts (hφ : IsLift T T' φ) (image : ∀ x, hφ.circle x ∈ W' ↔ x ∈ W) (i : I) :
    ∃ j u b, C.atlas.Restricts C'.atlas hφ.onPi i j u b := by
  obtain ⟨x, ⟨b, hb, eq⟩, -⟩ := C'.existsUnique _ ((image _).2 (C.wall_mem i ⊤))
  obtain ⟨u, walls⟩ := C.exists_walls C' hφ image (b := ⟨b, hb⟩) eq
  exact ⟨_, u, _, C.restricts_of_walls C' hφ walls⟩

theorem exists_restricts_symm (hφ : IsLift T T' φ) (image : ∀ x, hφ.circle x ∈ W' ↔ x ∈ W) (j : I') :
    ∃ i u b, C'.atlas.Restricts C.atlas hφ.onPi.symm j i u b :=
  C'.exists_restricts C hφ.inv (fun x => (image (hφ.circle.symm x)).symm.trans (by simp)) j

/-- A restriction on the punctured surface is also one on the closed surface. The map `k` says which translate of a
region of the closed surface comes from which translate on the punctured one. -/
theorem exists_restricts_of_induces (hφ : IsLift T T' φ) : ∃ k : T'.deck → T'.pi,
    (∀ (γ : T.deck) (δ ε : T'.deck), k (hφ.deckEquiv γ * δ * ε) = hφ.onPi (T.fill γ) * k δ * T'.fill ε) ∧
    ∀ i j u (δ : T'.deck), Induces (C.collapse i) (C'.collapse j) (δ.1⁻¹ * φ) u →
      C.atlas.Restricts C'.atlas hφ.onPi i j u (k δ) := by
  obtain ⟨z, hz⟩ := hφ.exists_onPi_push
  refine ⟨fun δ => z * T'.fill δ, fun γ δ ε => ?_, fun i j u δ induces => ?_⟩
  · rw [show hφ.onPi (T.fill γ) = z * T'.fill (hφ.deckEquiv γ) * z⁻¹ from Subtype.ext (hz γ γ.2 _ rfl)]
    simp [mul_assoc]
  have lift := hφ.deck_mul (inv_mem δ.2)
  have hu := (C.isPiece i).isLift (C'.isPiece j) lift induces
  refine ⟨hu, fun g hg => Subtype.ext ((hz _ ((C.isPiece i).embed_mem hg) _ (C.chart_val hg)).trans ?_)⟩
  have := push_deck_conj δ.2 ((C'.isPiece j).embed_mem (hu.conj_mem hg))
  rw [← C'.chart_val (hu.conj_mem hg), (C.isPiece i).embed_conj (C'.isPiece j) lift induces hg] at this
  simpa [mul_assoc, atlas, fill] using congrArg (· * z.1⁻¹) this

end ClosedCut

end MappingClasses
