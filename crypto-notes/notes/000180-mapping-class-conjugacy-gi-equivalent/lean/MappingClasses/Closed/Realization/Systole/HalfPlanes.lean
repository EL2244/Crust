import MappingClasses.Closed.Pushing.Curves
import MappingClasses.Closed.Realization.Systole.Tracks

/-!
# Every simple closed geodesic is covered by walls

Suppose that a closed geodesic does not cross itself, and yet the ends of its lifts are not points of `T.Circle`. Then
the lifts, which we call *lines*, cut that circle into nested *half planes* without endpoints. We show that such half
planes must be trivial.

Once the puncture is filled in, a cusp is a point of the plane. We represent it by an ideal triangle, and say that it
lies in a half plane if at least two corners do. In this way a half plane colours the cusps, and a track between the
colours is a curve (`Tracks`). A power of that curve preserves the colouring. But its high powers take all cusps close
to one point of the circle, so there is only one colour.
-/

noncomputable section

namespace MappingClasses

open Equiv Filter

namespace Systole

open Triangulation

variable {T : Triangulation} [T.IsClosed] {𝒰 : Set (Set T.Circle)} {S V : Set T.Circle} {γ : Perm Cusp} {p q r : Cusp}
  {x y y' z z' : T.Circle}

/-- What we know about the half planes that are bounded by the lifts of the geodesic. -/
structure AreHalfPlanes (𝒰 : Set (Set T.Circle)) : Prop where
  compl : ∀ V ∈ 𝒰, Vᶜ ∈ 𝒰
  preimage : ∀ g ∈ T.pi, ∀ V ∈ 𝒰, ⇑g ⁻¹' V ∈ 𝒰
  nested : ∀ V ∈ 𝒰, ∀ W ∈ 𝒰, AreNested V W
  /-- No point `y` of the circle is an endpoint: an orbit that converges to it ends up on its side. -/
  attracts : ∀ V ∈ 𝒰, ∀ y z : T.Circle, z ≠ y.rev → ∀ᶠ n : ℕ in atTop, (y.push ^ n) z ∈ V ↔ y ∈ V
  /-- The geodesic crosses each curve finitely often. -/
  few : ∀ y : T.Circle, ∃ F : Set (Set T.Circle), F.Finite ∧
    ∀ V ∈ 𝒰, y ∈ V → y.rev ∉ V → ∃ W ∈ F, ∃ k : ℤ, ⇑(y.push ^ k) ⁻¹' W = V

/-- `V` contains at least two corners of the ideal triangle between the wall `y` and the point `z`. -/
def Most (y z : T.Circle) (V : Set T.Circle) : Prop := y ∈ V ∧ y.rev ∈ V ∨ z ∈ V ∧ (y ∈ V ∨ y.rev ∈ V)

omit [T.IsClosed] in
theorem most_compl : Most y z Vᶜ ↔ ¬ Most y z V := by simp only [Most, Set.mem_compl_iff]; tauto

omit [T.IsClosed] in
private theorem Most.nontrivial (h : Most y z V) (side : Ccw y z y.rev) (mem : y ∈ S ∧ y.rev ∈ S ∧ z ∈ S) :
    (S ∩ V).Nontrivial := by
  obtain ⟨h, h'⟩ | ⟨h, h' | h'⟩ := h
  exacts [⟨_, ⟨mem.1, h⟩, _, ⟨mem.2.1, h'⟩, side.ne₁₃⟩, ⟨_, ⟨mem.1, h'⟩, _, ⟨mem.2.2, h⟩, side.ne₁₂⟩,
    ⟨_, ⟨mem.2.2, h⟩, _, ⟨mem.2.1, h'⟩, side.ne₂₃⟩]

namespace AreHalfPlanes

variable (h : AreHalfPlanes 𝒰)
include h

/-! ## Finitely many lines pass between two points -/

/-- Finitely many lines cross a bounded part of a wall. -/
theorem finite_window (ne : z ≠ y) (ne' : z' ≠ y.rev) : {V ∈ 𝒰 | y ∈ V ∧ y.rev ∉ V ∧ z ∈ V ∧ z' ∉ V}.Finite := by
  obtain ⟨F, finite, few⟩ := h.few y
  have bounded (W) (hW : W ∈ F ∩ {W ∈ 𝒰 | y ∈ W ∧ y.rev ∉ W}) :
      {k : ℤ | (y.push ^ k) z ∈ W ∧ (y.push ^ k) z' ∉ W}.Finite := by
    obtain ⟨M, early⟩ := eventually_atTop.1 (h.attracts W hW.2.1 y.rev z (by rwa [y.rev_rev]))
    obtain ⟨N, late⟩ := eventually_atTop.1 (h.attracts W hW.2.1 y z' ne')
    refine (Finset.Icc (-M : ℤ) N).finite_toSet.subset fun k hk => Finset.mem_Icc.2 ?_
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · have := mt (late n) fun iff => hk.2 (iff.2 hW.2.2.1)
      omega
    · have := mt (early n) fun iff => hW.2.2.2 (iff.1 (by simpa [y.push_rev] using hk.1))
      omega
  refine ((finite.subset Set.inter_subset_left).biUnion fun W hW =>
    (bounded W hW).image fun k => ⇑(y.push ^ k) ⁻¹' W).subset fun V ⟨hV, mem, notMem, window⟩ => ?_
  obtain ⟨W, hW, k, rfl⟩ := few V hV mem notMem
  have := h.preimage _ (inv_mem (zpow_mem y.push_mem_pi k)) _ hV
  rw [← Set.preimage_comp, ← Perm.coe_mul, mul_inv_cancel] at this
  rw [Set.mem_preimage, y.zpow_push_apply_self] at mem
  rw [Set.mem_preimage, y.zpow_push_apply_rev] at notMem
  exact Set.mem_biUnion (x := W) ⟨hW, this, mem, notMem⟩ ⟨k, window, rfl⟩

private theorem finite_across (y : T.Circle) (finite : S.Finite) :
    {V ∈ 𝒰 | ¬ (y ∈ V ↔ y.rev ∈ V) ∧ (S ∩ V).Nontrivial ∧ (S ∩ Vᶜ).Nontrivial}.Finite := by
  have half (y : T.Circle) : {V ∈ 𝒰 | y ∈ V ∧ y.rev ∉ V ∧ (S ∩ V).Nontrivial ∧ (S ∩ Vᶜ).Nontrivial}.Finite := by
    refine ((finite.subset (Set.sep_subset S (· ≠ y))).biUnion fun z hz =>
      (finite.subset (Set.sep_subset S (· ≠ y.rev))).biUnion fun z' hz' => h.finite_window hz.2 hz'.2).subset ?_
    rintro V ⟨hV, mem, notMem, inside, outside⟩
    obtain ⟨z, ⟨hz, inside⟩, ne⟩ := inside.exists_ne y
    obtain ⟨z', ⟨hz', outside⟩, ne'⟩ := outside.exists_ne y.rev
    exact Set.mem_biUnion (x := z) ⟨hz, ne⟩ (Set.mem_biUnion (x := z') ⟨hz', ne'⟩ ⟨hV, mem, notMem, inside, outside⟩)
  refine ((half y).union (half y.rev)).subset fun V ⟨hV, across, two⟩ => ?_
  by_cases mem : y ∈ V
  exacts [.inl ⟨hV, mem, by tauto, two⟩, .inr ⟨hV, by tauto, by rwa [y.rev_rev], two⟩]

/-- A half plane that lies beside a wall is disjoint from its translate along the wall. -/
theorem push_notMem (hV : V ∈ 𝒰) (hy : y ∉ V) (hy' : y.rev ∉ V) (hz : z ∈ V) : y.push z ∉ V := fun hz' => by
  have leaves {y : T.Circle} (hy : y ∉ V) (hy' : y.rev ∉ V) : ∃ w ∈ V, y.push w ∉ V := by
    by_contra stays
    obtain ⟨N, late⟩ := (h.attracts V hV y z (ne_of_mem_of_not_mem hz hy')).exists
    refine hy (late.1 (Nat.rec hz (fun n ih => ?_) N))
    rw [pow_succ']
    exact not_not.1 fun out => stays ⟨_, ih, out⟩
  obtain ⟨w, hw, out⟩ := leaves hy' (by rwa [y.rev_rev])
  exact h.nested V hV _ (h.preimage _ y.push_mem_pi V hV) ⟨z, hz, hz'⟩ (leaves hy hy')
    ⟨_, out, by simpa [y.push_rev] using hw⟩ ⟨y, hy, by simpa [y.push_apply_self] using hy⟩

/-- A line that passes between the walls on two sides of a triangle crosses the wall on the third side. For the three
pushes have product `1`, so they cannot play ping-pong. -/
theorem across_third (t : FareyTriangle p q r) (hV : V ∈ 𝒰) (inside : T.wall (p, q) ∈ V ∧ (T.wall (p, q)).rev ∈ V)
    (outside : T.wall (q, r) ∉ V ∧ (T.wall (q, r)).rev ∉ V) : ¬ (T.wall (r, p) ∈ V ↔ (T.wall (r, p)).rev ∈ V) := by
  have push {p q : Cusp} (edge : Farey p q) (z : T.Circle) :
      (T.wall (p, q)).push (T.push (T.position p) z) = T.push (T.position q) z := by
    have mem := mul_mem (T.position_mem q) (inv_mem (T.position_mem p))
    rw [(T.isArc_of_farey (a := (p, q)) edge).push_wall mem (by
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 (T.position_apply_top p).symm, position_apply_top]),
      ← Perm.mul_apply, ← push_mul mem (T.position_mem p), inv_mul_cancel_right]
  have out {p q : Cusp} (edge : Farey p q) {V} (hV : V ∈ 𝒰) (hy hy') (z : T.Circle) :=
    push edge z ▸ h.push_notMem (y := T.wall (p, q)) (z := T.push (T.position p) z) hV hy hy'
  have first := out t.1 (h.compl V hV) (not_not.2 inside.1) (not_not.2 inside.2)
  have second := out t.2.1 hV outside.1 outside.2
  intro same
  by_cases third : T.wall (r, p) ∈ V
  · obtain ⟨z, eq⟩ := (T.push (T.position p)).surjective (T.wall (q, r))
    have hz := eq ▸ outside.1
    exact out t.2.2.1 (h.compl V hV) (not_not.2 third) (not_not.2 (same.1 third)) z
      (second z (not_not.1 (first z hz))) hz
  · obtain ⟨z, eq⟩ := (T.push (T.position r)).surjective (T.wall (p, q))
    have hz := eq ▸ inside.1
    exact second z (not_not.1 (first z (out t.2.2.1 hV third (mt same.2 third) z hz))) hz

/-- It is enough to count the lines that pass between two walls and cross neither. -/
theorem finite_most (side : z ∈ y.side) (side' : z' ∈ y'.side)
    (between : {V ∈ 𝒰 | (y ∈ V ∧ y.rev ∈ V) ∧ y' ∉ V ∧ y'.rev ∉ V}.Finite) :
    {V ∈ 𝒰 | Most y z V ∧ ¬ Most y' z' V}.Finite := by
  obtain ⟨S, finite, mem, mem'⟩ : ∃ S : Set T.Circle, S.Finite ∧ (y ∈ S ∧ y.rev ∈ S ∧ z ∈ S) ∧
    y' ∈ S ∧ y'.rev ∈ S ∧ z' ∈ S := ⟨{y, y.rev, z, y', y'.rev, z'}, Set.toFinite _, by simp⟩
  refine (((h.finite_across y finite).union (h.finite_across y' finite)).union between).subset ?_
  rintro V ⟨hV, most, few⟩
  have two := And.intro (most.nontrivial side mem) ((most_compl.2 few).nontrivial side' mem')
  refine or_iff_not_imp_left.2 fun beside => ⟨hV, ?_⟩
  have same := not_not.1 fun across => beside (.inl ⟨hV, across, two⟩)
  have same' := not_not.1 fun across => beside (.inr ⟨hV, across, two⟩)
  simp only [Most, ← same, ← same', and_self, or_self] at most few ⊢
  exact ⟨most.elim id (·.2), mt .inl few⟩

/-- Finitely many lines separate two ideal triangles on the walls of two edges, by induction along a path from one edge
to the other. -/
theorem finite_most_of_farey {p' q' : Cusp} (edge : Farey p q) (edge' : Farey p' q') (side : z ∈ (T.wall (p, q)).side) :
    ∀ z' ∈ (T.wall (p', q')).side, {V ∈ 𝒰 | Most (T.wall (p, q)) z V ∧ ¬ Most (T.wall (p', q')) z' V}.Finite := by
  let Near (y : T.Circle) := ∀ z' ∈ y.side, {V ∈ 𝒰 | Most (T.wall (p, q)) z V ∧ ¬ Most y z' V}.Finite
  have step {y y' : T.Circle} (near : Near y) (between : {V ∈ 𝒰 | (y ∈ V ∧ y.rev ∈ V) ∧ y' ∉ V ∧ y'.rev ∉ V}.Finite) :
      Near y' := fun z' side' => by
    obtain ⟨w, hw⟩ := y.side_nonempty
    exact ((near w hw).union (h.finite_most hw side' between)).subset fun V ⟨hV, most, few⟩ =>
      (em (Most y w V)).symm.imp (⟨hV, most, ·⟩) (⟨hV, ·, few⟩)
  refine edge.induction (P := fun a b => Near (T.wall (a, b)))
    (fun z' side' => h.finite_most side side' (Set.finite_empty.subset fun V hV => hV.2.2.1 hV.2.1.1))
    (fun a b edge near => step near (Set.finite_empty.subset fun V hV => hV.2.2.1 ?_))
    (fun a b c t near => step near ?_) edge'
  · exact (T.isArc_of_farey (a := (a, b)) edge).wall_swap ▸ hV.2.1.2
  refine (h.finite_across (T.wall (c, a))
    (Set.toFinite {T.wall (a, b), (T.wall (a, b)).rev, T.wall (b, c), (T.wall (b, c)).rev})).subset ?_
  exact fun V ⟨hV, inside, outside⟩ => ⟨hV, h.across_third t hV inside outside,
    ⟨_, ⟨by simp, inside.2⟩, _, ⟨by simp, inside.1⟩, Circle.rev_ne _⟩,
    ⟨_, ⟨by simp, outside.2⟩, _, ⟨by simp, outside.1⟩, Circle.rev_ne _⟩⟩

end AreHalfPlanes

/-! ## The colouring -/

/-- The cusps that lie in the half plane `V`. The point `z` completes the base edge to an ideal triangle. -/
def cuspsIn (z : T.Circle) (V : Set T.Circle) : Set Cusp :=
  {p | Most (T.wall (⊤, 0)) z (⇑(T.push (T.position p)) ⁻¹' V)}

theorem preimage_cuspsIn (hγ : γ ∈ T.deck) : ⇑γ ⁻¹' cuspsIn z V = cuspsIn z (⇑(T.push γ) ⁻¹' V) := Set.ext fun p => by
  rw [Set.mem_preimage, cuspsIn, Set.mem_ofPred_eq, push_eq_of_apply_eq (p := ⊤) (T.position_mem _)
    (mul_mem hγ (T.position_mem p)) (by simp [position_apply_top]), push_mul hγ (T.position_mem p)]
  rfl

namespace AreHalfPlanes

variable (h : AreHalfPlanes 𝒰) (side : z ∈ (T.wall (⊤, 0)).side)
include h

include side in
/-- Finitely many lines separate two cusps. -/
theorem finite_cuspsIn (p q : Cusp) : {V ∈ 𝒰 | p ∈ cuspsIn z V ∧ q ∉ cuspsIn z V}.Finite := by
  have mod (p : Cusp) := push_mem_mod (T.position_mem p)
  have wall (p : Cusp) : T.wall (T.position p ⊤, T.position p 0) = _ := wall_deck_smul (T.position_mem p) (⊤, 0)
  have edge (p : Cusp) := farey_base.map (deck_le_modular (T.position_mem p))
  have moved (p : Cusp) := wall p ▸ (Circle.apply_mem_side (mod p)).2 side
  have := h.finite_most_of_farey (edge p) (edge q) (moved p) _ (moved q)
  simp only [wall, Most, Circle.rev_apply (mod _)] at this
  exact this

include side in
/-- Far along a wall, a cusp has the colour of the end of the wall. -/
theorem eventually_mem_cuspsIn (hV : V ∈ 𝒰) (hγ : γ ∈ T.deck) (eq : T.push γ = y.push) (p : Cusp) :
    ∀ᶠ n : ℕ in atTop, (γ ^ n) p ∈ cuspsIn z V ↔ y ∈ V := by
  have late (w : T.Circle) := eventually_imp_distrib_left.2 (h.attracts V hV y (T.push (T.position p) w))
  filter_upwards [late (T.wall (⊤, 0)), late (T.wall (⊤, 0)).rev, late z] with n h₁ h₂ h₃
  rw [← Set.mem_preimage, preimage_cuspsIn (pow_mem hγ n), push_pow hγ, eq]
  have order := preservesOrder_of_mem_mod (push_mem_mod (T.position_mem p)) side
  have ne := And.intro order.ne₁₂ (And.intro order.ne₁₃ order.ne₂₃)
  simp only [cuspsIn, Most, Set.mem_ofPred_eq, Set.mem_preimage]
  clear late order eq hγ hV side h
  grind

/-- Every half plane is empty or the whole circle. -/
theorem mem_of_mem (hV : V ∈ 𝒰) (hx : x ∈ V) (y : T.Circle) : y ∈ V := by
  by_contra hy
  obtain ⟨z, side⟩ := (T.wall (⊤, 0)).side_nonempty
  have edge (y : T.Circle) : ∃ a b, Farey a b ∧ (a ∈ cuspsIn z V ↔ y ∈ V) ∧ (b ∈ cuspsIn z V ↔ y ∈ V) := by
    obtain ⟨γ, hγ, eq⟩ := mem_pi_iff.1 y.push_mem_pi
    have late := h.eventually_mem_cuspsIn side hV hγ eq
    obtain ⟨n, both⟩ := ((late ⊤).and (late 0)).exists
    exact ⟨_, _, farey_base.map (deck_le_modular (pow_mem hγ n)), both⟩
  -- Both colours occur, far out towards `x` and `y`. So there is a track, and it closes up to a curve `τ`.
  obtain ⟨a, b, inside, ha, hb⟩ := edge x
  obtain ⟨c, d, outside, hc, hd⟩ := edge y
  obtain ⟨E, rung⟩ := exists_isRung inside (ha.2 hx) (hb.2 hx) outside (mt hc.1 hy) (mt hd.1 hy)
  have meet {V W : Set T.Circle} : (cuspsIn z V ∩ cuspsIn z W).Nonempty → (V ∩ W).Nonempty := by
    rintro ⟨p, ⟨a, b⟩ | ⟨a, b | b⟩, ⟨c, d⟩ | ⟨c, d | d⟩⟩ <;>
      first | exact ⟨_, a, c⟩ | exact ⟨_, a, d⟩ | exact ⟨_, b, c⟩ | exact ⟨_, b, d⟩
  have compl (V : Set T.Circle) : (cuspsIn z V)ᶜ = cuspsIn z Vᶜ := Set.ext fun _ => most_compl.symm
  obtain ⟨τ, curve, n, pos, invariant⟩ := rung.exists_isCurve (T := T)
    (fun p x => by rw [← Set.mem_preimage, preimage_cuspsIn (T.loop_mem p), push_loop]; rfl)
    (fun γ hγ => by
      simp only [AreNested, preimage_cuspsIn hγ, compl]
      exact fun a b c d => h.nested V hV _ (h.preimage _ (push_mem_pi hγ) V hV) (meet a) (meet b) (meet c) (meet d))
    fun p q => ((h.finite_cuspsIn side p q).image (cuspsIn z)).subset <| by
      rintro _ ⟨⟨γ, hγ, rfl⟩, separates⟩
      rw [preimage_cuspsIn hγ] at separates ⊢
      exact ⟨_, ⟨h.preimage _ (push_mem_pi hγ) V hV, separates⟩, rfl⟩
  -- Then every cusp has the colour of the attracting end of `τ`.
  have constant (p : Cusp) : p ∈ cuspsIn z V ↔ T.axis τ ∈ V := by
    obtain ⟨N, late⟩ := eventually_atTop.1 (h.eventually_mem_cuspsIn side hV curve.mem curve.push_axis.symm p)
    rw [← late (n * N) (Nat.le_mul_of_pos_left N pos), pow_mul, ← zpow_natCast _ N, zpow_apply_mem invariant]
  exact hy (hc.1 ((constant c).2 ((constant a).1 (ha.2 hx))))

end AreHalfPlanes

end Systole

end MappingClasses
