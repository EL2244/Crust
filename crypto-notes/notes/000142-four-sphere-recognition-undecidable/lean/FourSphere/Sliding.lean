import FourSphere.Sliding.Pushing
import FourSphere.Sliding.Splicing
import FourSphere.Groups.Basic

/-!
# A detour that can be shrunk can be slid away

The paper uses that homotopic circles in a 4-manifold are ambient isotopic, and relies on the theorems of Gluck and
Gordon to ignore their framings. We keep track of the framings instead, and prove the isotopy for the circles that we
build.

To send a circle on a detour, we push one of its joints around the detour (`Pushing`) and let only the outward half
follow (`Splicing`). A nudge takes that half off the other (`GeneralPosition`). If the detour can be shrunk, then the
push is a slide that stays away from the joints (`Dragging`), and it can be made to avoid the other half (`Avoidance`).
-/
namespace FourSphere

open Set Equiv Complexity

namespace Sliding

variable {α ι G : Type} [Coded α] [Group G] {Ω C : Set (R 4)} {T : ι → R 2 × R 3 → R 4}

theorem circle_zero : circle 0 = fun _ => -1 := by ext i; fin_cases i <;> norm_num [circle, trapezoid]

theorem circle_half : circle (1 / 2) = fun _ => 1 := by ext i; fin_cases i <;> norm_num [circle, trapezoid]

theorem circle_outward {t : ℝ} (h : t ≤ 1 / 2) : circle t 1 ≤ circle t 0 :=
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left
    (abs_le.2 ⟨by linarith [neg_abs_le (8 * t - 5)], by linarith [neg_abs_le (8 * t - 5)]⟩) 2))

theorem circle_homeward {t : ℝ} (h : 1 / 2 ≤ t) : circle t 0 ≤ circle t 1 :=
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left
    (abs_le.2 ⟨by linarith [le_abs_self (8 * t - 3)], by linarith [le_abs_self (8 * t - 3)]⟩) 2))

/-- The joints are the points at which the circles start, and those which they pass halfway. -/
theorem joints_eq : joints T = range (fun i => T i (circle 0, 0)) ∪ range fun i => T i (circle (1 / 2), 0) := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨i, x, diagonal, norm, rfl⟩
    obtain ⟨s, rfl⟩ : ∃ s, x = fun _ => s := ⟨x 1, funext (Fin.forall_fin_two.2 ⟨diagonal, rfl⟩)⟩
    rw [pi_norm_const, Real.norm_eq_abs, abs_eq zero_le_one] at norm
    rw [circle_zero, circle_half]
    exact norm.symm.imp (fun e => ⟨i, by rw [e]⟩) fun e => ⟨i, by rw [e]⟩
  · exact fun _ ⟨i, e⟩ => ⟨i, _, by rw [circle_zero]; rfl, norm_circle _, e⟩
  · exact fun _ ⟨i, e⟩ => ⟨i, _, by rw [circle_half]; rfl, norm_circle _, e⟩

theorem exists_halves {x z : Ω} (p : Path x z) : ∃ (y : Ω) (out : Path x y) (home : Path y z), p = out.trans home := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨p half, (p.subpath 0 half).cast p.source.symm rfl, (p.subpath half 1).cast rfl p.target.symm,
    Path.ext (funext fun t => ?_)⟩
  rw [Path.trans_apply]
  split_ifs <;> refine congrArg p (Subtype.ext ?_) <;> simp only [Icc.coe_convexComb, half] <;> push_cast <;> ring

theorem curve_trans {x y z : Ω} (p : Path x y) (q : Path y z) (t : ℝ) :
    (p.trans q).curve t = if t ≤ 1 / 2 then p.curve (2 * t) else q.curve (2 * t - 1) := by
  split_ifs with h <;> refine congrArg Subtype.val ?_
  exacts [p.extend_trans_of_le_half q h, p.extend_trans_of_half_le q (le_of_not_ge h)]

/-- Splicing inserts the track of the halfway joint into the word that the circle reads. -/
theorem readsCore_splice (m : Holonomy Ω G) {i : ι} {μ : G} (reads : m.ReadsCore (T i) μ) :
    ∃ s : G, ∀ {k τ c}, HasTracks m k τ → (∀ x ∈ joints T, k x = x) → τ (T i (circle 0, 0)) = 1 →
      τ (T i (circle (1 / 2), 0)) = s * c * s⁻¹ → m.ReadsCore (splice k T i) (μ * c) := by
  obtain ⟨x, p, eq, conj⟩ := reads
  obtain ⟨g, rfl⟩ := isConj_iff.1 conj
  obtain ⟨y, out, home, rfl⟩ := exists_halves p
  replace eq (t) : T i (circle t, 0) = _ := (congrFun eq t).symm.trans (curve_trans out home t)
  have source : T i (circle 0, 0) = x := (eq _).trans (by simp [Path.curve])
  have middle : T i (circle (1 / 2), 0) = y := (eq _).trans (by simp [Path.curve])
  refine ⟨m.hol home * g⁻¹, fun {k τ c} tracks fixed start halfway => ?_⟩
  let out' : Path x y := (out.image tracks.isMap).cast (Subtype.ext (fixed x (joints_eq ▸ .inl ⟨i, source⟩)).symm)
    (Subtype.ext (fixed y (joints_eq ▸ .inr ⟨i, middle⟩)).symm)
  have longer : τ x * m.hol out' = m.hol out * τ y :=
    (congrArg _ (m.hol_congr fun _ => by rfl)).trans (tracks.hol_image out)
  rw [← source, ← middle, start, halfway, one_mul] at longer
  refine ⟨x, out'.trans home, funext fun t => ?_, isConj_iff.2 ⟨g, by rw [m.hol_trans, m.hol_trans, longer]; group⟩⟩
  specialize eq t
  simp only [curve_trans, splice]
  split_ifs at eq ⊢ with first side side
  · exact congrArg k eq.symm
  · exact (side (circle_outward first)).elim
  · rw [← eq, fixed _ ⟨i, _, le_antisymm (circle_homeward (le_of_not_ge first)) side, norm_circle t, rfl⟩]
  · exact eq.symm

/-- An algorithm finds nudges that take the curves `h a '' X` off `Y`. All the `h a` move only one compact set, so one
cutoff function serves, and we search for the vector. -/
theorem exists_effective_nudges (m : Holonomy Ω G) {U X Y : Set (R 4)} (hU : IsOpen U) (le : U ⊆ Ω) (hX : IsCurve X)
    (hY : IsCurve Y) (sU : IsSemilinear U) (sX : IsSemilinear X) (sY : IsSemilinear Y) (apart : Apart U X Y)
    {h : α → Perm (R 4)} (effective : EffectiveMap fun a => ⇑(h a)) (compact : IsCompact C) (sub : C ⊆ U)
    (moves : ∀ a, IsMove C (h a)) :
    ∃ p : α → Perm (R 4), (EffectiveMap fun a => ⇑(p a)) ∧ ∀ a, IsSlide U (p a) ∧ Apart U ((p a * h a) '' X) Y ∧
      ∃ τ, HasTracks m (p a) τ ∧ ∀ x ∉ U, τ x = 1 := by
  have isOpen := hU.sdiff hX.compact.isClosed
  obtain ⟨K, hK, inner, outer⟩ := exists_compact_between (compact.inter_right hY.compact.isClosed) isOpen
    fun x hx => ⟨sub hx.1, (apart x (sub hx.1) · hx.2)⟩
  obtain ⟨n⟩ := nonempty_nudges hK isOpen outer
  have cutoff := n.isSemilinear
  obtain ⟨ε, pos, small⟩ := exists_rat_btwn n.pos
  have exists_vector (a) : ∃ v, IsRational v ∧ ‖v‖ < ε ∧ ∀ x ∈ X, h a x + n.f (h a x) • v ∉ U ∩ Y := by
    obtain ⟨v, hv, short, off⟩ := exists_generic_nudge (u := 0)
      ((hX.move (moves a)).inter compact.isClosed) hY.compact hY
      (fun x hx => ⟨0, by simpa using hx⟩) (fun x hx => inner ⟨hx.1.2, hx.2⟩) n pos
    obtain ⟨p, hp, apply⟩ := n.exists_slide v hv (short.trans small)
    refine ⟨v, hv, short, fun x hx hit => ?_⟩
    rw [(moves a).eq_of_apply_notMem fun mem => off _ ⟨⟨x, hx, rfl⟩, mem⟩ hit.2, ← apply,
      hp.isMove.apply_eq fun h => h.2 hx] at hit
    exact apart x hit.1 hx hit.2
  obtain ⟨φ, computable, found⟩ := search
    (fun a (φ : Formula) => ‖(φ.toPoint : R 4)‖ < ε ∧ ∀ x ∈ X, h a x + n.f (h a x) • (φ.toPoint : R 4) ∉ U ∩ Y)
    (by semilinear) fun a => by
      obtain ⟨v, hv, good⟩ := exists_vector a
      obtain ⟨φ, rfl⟩ := hv.exists_formula
      exact ⟨φ, good⟩
  choose p hp apply using fun a => n.exists_slide (φ a).toPoint (by semilinear) ((found a).1.trans small)
  refine ⟨p, by simp only [fun a => funext (apply a)]; semilinear, fun a => ⟨(hp a).mono fun _ h => h.1, ?_, ?_⟩⟩
  · rintro _ mem ⟨x, hx, rfl⟩ hit
    exact (found a).2 x hx (apply a _ ▸ ⟨mem, hit⟩)
  · obtain ⟨τ, tracks, still, -⟩ := exists_straight_tracks m ((hp a).isMove.mono fun _ h => le h.1) fun x hx s hs => by
      rw [apply, add_sub_cancel_left, smul_smul]
      by_cases rests : n.f x = 0
      · simpa [rests] using hx
      · exact le (n.add_smul_mem rests ((found a).1.trans small)
          ⟨mul_nonneg hs.1 (n.mem_Icc x).1, mul_le_one₀ hs.2 (n.mem_Icc x).1 (n.mem_Icc x).2⟩).1
    exact ⟨τ, tracks, fun x hx => still x ((hp a).isMove.apply_eq fun h => hx h.1)⟩

/-- Detours for the halfway joints, and none for the others. -/
theorem exists_joint_words (framed : IsFramed Ω T) {c : ι → α → G} (hc : ∀ i, IsComputableWord (c i)) :
    ∃ d : R 4 → α → G, (∀ x, IsComputableWord (d x)) ∧ (∀ x, d x = 1 ∨ d x ∈ range c) ∧
      ∀ i, d (T i (circle 0, 0)) = 1 ∧ d (T i (circle (1 / 2), 0)) = c i := by
  classical
  obtain ⟨r, h⟩ := framed
  have mem (t) : (circle t, (0 : R 3)) ∈ tube r := mem_tube_zero (norm_circle t) h.pos
  refine ⟨fun x => if e : ∃ i, T i (circle (1 / 2), 0) = x then c e.choose else 1, fun x => ?_, fun x => ?_,
    fun i => ⟨dite_eq_right ?_, (dite_eq_left ⟨i, rfl⟩).trans (congrArg c ?_)⟩⟩
  · dsimp only
    split_ifs
    exacts [hc _, .const 1]
  · dsimp only
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  · rintro ⟨j, e⟩
    obtain rfl := h.disjoint _ _ _ (mem _) _ (mem _) e
    have := congrArg (·.1 0) ((h.emb j).injOn (mem _) (mem _) e)
    simp only [circle_zero, circle_half] at this
    linarith
  · exact h.disjoint _ _ _ (mem _) _ (mem _) (Exists.choose_spec (p := fun j => T j (circle (1 / 2), 0) = _) _)

end Sliding

open Sliding

/-- **Sending circles on a detour.** Let the framed circles `T i` in an open set `Ω` of `ℝ⁴` represent `μ i`. An
algorithm finds framed circles that represent `μ i * c i a`. Whenever the detours `c i a` can be shrunk in a larger open
set, a PL homeomorphism of that set takes the old circles to the new ones, with their framings. -/
theorem exists_detours {α ι G : Type} [Coded α] [Finite ι] [Group G] {Ω : Set (R 4)} (isOpen : IsOpen Ω)
    (hΩ : IsSemilinear Ω) (m : Marking Ω G) {T : ι → R 2 × R 3 → R 4} (framed : IsFramed Ω T) {μ : ι → G}
    (reads : ∀ i, m.ReadsCore (T i) (μ i)) {c : ι → α → G} (hc : ∀ i, IsComputableWord (c i)) :
    ∃ T' : α → ι → R 2 × R 3 → R 4, (∀ i, EffectiveMap fun a => T' a i) ∧ ∀ a,
      IsFramed Ω (T' a) ∧ (∀ i, m.ReadsCore (T' a i) (μ i * c i a)) ∧
      ∀ Ω', IsOpen Ω' → ∀ sub : Ω ⊆ Ω', (∀ i, m.DiesIn sub (c i a)) →
        ∃ h, IsMove Ω' h ∧ SameGerm (fun i => h ∘ T i) (T' a) := by
  have tubes := framed.isSemilinear
  have finite : (joints T).Finite := joints_eq ▸ (finite_range _).union (finite_range _)
  -- Push the halfway joints around the detours.
  choose s inserts using fun i => readsCore_splice m.toHolonomy (reads i)
  obtain ⟨d, hd, values, at_joints⟩ := exists_joint_words framed (c := fun i a => s i * c i a * (s i)⁻¹)
    fun i => ((IsComputableWord.const _).mul (hc i)).mul (.const _)
  obtain ⟨h, C, effective, compact, inside, pushes⟩ := canPush m isOpen finite (part_subset framed)
    (by rw [joints_eq, circle_zero, circle_half]; rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> semilinear)
    (c := fun a x => d x a) hd
  -- Nudge the outward halves off the homeward halves, and splice.
  obtain ⟨p, effective', nudges⟩ := exists_effective_nudges m.toHolonomy (isOpen.sdiff finite.isClosed)
    (fun _ h => h.1) (isCurve_part framed (isClosed_half 1 0)) (isCurve_part framed (isClosed_half 0 1)) (by semilinear)
    (by semilinear) (by semilinear) (apart_halves framed Ω) effective compact inside fun a => (pushes a).1
  refine ⟨fun a => splice (fun x => p a (h a x)) T, fun i => by unfold splice; semilinear, fun a => ?_⟩
  obtain ⟨move, ⟨τ, tracks, detours, -⟩, slide⟩ := pushes a
  obtain ⟨nudge, apart, τ', tracks', still⟩ := nudges a
  have both := nudge.isMove.mul (move.mono inside)
  have track {x} (hx : x ∈ joints T) : τ x * τ' (h a x) = d x a := by
    rw [move.apply_eq fun mem => (inside mem).2 hx, still x fun mem => mem.2 hx, mul_one, detours x hx]
  refine ⟨isFramed_splice framed both apart, fun i => ?_, fun Ω' hΩ' sub dies => ?_⟩
  · exact inserts i (tracks'.mul tracks) (fun x hx => both.apply_eq fun mem => mem.2 hx)
      ((track (joints_eq ▸ .inl ⟨i, rfl⟩)).trans (congrFun (at_joints i).1 a))
      ((track (joints_eq ▸ .inr ⟨i, rfl⟩)).trans (congrFun (at_joints i).2 a))
  · refine exists_move_splice (k := p a * h a) framed hΩ'
      (.mul (nudge.mono fun _ hx => ⟨sub hx.1, hx.2⟩) (slide Ω' hΩ' sub fun x _ => ?_))
      fun x mem out home => apart x ⟨part_subset framed home, mem.2⟩ out home
    obtain e | ⟨i, e⟩ := values x
    · simpa [e] using m.diesIn_one sub
    · exact fun y loop conj => dies i y loop (conj.trans (isConj_iff.2 ⟨s i, congrFun e a⟩).symm)

end FourSphere
