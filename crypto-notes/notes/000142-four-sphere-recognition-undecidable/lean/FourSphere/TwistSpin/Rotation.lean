import FourSphere.Homotopy.Spheres
import FourSphere.Tubes.Basic

/-!
# Twisting a solid torus, piecewise linearly

A rotation of the disc by a varying angle is not piecewise linear. Instead each concentric square slides along itself,
all at the same speed, and stops when it has gone around once. Done along a circle, this gives one full twist of the
solid torus.
-/
noncomputable section

namespace FourSphere.TwistSpin

open Set Metric Multiplicative Holonomy

/-- Two parametrizations of a compact set that identify the same points differ by a PL homeomorphism. -/
theorem exists_isPLEquiv_of_same_fibres {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] {K : Set E} {p q : E → F} (compact : IsCompact K)
    (hK : IsSemilinear K) (hp : IsSemilinearMap p) (hq : IsSemilinearMap q) (cp : Continuous p) (cq : Continuous q)
    (fibres : ∀ a ∈ K, ∀ b ∈ K, p a = p b ↔ q a = q b) :
    ∃ f, IsPLEquiv f (p '' K) (q '' K) ∧ ∀ a ∈ K, f (p a) = q a := by
  obtain ⟨f, hf, eq⟩ : ∃ f : F → F, IsSemilinearMap f ∧ ∀ a ∈ K, f (p a) = q a :=
    ⟨fun x => theUnique fun y => ∃ a ∈ K, p a = x ∧ q a = y, by semilinear,
      fun a ha => theUnique_eq ⟨a, ha, rfl, rfl⟩ fun _ ⟨b, hb, e, h⟩ => h ▸ (fibres b hb a ha).1 e⟩
  have image : f '' (p '' K) = q '' K := by rw [← image_comp]; exact EqOn.image_eq eq
  refine ⟨f, ⟨⟨image ▸ .of_isCompact (compact.image cp) (_root_.continuousOn_iff'.2 fun V hV => ?_) ?_, hf⟩,
    by semilinear, image⟩, eq⟩
  · refine ⟨_, ((compact.inter_right (hV.preimage cq).isClosed_compl).image cp).isClosed.isOpen_compl, ?_⟩
    ext x; simp only [mem_inter_iff, mem_preimage, mem_image, mem_compl_iff]; grind
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rwa [eq a ha, eq b hb, ← fibres a ha b hb] at e

private def wave (r v : ℝ) : ℝ := max (-r) (min r (min (2 * r - v) (2 * r + v)))

/-- The point at time `s` of a lap around the square of radius `r`. The lap takes the time `r`. -/
private def lap (r s : ℝ) : R 2 := ![wave r (8 * s - 3 * r), wave r (8 * s - 5 * r)]

variable {r s s' : ℝ}

private theorem lap_eq {y : R 2} : lap r s = y ↔ wave r (8 * s - 3 * r) = y 0 ∧ wave r (8 * s - 5 * r) = y 1 := by
  simp [lap, funext_iff, Fin.forall_fin_two]

private theorem lap_one (t : ℝ) : lap 1 t = circle t := by
  rw [lap_eq]
  simp only [circle, trapezoid, wave, abs_eq_max_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
  grind

/-- The four sides of the square. -/
private theorem lap_cases (h : s ∈ Icc 0 r) :
    4 * s ≤ r ∧ lap r s = ![8 * s - r, -r] ∨ r ≤ 4 * s ∧ 2 * s ≤ r ∧ lap r s = ![r, 8 * s - 3 * r] ∨
    r ≤ 2 * s ∧ 4 * s ≤ 3 * r ∧ lap r s = ![5 * r - 8 * s, r] ∨ 3 * r ≤ 4 * s ∧ lap r s = ![-r, 7 * r - 8 * s] := by
  obtain ⟨_, _⟩ := h
  simp only [lap_eq, wave, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_total (4 * s) r with h₁ | h₁
  · left; grind
  rcases le_total (2 * s) r with h₂ | h₂
  · right; left; grind
  rcases le_total (4 * s) (3 * r) with h₃ | h₃
  · right; right; left; grind
  · right; right; right; grind

private theorem norm_lap (h : s ∈ Icc 0 r) : ‖lap r s‖ = r := by
  have ⟨_, _⟩ := h
  obtain ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ := lap_cases h <;>
    simp only [e, norm_plane, abs_eq_max_neg, Matrix.cons_val_zero, Matrix.cons_val_one] <;> grind

private theorem lap_eq_lap (h : s ∈ Icc 0 r) (h' : s' ∈ Icc 0 r) :
    lap r s = lap r s' ↔ s = s' ∨ s + r = s' ∨ s = s' + r := by
  have ⟨_, _⟩ := h
  have ⟨_, _⟩ := h'
  obtain ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ := lap_cases h <;>
    obtain ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ := lap_cases h' <;>
    rw [e, e'] <;> clear e e' <;>
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;> grind

private theorem exists_lap (y : R 2) : ∃ s ∈ Icc 0 ‖y‖, lap ‖y‖ s = y := by
  obtain ⟨_, _⟩ := abs_le.1 (norm_le_pi_norm y 0)
  obtain ⟨_, _⟩ := abs_le.1 (norm_le_pi_norm y 1)
  have side : y 1 = -‖y‖ ∨ y 0 = ‖y‖ ∨ y 1 = ‖y‖ ∨ y 0 = -‖y‖ := by simp only [norm_plane, abs_eq_max_neg]; grind
  generalize ‖y‖ = r at *
  obtain ⟨s, hs⟩ : ∃ s, 8 * s = if y 1 ≤ y 0 then 2 * r + y 0 + y 1 else 6 * r - y 0 - y 1 :=
    ⟨_, mul_div_cancel₀ _ (by norm_num)⟩
  refine ⟨s, ⟨by grind, by grind⟩, lap_eq.2 ⟨?_, ?_⟩⟩ <;> unfold wave <;> grind

/-- Two laps in a row. -/
private def laps (r s : ℝ) : R 2 := lap r s + lap r (s - r) - lap r 0

private theorem laps_eq (h : s ∈ Icc 0 (2 * r)) : ∃ s' ∈ Icc 0 r, (s = s' ∨ s = s' + r) ∧ laps r s = lap r s' := by
  obtain ⟨_, _⟩ := h
  have rest {s} (h : s ≤ 0 ∨ r ≤ s) : lap r s = ![-r, -r] := by
    simp only [lap_eq, wave, Matrix.cons_val_zero, Matrix.cons_val_one]; grind
  rcases le_total s r with le | le
  · exact ⟨s, ⟨‹_›, le⟩, .inl rfl,
      by rw [laps, rest (.inl le_rfl), rest (.inl (sub_nonpos.2 le)), add_sub_cancel_right]⟩
  · exact ⟨s - r, ⟨by linarith, by linarith⟩, .inr (by ring),
      by rw [laps, rest (.inl le_rfl), rest (.inr le), add_sub_cancel_left]⟩

/-- The product of the unit circle and the closed unit disc. -/
def solidTorus : Set (R 2 × R 2) := {a | ‖a.1‖ = 1 ∧ ‖a.2‖ ≤ 1}

/-- A PL homeomorphism of the solid torus that keeps each disc and each concentric square in it, and fixes one disc. -/
structure IsTwist (f : R 2 × R 2 → R 2 × R 2) : Prop where
  equiv : IsPLEquiv f solidTorus solidTorus
  fst : ∀ a ∈ solidTorus, (f a).1 = a.1
  norm : ∀ a ∈ solidTorus, ‖(f a).2‖ = ‖a.2‖
  start : ∀ y, ‖y‖ ≤ 1 → f (circle 0, y) = (circle 0, y)

/-- Coordinates `(θ, r, s)` on the solid torus: a time on the circle, a radius, and a time on the square of that
radius. -/
private def polar : Set (ℝ × ℝ × ℝ) := {a | a.1 ∈ Icc (0 : ℝ) 1 ∧ a.2.2 ∈ Icc 0 a.2.1 ∧ a.2.1 ≤ 1}

private def before (a : ℝ × ℝ × ℝ) : R 2 × R 2 := (lap 1 a.1, lap a.2.1 a.2.2)

private def after (a : ℝ × ℝ × ℝ) : R 2 × R 2 := (lap 1 a.1, laps a.2.1 (a.2.2 + min a.2.1 a.1))

private theorem after_eq {θ : ℝ} (h : (θ, r, s) ∈ polar) :
    ∃ s', (θ, r, s') ∈ polar ∧ (s + min r θ = s' ∨ s + min r θ = s' + r) ∧ after (θ, r, s) = before (θ, r, s') := by
  have ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ := h
  obtain ⟨s', mem, cases, eq⟩ := laps_eq (r := r) (s := s + min r θ) ⟨by grind, by grind⟩
  exact ⟨s', ⟨h.1, mem, h.2.2⟩, cases, Prod.ext rfl eq⟩

private theorem before_eq_before {θ θ' r' : ℝ} (h : (θ, r, s) ∈ polar) (h' : (θ', r', s') ∈ polar) :
    before (θ, r, s) = before (θ', r', s') ↔
      (θ = θ' ∨ θ + 1 = θ' ∨ θ = θ' + 1) ∧ r = r' ∧ (s = s' ∨ s + r = s' ∨ s = s' + r) := by
  refine Prod.ext_iff.trans (and_congr (lap_eq_lap h.1 h'.1) ⟨fun e => ?_, ?_⟩)
  · obtain rfl : r = r' := (norm_lap h.2.1).symm.trans ((congrArg _ e).trans (norm_lap h'.2.1))
    exact ⟨rfl, (lap_eq_lap h.2.1 h'.2.1).1 e⟩
  · rintro ⟨rfl, e⟩
    exact (lap_eq_lap h.2.1 h'.2.1).2 e

private theorem image_before : before '' polar = solidTorus := by
  refine Subset.antisymm ?_ fun a ha => ?_
  · rintro _ ⟨a, h, rfl⟩
    exact ⟨norm_lap h.1, (norm_lap h.2.1).trans_le h.2.2⟩
  · obtain ⟨θ, hθ, e⟩ := ha.1 ▸ exists_lap a.1
    obtain ⟨s, hs, e'⟩ := exists_lap a.2
    exact ⟨(θ, ‖a.2‖, s), ⟨hθ, hs, ha.2⟩, Prod.ext e e'⟩

private theorem image_after : after '' polar = before '' polar := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨⟨θ, r, s⟩, h, rfl⟩
  · obtain ⟨s', mem, -, eq⟩ := after_eq h
    exact ⟨_, mem, eq.symm⟩
  · have ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ := h
    have back : (θ, r, if min r θ ≤ s then s - min r θ else s - min r θ + r) ∈ polar :=
      ⟨h.1, ⟨by grind, by grind⟩, h.2.2⟩
    obtain ⟨s', mem, cases, eq⟩ := after_eq back
    exact ⟨_, back, eq.trans ((before_eq_before mem h).2 (by grind))⟩

/-- One full twist: it drags a point of the boundary around the disc once. -/
private theorem exists_full_twist : ∃ f, IsTwist f ∧ ∀ t, (f (circle t, circle 0)).2 = circle t := by
  have compact : IsCompact polar :=
    (isCompact_Icc (a := (0 : ℝ × ℝ × ℝ)) (b := 1)).of_isClosed_subset
      (by simp only [polar, mem_Icc]
          repeat' first | apply IsClosed.and | exact isClosed_le (by fun_prop) (by fun_prop))
      fun a ⟨hθ, hs, hr⟩ => ⟨⟨hθ.1, hs.1.trans hs.2, hs.1⟩, hθ.2, hr, hs.2.trans hr⟩
  have continuous : Continuous fun a : ℝ × ℝ => lap a.1 a.2 := by unfold lap wave; fun_prop
  obtain ⟨f, hf, eq⟩ := exists_isPLEquiv_of_same_fibres (p := before) (q := after) compact (by semilinear) (by semilinear)
    (by semilinear) (by unfold before; fun_prop) (by unfold after laps; fun_prop) (by
      rintro ⟨θ, r, s⟩ h ⟨θ', r', s'⟩ h'
      obtain ⟨u, hu, cases, e⟩ := after_eq h
      obtain ⟨u', hu', cases', e'⟩ := after_eq h'
      rw [e, e', before_eq_before h h', before_eq_before hu hu']
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      simp only [polar, mem_ofPred_eq, mem_Icc] at h h' hu hu'
      clear e e' continuous compact
      grind (splits := 40))
  rw [image_after, image_before] at hf
  have slide {θ r s s' : ℝ} (h : (θ, r, s) ∈ polar) (h' : (θ, r, s') ∈ polar) (sum : s + min r θ = s') :
      f (lap 1 θ, lap r s) = (lap 1 θ, lap r s') := by
    obtain ⟨u, hu, cases, e⟩ := after_eq h
    exact ((eq _ h).trans e).trans ((before_eq_before hu h').2 ⟨.inl rfl, rfl, by rw [← sum]; tauto⟩)
  refine ⟨f, ⟨hf, ?_, ?_, fun y hy => ?_⟩, fun t => ?_⟩
  · rw [← image_before]; rintro _ ⟨a, ha, rfl⟩; rw [eq a ha]; rfl
  · rw [← image_before]; rintro _ ⟨⟨θ, r, s⟩, ha, rfl⟩
    obtain ⟨u, hu, -, e⟩ := after_eq ha
    rw [eq _ ha, e]
    exact (norm_lap hu.2.1).trans (norm_lap ha.2.1).symm
  · obtain ⟨s, hs, e⟩ := exists_lap y
    have mem : ((0 : ℝ), ‖y‖, s) ∈ polar := ⟨by simp, hs, hy⟩
    simpa only [e, lap_one] using slide mem mem (by simp)
  · obtain ⟨θ, hθ, same⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, circle θ = circle t :=
      ⟨_, (projIcc 0 1 zero_le_one t).2, congrFun curve_circlePath t⟩
    have drag := slide (θ := θ) (r := 1) (s := 0) (s' := θ) ⟨hθ, by simp, le_rfl⟩ ⟨hθ, hθ, le_rfl⟩ (by simp [hθ.2])
    simp only [lap_one, same] at drag
    rw [drag]

/-- **A twist with `n` full turns.** -/
theorem exists_twist (n : ℕ) : ∃ f, IsTwist f ∧
    ∀ y, 0 < ‖y‖ → ‖y‖ ≤ 1 → winding.Reads (fun t => (f (circle t, y)).2) (ofAdd 1 ^ n) := by
  induction n with
  | zero =>
    exact ⟨id, ⟨.refl (by semilinear), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun y pos _ => reads_const _ (norm_pos_iff.1 pos)⟩
  | succ n ih =>
    obtain ⟨g, hg, winds⟩ := ih
    obtain ⟨f, hf, rim⟩ := exists_full_twist
    refine ⟨f ∘ g, ⟨hf.equiv.comp hg.equiv, fun a ha => (hf.fst _ (hg.equiv.mapsTo ha)).trans (hg.fst a ha),
      fun a ha => (hf.norm _ (hg.equiv.mapsTo ha)).trans (hg.norm a ha),
      fun y hy => (congrArg f (hg.start y hy)).trans (hf.start y hy)⟩, fun y pos le => ?_⟩
    -- the full twist induces the homomorphism `ℤ × ℤ → ℤ` that adds the two winding numbers
    have shell : IsShell {y : R 2 | ‖y‖ ≤ 1 ∧ 0 < ‖y‖} 1 :=
      ⟨closedBall 0 1, 0, convex_closedBall _ _, le_rfl, one_pos, fun y h => by simp [h], by simp⟩
    have sub : {y : R 2 | ‖y‖ ≤ 1 ∧ 0 < ‖y‖} ⊆ {y | y ≠ 0} := fun _ h => norm_pos_iff.1 h.2
    have disc : (winding.restrict sub).IsMarking :=
      (shell.isPiOneIso_of_subset (isShell_ne_zero one_pos) sub).isMarking_comap.2 winding.isMarking
    obtain ⟨w, one⟩ := exists_marking_circle
    have around : w.Reads circle (ofAdd 1) := one ▸ w.reads_circle
    obtain ⟨φ, hφ⟩ := (w.isMarking.prod disc).exists_induces winding.toHolonomy (φ := fun a => (f a).2)
      ⟨continuous_snd.comp_continuousOn (hf.equiv.continuousOn.mono fun _ h => ⟨h.1, h.2.1⟩),
        fun a h => norm_pos_iff.1 (h.2.2.trans_eq (hf.norm a ⟨h.1, h.2.1⟩).symm)⟩
    have first : φ (ofAdd 1, 1) = ofAdd 1 := isConj_iff_eq.1 <|
      (hφ.reads (around.prod (reads_const (c := circle 0) _ (by simp)))).isConj
        ((reads_winding one_pos).congr (by simp [rim]))
    have second : φ (1, ofAdd 1) = ofAdd 1 := isConj_iff_eq.1 <|
      (hφ.reads ((w.reads_const (norm_circle 0)).prod ((reads_restrict sub).2 ⟨reads_winding one_pos, by simp⟩))).isConj
        ((reads_winding one_pos).congr (by simp [hf.start]))
    have mem (t) : (circle t, y) ∈ solidTorus := ⟨norm_circle t, le⟩
    have sum : φ (ofAdd 1, ofAdd 1 ^ n) = ofAdd 1 ^ (n + 1) := by
      rw [show (ofAdd (1 : ℤ), ofAdd (1 : ℤ) ^ n) = (1, ofAdd 1) ^ n * (ofAdd 1, 1) by simp, map_mul, map_pow, first,
        second, pow_succ]
    exact sum ▸ (hφ.reads (around.prod ((reads_restrict sub).2 ⟨winds y pos le, fun t => by
      rw [mem_ofPred_eq, hg.norm _ (mem t)]; exact ⟨le, pos⟩⟩))).congr fun t =>
        congrArg (fun a => (f a).2) (Prod.ext (hg.fst _ (mem t)).symm rfl)

end FourSphere.TwistSpin
