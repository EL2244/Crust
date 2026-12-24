import MappingClasses.Leaf.Turning
import MappingClasses.Leaf.Survey
import MappingClasses.Leaf.Marks
import MappingClasses.Leaf.Reducing
import MappingClasses.Groups.DehnNielsenBaer

/-!
# Landmarks

From a class we compute a short list of chords, its *landmarks*. We pass to a power that is steady at a puncture, walk
around the puncture to find an arc in every basin, and list these arcs and their marks. We try all punctures and all
small powers, so the list also has useless entries, which do no harm.

If the walk meets a fixed arc, then that landmark has a finite orbit. Otherwise some mark lies on the axis of its basin.
Such a mark crosses no reducing curve, and is found again in any other coordinates, up to a power of the class. So a
conjugator takes some landmark to a landmark. Note 000179 on braids gets such a list from towers (Lemma 13.4).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {T T' : Triangulation} {f f' : Lift}

namespace Leaf

variable {p a b z : Cusp} {g γ : Perm Cusp} {n : ℕ}

/-- The lift of `f` that is steady at `p`, if there is one. -/
def steadyLift (T : Triangulation) (p : Cusp) (f : Lift) : Lift :=
  let g := T.carryCusp (f.1 p) p * f
  toLift (T.loop p ^ (-⌊(canFind_turning.run (T, g, p)).val⌋)) * g

theorem Steady.steadyLift_eq (hg : Steady T p g) (same : g * f.1⁻¹ ∈ T.deck) : (steadyLift T p f).1 = g := by
  have back : f.1 * g⁻¹ ∈ T.deck := by simpa using inv_mem same
  have fixed : (T.carryCusp (f.1 p) p).1 (f.1 p) = p :=
    Triangulation.carryCusp_apply (Triangulation.puncture_eq_iff.2 ⟨_, same, by simpa using hg.apply_eq⟩)
  obtain ⟨k, e⟩ := Triangulation.exists_eq_zpow_loop (p := p) (mul_mem (T.carryCusp_mem (f.1 p) p) back)
    (by rwa [Perm.mul_apply, Perm.mul_apply, hg.inv.apply_eq])
  replace e : (T.carryCusp (f.1 p) p * f).1 = T.loop p ^ k * g := by simp [← e, mul_assoc]
  have turns : T.Turns _ p _ := canFind_turning.spec (T, T.carryCusp (f.1 p) p * f, p)
    ⟨e ▸ hg.isLift.deck_mul (zpow_mem (T.loop_mem p) k), fixed⟩
  rw [e] at turns
  rw [steadyLift, Subgroup.coe_mul, turns.unique (hg.turns.loop_mul hg.isLift k), e,
    coe_toLift (T.deck_le_lifts (zpow_mem (T.loop_mem p) _))]
  simp

/-- A list that contains the marks of the arc `a`. -/
def marks (T : Triangulation) (p : Cusp) (g : Lift) (a : Cusp) : List Cusp :=
  [g, g⁻¹].flatMap fun h => (canFind_spiralEnds.run (T, p, (T.power h (iterations T.size + 3)).1 a, a)).map (·.1 p)

theorem IsMark.mem_marks (h : IsMark T p f.1 a z) (hf : Fixes T p f.1) (ha : T.IsArc (p, a)) : z ∈ marks T p f a := by
  obtain ⟨_, either, v, ends, rfl⟩ := h
  obtain ⟨h, mem, rfl⟩ := (List.mem_map (l := [f, f⁻¹]) (f := Subtype.val)).1 either
  have hh : Fixes T p h.1 := by
    obtain rfl | rfl : h = f ∨ h = f⁻¹ := by simpa using mem
    exacts [hf, hf.inv]
  obtain ⟨v, hv, rfl⟩ := canFind_spiralEnds.spec (T, p, _, a) ⟨(hh.zpow _).isArc ha, ha⟩ v ends
  exact List.mem_flatMap.2 ⟨h, mem, List.mem_map.2 ⟨v, by rwa [power_apply hh.isLift], rfl⟩⟩

theorem Fixes.sameArc_of_fixed {f : Perm Cusp} (hg : Fixes T p g) (same : g * f⁻¹ ∈ T.deck) (fixed : g a = a) :
    T.SameArc (p, a) (f p, f a) :=
  .symm ⟨_, same, by simpa using hg.apply_eq, by simpa⟩

/-- If no arc is fixed, then two arcs in one basin share a mark that crosses no curve with a finite orbit. -/
theorem Steady.exists_mark (hg : Steady T p g) (free : ∀ z, z ≠ p → g z ≠ z) (ha : T.IsArc (p, a)) (hb : T.IsArc (p, b))
    (mem : b ∈ basin p g a) : ∃ z, IsMark T p g a z ∧ (∃ t : ℤ, IsMark T p g b ((g ^ t) z)) ∧
      ∀ γ, T.HasFiniteOrbit g γ → ¬ Separates γ p z := by
  obtain up | up := hg.up_or_up (free a ha.ne.symm)
  · obtain ⟨v, axis, mark, mark'⟩ := hg.exists_common_mark free ha up hb mem
    exact ⟨_, mark, mark', fun _ => axis.not_separates hg.toFixes free⟩
  have free' (z : Cusp) (ne : z ≠ p) : g⁻¹ z ≠ z := mt inv_fixed_iff.1 (free z ne)
  obtain ⟨v, axis, mark, t, mark'⟩ := hg.inv.exists_common_mark free' ha up hb (basin_inv ▸ mem)
  refine ⟨_, mark.of_inv, ⟨-t, inv_zpow' g t ▸ mark'.of_inv⟩, fun γ ⟨curve, n, pos, δ, hδ, e⟩ =>
    axis.not_separates hg.inv.toFixes free' ⟨curve, n, pos, _, (hg.isLift.pow n).inv_conj_mem (inv_mem hδ), ?_⟩⟩
  have : (g ^ n)⁻¹ * δ⁻¹ * (g ^ n * γ * (g ^ n)⁻¹) * δ * g ^ n = (g ^ n)⁻¹ * δ⁻¹ * (δ * γ * δ⁻¹) * δ * g ^ n := by
    rw [e]
  simpa [mul_assoc] using this

end Leaf

open Leaf

/-- The landmarks of the class `f`. For every puncture and every small power that could be steady there, we list the
arcs of the survey and their marks. -/
def landmarks (T : Triangulation) (f : Lift) : List Chord :=
  T.edges.flatMap fun e => (List.range (T.size * iterations T.size + 1)).flatMap fun n =>
    let g := steadyLift T e.1 (T.power f n)
    (survey T e.1 g e.2).flatMap fun a => (a :: marks T e.1 g a).map fun z => (e.1, z)

@[polytime] theorem polyTime_landmarks : PolyTime fun p : Triangulation × Lift => landmarks p.1 p.2 := by polytime

/-- The landmarks contain a fixed arc, or else the marks of some arc in every basin. -/
theorem Leaf.Steady.fixed_or_covers {g : Perm Cusp} {n : ℕ} {p : Cusp} (hg : Steady T p g) (hf : IsLift T T f.1)
    (e : Fin T.size) (hp : (T.edge e).1 = p) (le : n ≤ T.size * iterations T.size) (same : g * (f.1 ^ n)⁻¹ ∈ T.deck) :
    (∃ a, (p, a) ∈ landmarks T f ∧ T.IsArc (p, a) ∧ g a = a) ∨
      Covers T p g {a | T.IsArc (p, a) ∧ ∀ z, IsMark T p g a z → (p, z) ∈ landmarks T f} := by
  subst hp
  obtain rfl := hg.steadyLift_eq (f := T.power f n) (by rwa [hf.power_eq, Subgroup.coe_pow])
  have listed {a z : Cusp} (ha) (hz) : ((T.edge e).1, z) ∈ landmarks T f :=
    List.mem_flatMap.2 ⟨T.edge e, List.mem_map_of_mem (List.mem_range.2 e.2), List.mem_flatMap.2
      ⟨n, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨z, hz, rfl⟩⟩⟩⟩
  refine or_iff_not_imp_left.2 fun none => (hg.covers_survey (T.over_edge e).farey
    fun a mem simple fixed => none ⟨a, listed mem List.mem_cons_self, simple, fixed⟩).mono ?_
  exact fun a ⟨mem, simple⟩ =>
    ⟨simple, fun z mark => listed mem (List.mem_cons_of_mem _ (mark.mem_marks hg.toFixes simple))⟩

/-- **Some landmark has a finite orbit, or crosses no curve with a finite orbit.** -/
theorem exists_landmark_not_separates (hf : IsLift T T f.1) : ∃ a ∈ landmarks T f, T.IsArc a ∧
    ((∃ n : ℕ, 0 < n ∧ T.SameArc a ((f.1 ^ n) a.1, (f.1 ^ n) a.2)) ∨
      ∀ γ, T.HasFiniteOrbit f.1 γ → ¬ Separates γ a.1 a.2) := by
  have e : Fin T.size := ⟨0, T.size_pos⟩
  obtain ⟨n, pos, le, g, same, hg⟩ := exists_steady_pow hf (T.edge e).1
  obtain ⟨a, mem, simple, fixed⟩ | covers := hg.fixed_or_covers hf e rfl le same
  · exact ⟨_, mem, simple, .inl ⟨n, pos, hg.sameArc_of_fixed same fixed⟩⟩
  obtain ⟨a, ⟨simple, listed⟩, -⟩ := covers _ (T.over_edge e).farey.ne.symm
  have free := fun z => covers.moved (y := z) hg.toFixes
  obtain ⟨z, mark, -, misses⟩ := hg.exists_mark free simple simple (hg.mem_basin_self (free a simple.ne.symm))
  refine ⟨_, listed z mark, mark.isArc, .inr fun γ hγ => misses γ ?_⟩
  simpa using ((Triangulation.hasFiniteOrbit_pow hf pos).2 hγ).conj (ψ := 1) (f' := g) (hf.pow n)
    ⟨.one T, by simpa using inv_mem same⟩

/-- Up to a power of `f`, **every conjugator between pseudo-Anosov classes takes some landmark to a landmark.** Here we
only use that no simple arc has a finite orbit. -/
theorem exists_landmarks_match (hf : IsLift T T f.1) (hf' : IsLift T' T' f'.1)
    (infinite : ∀ a, T.IsArc a → ∀ n : ℕ, 0 < n → ¬ T.SameArc a ((f.1 ^ n) a.1, (f.1 ^ n) a.2)) {ψ : Perm Cusp}
    (hψ : Conjugates T T' ψ f.1 f'.1) : ∃ a ∈ landmarks T f, ∃ a' ∈ landmarks T' f', T.IsArc a ∧
      ∃ t : ℤ, T'.SameArc ((ψ * f.1 ^ t) a.1, (ψ * f.1 ^ t) a.2) a' := by
  have e : Fin T.size := ⟨0, T.size_pos⟩
  obtain ⟨p, hp⟩ : ∃ p, (T.edge e).1 = p := ⟨_, rfl⟩
  obtain ⟨n, pos, le, g, same, hg⟩ := exists_steady_pow hf p
  have moved (a : Cusp) (simple : T.IsArc (p, a)) : g a ≠ a := mt (hg.sameArc_of_fixed same) (infinite _ simple n pos)
  have covers := (hg.fixed_or_covers hf e hp le same).resolve_left fun ⟨a, _, simple, fixed⟩ => moved a simple fixed
  obtain ⟨a, ⟨simple, listed⟩, -⟩ := covers _ (hp ▸ (T.over_edge e).farey.ne.symm)
  -- Choose the lift of the conjugator so that it takes `p` to a cusp at which `f'` has been surveyed.
  have lies := T'.over_under (exists_farey (ψ p)).choose_spec
  generalize T'.under _ _ = e' at lies
  obtain ⟨δ, hδ, hp', -⟩ := lies.exists_deck (T'.over_edge e')
  have hφ := hψ.deck_mul hf hδ
  have size := hψ.isLift.size_eq
  obtain ⟨φ, eφ⟩ : ∃ φ, δ * ψ = φ := ⟨_, rfl⟩
  rw [← Perm.mul_apply, eφ] at hp'
  rw [eφ] at hφ
  have pull {b : Cusp} (hb : T'.IsArc (φ p, φ b)) : T.IsArc (p, b) := (Triangulation.isArc_smul_iff hφ.isLift).1 hb
  obtain ⟨b, -, hb, fixed⟩ | covers' := (hg.conj hφ.isLift).fixed_or_covers hf' e' hp'.symm (size ▸ le)
    (by simpa [mul_assoc] using mul_mem (hφ.isLift.conj_mem same) (hφ.pow hf n).mem)
  · obtain ⟨b, rfl⟩ := φ.surjective b
    exact absurd (by simpa using fixed) (moved b (pull hb))
  -- Up to whole turns, `a` shares its basin with the preimage of an arc of that survey.
  obtain ⟨b, ⟨hb, listed'⟩, k, mem⟩ := covers' (φ a) (φ.injective.ne simple.ne.symm)
  obtain ⟨b, rfl⟩ := φ.surjective b
  have turn := (Fixes.loop T p).zpow
  obtain ⟨z, mark, ⟨t, mark'⟩, -⟩ := hg.exists_mark (fun _ => covers.moved hg.toFixes) (pull hb)
    ((turn k).isArc simple) (by
      rw [hφ.isLift.loop_apply, conj_zpow] at mem
      simpa [mul_assoc] using mem_basin_conj hφ.isLift.inv.preservesOrder mem)
  -- So the two have a common mark `z`, up to whole turns, which do not change an arc, and a power of the class.
  replace mark' := mark'.conj (turn (-k)).isLift rfl
  rw [(turn _).apply_eq, mul_inv_eq_of_eq_mul (hg.commute_loop.zpow_right _).eq.symm, zpow_apply_zpow, neg_add_cancel,
    zpow_zero] at mark'
  refine ⟨_, listed _ mark', _, listed' _ (mark.conj hφ.isLift size), mark'.isArc, n * -t, ?_⟩
  have back : T.SameArc ((f.1 ^ (n * -t : ℤ)) p, (f.1 ^ (n * -t : ℤ)) ((T.loop p ^ (-k)) ((g ^ t) z))) (p, z) := by
    rw [zpow_mul, zpow_natCast]
    refine ⟨_, mul_mem (zpow_mem (T.loop_mem p) k) ((hf.pow n).zpow_mul_inv_mem same (-t)), ?_, ?_⟩ <;>
      rw [← Perm.mul_apply _ ((f.1 ^ n) ^ (-t)), mul_assoc, inv_mul_cancel_right, Perm.mul_apply]
    · rw [(hg.zpow _).apply_eq, (turn k).apply_eq]
    · rw [hg.zpow_loop_comm]
      simp
  subst eφ
  exact (back.map hψ.isLift).trans ⟨δ, hδ, rfl, rfl⟩

end MappingClasses
