import AnyHardCode.Advice.Descent.Protocol
import AnyHardCode.Advice.Plan

/-! # Either a label is false, or a smaller group has the same orbit

The transporter tells whether a label moves an orbit of the solvable group `R`. If no label moves any such orbit among the copies
of `x`, then the labels and their conjugates can be left out of every mask. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv MulAction PermGroups
open scoped Pointwise commutatorElement

section
variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] {s : Scale V} {H R M H' : Subgroup (Perm V)}
  {Λ : Finset (Perm V)} {t g : Perm V} {x : X}

/-- Since `M` commutes with the labels, one copy for each of its cosets is enough. -/
theorem AreLabels.fixes_orbit (labels : AreLabels s H R M Λ) (label : t ∈ Λ)
    (fixes : ∀ C ∈ cosets H M, ∃ r ∈ R, t • (pick C)⁻¹ • x = r • (pick C)⁻¹ • x) (mem : g ∈ H) :
    ∃ r ∈ R, t • g • x = r • g • x := by
  obtain ⟨m, hm, same⟩ := pick_mem (Set.Nonempty.smul_set (a := g⁻¹) (s := (M : Set (Perm V))) ⟨1, M.one_mem⟩)
  obtain ⟨r, hr, fixed⟩ := same ▸ fixes _ (mem_cosets.2 ⟨g⁻¹, H.inv_mem mem, rfl⟩)
  refine ⟨⁅t, m⁆ * (m * r * m⁻¹), R.mul_mem (labels.commute t label m hm) ((labels.normal (labels.le hm) r).1 hr), ?_⟩
  simp only [smul_eq_mul, mul_inv_rev, inv_inv, mul_smul] at fixed
  simp [commutatorElement_def, mul_smul, ← fixed]

omit [DecidableEq V] [Coded V] in
theorem IsPlan.same_orbit [Finite X] (plan : IsPlan s H R M Λ H') (fixes : ∀ t ∈ Λ, ∀ g ∈ H, ∃ r ∈ R, t • g • x = r • g • x)
    (mem : g ∈ H) : ∃ h ∈ H', h • x = g • x := by
  have preserves {n : Perm V} (maps : ∀ g ∈ H', ∃ h ∈ H', h • x = n • g • x) :
      n ∈ stabilizer (Perm V) {y | ∃ h ∈ H', h • x = y} :=
    (mem_stabilizer_set' (Set.toFinite _)).2 fun _ ⟨g, mem, copy⟩ => copy ▸ maps g mem
  have all : H ≤ stabilizer (Perm V) {y | ∃ h ∈ H', h • x = y} := by
    refine plan.supplement.trans (sup_le ((Subgroup.closure_le _).2 ?_) fun n hn => preserves fun g hg =>
      ⟨_, H'.mul_mem hn hg, mul_smul ..⟩)
    rintro _ ⟨h, hh, t, label, rfl⟩
    refine preserves fun g hg => ?_
    obtain ⟨r, hr, fixed⟩ := fixes t label (h⁻¹ * g) (H.mul_mem (H.inv_mem hh) (plan.proper.le hg))
    exact ⟨h * r * h⁻¹ * g, H'.mul_mem (plan.below ((plan.normal hh r).1 hr)) hg, by simpa [mul_smul] using fixed.symm⟩
  exact (mem_stabilizer_set.1 (all mem) x).2 ⟨1, H'.one_mem, one_smul ..⟩

end

/-- The transporter confirms that `t` fixes the orbit of the copy `g • x` under `R`. -/
def Setting.Confirms (S : Setting) (R : Subgroup (Perm S.V)) (t g : Perm S.V) : Prop :=
  S.transport R (g • S.x) (t • g • S.x) ∈ R ∧ S.transport R (g • S.x) (t • g • S.x) • g • S.x = t • g • S.x

theorem pick_mem_of_mem_cosets {V : Type} [Fintype V] [DecidableEq V] [Coded V] {H M : Subgroup (Perm V)} {C} (le : M ≤ H)
    (mem : C ∈ cosets H M) : pick C ∈ H := by
  obtain ⟨g, hg, rfl⟩ := mem_cosets.1 mem
  obtain ⟨m, hm, product⟩ := pick_mem (Set.Nonempty.smul_set (a := g) (s := (M : Set (Perm V))) ⟨1, M.one_mem⟩)
  exact product ▸ H.mul_mem hg (le hm)

variable {α : Type} {e : α → Tree} {S : α → Setting} {H R M : ∀ a, Subgroup (Perm (S a).V)} {Λ : ∀ a, Finset (Perm (S a).V)}

@[ptime] theorem pdec_confirms {t g : ∀ a, Perm (S a).V} (hS : Setting.Efficient e S) (hR : PTime e R) (ht : PTime e t)
    (hg : PTime e g) : PDec e fun a => (S a).Confirms (R a) (t a) (g a) :=
  have copy := hS.action.ptime_smul hg hS.object
  have moved := hS.action.ptime_smul ht copy
  have answer := hS.ptime_transport hR copy moved
  (PDec.memSubgroup answer hR).and (.eq (hS.action.ptime_smul answer copy) moved)

/-- A label that the transporter does not confirm is false. -/
theorem exists_falseLabel (hS : Setting.Efficient e S) (hH : PTime e H) (hR : PTime e R) (hM : PTime e M) (hΛ : PTime e Λ)
    (le : ∀ a, H a ≤ (S a).G) (labels : ∀ a, AreLabels (S a).scale (H a) (R a) (M a) (Λ a))
    (solvable : ∀ a, Group.IsSolvable (R a))
    (fails : ∀ a, ∃ p : Λ a × cosets (H a) (M a), ¬(S a).Confirms (R a) p.1.1 (pick p.2.1)⁻¹) :
    ∃ w : ∀ a, FalseLabel (S a), PTime e w ∧ ∀ a, (w a).H = H a := by
  have copies := ptime_cosets hH hM (Scale.pbound hS.scale 12 fun a => (labels a).index)
  obtain ⟨p, hp, fails⟩ := PDec.exists_ptime (.prod (.coeFinset hΛ) (.coeFinset copies)) (by by_parts) fails
  have mem (a) := inv_mem (pick_mem_of_mem_cosets (labels a).le (p a).2.2)
  refine ⟨fun a => ⟨H a, R a, M a, Λ a, _, _, le a, labels a, solvable a, (p a).1.2, mem a, fun r hr fixed => fails a ?_⟩,
    show PTime e fun a => (H a, R a, M a, Λ a, (p a).1.1, (pick (p a).2.1)⁻¹) by by_parts, fun _ => rfl⟩
  rw [Setting.Confirms, fixed]
  exact (S a).transports _ ((labels a).kernel_le.trans (le a)) (solvable a) _ (le a (mem a)) r hr

/-- In a group that is not solvable, a machine finds either a false label, or a proper subgroup with the same orbit. -/
theorem exists_falseLabel_or_smaller (maroti : Maroti) (babai : HasStringIso e fun a => (S a).scale.bound 12)
    (hS : Setting.Efficient e S) (hH : PTime e H) (le : ∀ a, H a ≤ (S a).G) (nonsolvable : ∀ a, ¬Group.IsSolvable (H a)) :
    ∃ (found : α → Prop) (w : ∀ a : {a // found a}, FalseLabel (S a.1)) (H' : ∀ a, Subgroup (Perm (S a).V)),
      PDec e found ∧ PTime (sub e found) w ∧ PTime e H' ∧ (∀ a, (w a).H = H a.1) ∧
      ∀ a, ¬found a → H' a < H a ∧ ∀ g ∈ H a, ∃ h ∈ H' a, h • (S a).x = g • (S a).x := by
  obtain ⟨R, M, H', Λ, hR, hM, hH', hΛ, plan⟩ := exists_plan maroti babai hS.scale hH nonsolvable
  have copies := ptime_cosets hH hM (Scale.pbound hS.scale 12 fun a => (plan a).index)
  let found (a) := ∃ p : Λ a × cosets (H a) (M a), ¬(S a).Confirms (R a) p.1.1 (pick p.2.1)⁻¹
  obtain ⟨w, hw, same⟩ := exists_falseLabel (hS.pull (e' := sub e found) Subtype.val .self) hH.restrict hR.restrict hM.restrict
    hΛ.restrict (le ·) (fun a => (plan a).toAreLabels) (fun a => (plan a).solvable) (·.2)
  refine ⟨found, w, H', by by_parts, hw, hH', same, fun a confirmed => ⟨(plan a).proper, fun _ => ?_⟩⟩
  exact (plan a).same_orbit fun t label _ => (plan a).fixes_orbit label fun C mem =>
    ⟨_, (not_exists_not.1 confirmed (⟨t, label⟩, ⟨C, mem⟩)).imp_right Eq.symm⟩

end AnyHardCode.Advice
