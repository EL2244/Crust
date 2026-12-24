import FourSphere.Homotopy.Codimension
import FourSphere.Tubes.Collar

/-!
# The unknot and its satellites

Write a point of `ℝ⁴` as a point of `ℝ³` and a height. Forgetting the direction in `ℝ³` maps `ℝ⁴` to a half-plane, and
the unknot is the preimage of one point. Since 2-spheres are simply connected, this map does not change fundamental
groups. So the unknot has the group `ℤ`, and a knot inside its tube has the same group in `ℝ⁴` as in the tube.
-/
noncomputable section

namespace FourSphere.TwistSpin

open Set Metric Holonomy Multiplicative

private def horizontal (v : R 4) : R 3 := fun i => v i.castSucc

private def withHeight (x : R 3) (h : ℝ) : R 4 := ![x 0, x 1, x 2, h]

@[simp] private theorem horizontal_withHeight (x : R 3) (h : ℝ) : horizontal (withHeight x h) = x := by
  funext i; fin_cases i <;> rfl

@[simp] private theorem withHeight_three (x : R 3) (h : ℝ) : withHeight x h 3 = h := rfl

@[simp] private theorem withHeight_horizontal (v : R 4) : withHeight (horizontal v) (v 3) = v := by
  funext i; fin_cases i <;> rfl

@[fun_prop] private theorem continuous_horizontal : Continuous horizontal := continuous_pi fun _ => continuous_apply _

@[fun_prop] private theorem continuous_withHeight : Continuous fun a : R 3 × ℝ => withHeight a.1 a.2 := by
  unfold withHeight; fun_prop

/-- The map to the half-plane `y 0 ≥ -3`. The unknot goes to the origin. -/
private def profile (v : R 4) : R 2 := ![6 * ‖horizontal v‖ - 3, v 3]

@[fun_prop] private theorem continuous_profile : Continuous profile := by unfold profile; fun_prop

private theorem profile_zero (v : R 4) : profile v 0 = 6 * ‖horizontal v‖ - 3 := rfl

private theorem profile_withHeight {x : R 3} {y : R 2} (h : ‖x‖ = (y 0 + 3) / 6) :
    profile (withHeight x (y 1)) = y := by
  funext i; fin_cases i <;> simp [profile, h]; ring

/-- Away from the axis, `ℝ⁴` is the product of a 2-sphere and the open half-plane. -/
private theorem isPiOneIso_profile_off_axis {D : Set (R 2)} (hD : IsPathConnected D) (off : ∀ y ∈ D, -3 < y 0) :
    IsPiOneIso profile (profile ⁻¹' D) D := by
  have sphere := isSimplyConnected_unitSphere (n := 3) le_rfl
  have ne {v} (hv : v ∈ profile ⁻¹' D) : horizontal v ≠ 0 := norm_pos_iff.1 (by linarith [off _ hv, profile_zero v])
  have direction := isMap_normalize.comp (.of_continuous continuous_horizontal fun _ => ne)
  have radius {a : R 3 × R 2} (ha : a ∈ {u : R 3 | ‖u‖ = 1} ×ˢ D) : ‖((a.2 0 + 3) / 6) • a.1‖ = (a.2 0 + 3) / 6 := by
    rw [norm_smul_of_nonneg (by linarith [off _ ha.2]), ha.1, mul_one]
  refine (IsPiOneIso.snd sphere hD).comp (φ := fun v => (‖horizontal v‖⁻¹ • horizontal v, profile v))
    (.of_inverse (ψ := fun a => withHeight (((a.2 0 + 3) / 6) • a.1) (a.2 1))
      ⟨direction.continuousOn.prodMk continuous_profile.continuousOn, fun _ hv => ⟨direction.mapsTo hv, hv⟩⟩
      (.of_continuous (by fun_prop) fun a ha => ?_) (fun v hv => ?_) (fun a ha => ?_)
      (.inr (sphere.isPathConnected.prod hD)))
  · rw [mem_preimage, profile_withHeight (radius ha)]; exact ha.2
  · simp [profile, smul_smul, ne hv]
  · rw [profile_withHeight (radius ha), horizontal_withHeight, radius ha, inv_smul_smul₀ (by linarith [off _ ha.2])]

/-- Outside a tube around the unknot, `ℝ⁴` has the same group as the punctured plane. -/
private theorem isPiOneIso_profile {b : ℝ} (nonneg : 0 ≤ b) (lt : b < 1) :
    IsPiOneIso profile {v | b < ‖profile v‖} {y | y ≠ 0} := by
  have strip {I : Set ℝ} (h : Convex ℝ I) : Convex ℝ {y : R 2 | y 0 ∈ I} :=
    h.linear_preimage (.proj 0 : R 2 →ₗ[ℝ] ℝ)
  have coordinate (y : R 2) := abs_le.1 (norm_le_pi_norm y 0)
  have shell : IsShell {y : R 2 | -3 < y 0 ∧ b < ‖y‖} 1 :=
    ⟨_, b, strip (convex_Ioi (-3)), nonneg, lt, fun y h => show -3 < y 0 by linarith [(coordinate y).1], fun _ => .rfl⟩
  have off := isPiOneIso_profile_off_axis shell.isPiOneIso.isPathConnected_target fun _ h => h.1
  have near := (strip (convex_Ioo (-3) (-1))).isSimplyConnected ⟨fun _ => -2, by norm_num⟩
  have overlap := (isPiOneIso_profile_off_axis near.isPathConnected fun _ h => h.1).isSimplyConnected_iff.2 near
  have axis : IsSimplyConnected {v | profile v 0 < -1} := by
    rw [show {v | profile v 0 < -1} = horizontal ⁻¹' ball 0 (1 / 3) by ext; simp [profile_zero]; grind]
    exact ((convex_ball 0 _).linear_preimage (.funLeft ℝ ℝ Fin.castSucc)).isSimplyConnected ⟨0, mem_ball_self (by norm_num)⟩
  have far {v} (h : profile v 0 < -1) : b < ‖profile v‖ := by linarith [(coordinate (profile v)).1]
  have s : IsSplitting {v | b < ‖profile v‖} (profile ⁻¹' {y | -3 < y 0 ∧ b < ‖y‖}) {v | profile v 0 < -1}
      (profile ⁻¹' {y | y 0 ∈ Ioo (-3) (-1)}) :=
    ⟨.of_isOpen (.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))) fun _ h => h.2,
      .of_isOpen (isOpen_lt (by fun_prop) (by fun_prop)) fun _ => far,
      fun v hv => (lt_or_ge (-3) (profile v 0)).imp (⟨·, hv⟩) fun h => h.trans_lt (by norm_num),
      fun v => ⟨fun h => ⟨⟨h.1, far h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩, overlap.isPathConnected⟩
  exact (s.isPiOneIso (.of_isSimplyConnected (.inclusion s.subset_right) overlap axis)
    (.inl off.isPathConnected_source)).of_comp_right
    (.of_continuous continuous_profile fun _ h => norm_pos_iff.1 (nonneg.trans_lt h))
    ((shell.isPiOneIso_of_subset (isShell_ne_zero one_pos) fun _ h => norm_pos_iff.1 (nonneg.trans_lt h.2)).comp off)

/-- **The unknot**, with its product neighbourhood. -/
def unknot (a : R 3 × R 2) : R 4 := withHeight ((1 / 3 : ℝ) • collar a.1 ((a.2 0 + 3) / 2)) (a.2 1)

private theorem collar_range {y : R 2} (h : ‖y‖ < 1) : (y 0 + 3) / 2 ∈ Icc (1 : ℝ) 2 := by
  obtain ⟨_, _⟩ := abs_le.1 (norm_le_pi_norm y 0)
  constructor <;> linarith

private theorem profile_unknot {a : R 3 × R 2} (ha : a ∈ tube 1) : profile (unknot a) = a.2 :=
  profile_withHeight (by rw [norm_smul_of_nonneg (by norm_num), norm_collar ha.1 (collar_range ha.2)]; ring)

private def unknotInverse (v : R 4) : R 3 × R 2 := (collarBase ((3 : ℝ) • horizontal v), profile v)

private theorem unknotInverse_spec {v : R 4} (hv : ‖profile v‖ < 1) :
    unknotInverse v ∈ tube 1 ∧ unknot (unknotInverse v) = v := by
  have norm : (profile v 0 + 3) / 2 = ‖(3 : ℝ) • horizontal v‖ := by
    rw [norm_smul_of_nonneg (by norm_num), profile_zero]; ring
  have range := norm ▸ collar_range hv
  refine ⟨⟨norm_collarBase range, hv⟩, ?_⟩
  simp only [unknot, unknotInverse, norm, collar_collarBase range]
  simp [smul_smul, profile]

theorem isPLEmb_unknot : IsPLEmb unknot (tube 1) univ := by
  refine ⟨.of_inverse (g := unknotInverse) (B := {v | ‖profile v‖ < 1})
    (Continuous.continuousOn (by unfold unknot collar; fun_prop))
    (Continuous.continuousOn (by unfold unknotInverse collarBase; fun_prop))
    (fun a ha => by rw [mem_ofPred_eq, profile_unknot ha]; exact ha.2) (fun _ hv => (unknotInverse_spec hv).1)
    (fun a ha => Prod.ext ?_ (profile_unknot ha)) (fun _ hv => (unknotInverse_spec hv).2)
    (.of_isOpen (isOpen_lt (by fun_prop) continuous_const) (subset_univ _)), by semilinear⟩
  simp [unknotInverse, unknot, smul_smul, collarBase_collar ha.1 (collar_range ha.2)]

private theorem mem_core_unknot {v : R 4} : v ∈ core (fun _ : Unit => unknot) ↔ profile v = 0 := by
  refine ⟨fun ⟨_, x, hx, e⟩ => e ▸ profile_unknot (mem_tube_zero hx one_pos), fun h => ?_⟩
  obtain ⟨mem, eq⟩ := unknotInverse_spec (v := v) (by simp [h])
  exact ⟨(), _, mem.1, h ▸ eq⟩

theorem core_unknot : core (fun _ : Unit => unknot) = {v : R 4 | v 3 = 0 ∧ ‖v‖ = 1 / 2} := by
  ext v
  have norm (h : v 3 = 0) : ‖v‖ = ‖horizontal v‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        Fin.lastCases (by simp [h]) (norm_le_pi_norm (horizontal v)) i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm v _)
  simp only [mem_core_unknot, funext_iff, Fin.forall_fin_two, profile, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, mem_ofPred_eq]
  grind

/-- The group of the unknot is infinite cyclic. -/
theorem hasGroup_unknot : HasGroup (fun _ : Unit => unknot) fun _ => ofAdd (1 : ℤ) := by
  refine ⟨⟨1, one_pos, fun _ => isPLEmb_unknot, fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
  rw [show (core fun _ : Unit => unknot)ᶜ = {v | 0 < ‖profile v‖} by ext; simp [mem_core_unknot]]
  have iso := isPiOneIso_profile le_rfl one_pos
  refine ⟨(iso.isMarking_comap.2 winding.isMarking).toMarking, fun _ => ⟨1, one_pos, fun x hx ε pos lt => ?_⟩⟩
  have norm {u : R 2} (hu : ‖u‖ = 1) : ‖ε • u‖ = ε := by rw [norm_smul_of_nonneg pos.le, hu, mul_one]
  have mem {u : R 2} (hu : ‖u‖ = 1) : (x, ε • u) ∈ tube 1 := ⟨hx, (norm hu).trans_lt lt⟩
  have loop : IsMap (fun u => unknot (x, ε • u)) {u | ‖u‖ = 1} {v | 0 < ‖profile v‖} :=
    (isPLEmb_unknot.isMap.comp (.of_continuous (by fun_prop) fun _ => mem)).restrict Subset.rfl fun u hu => by
      rwa [mem_ofPred_eq, Function.comp, profile_unknot (mem hu), norm hu]
  have reads := (induces_comap (winding.comap iso.isMap) loop).reads (reads_circle _)
  exact reads.conj <| ((induces_comap _ iso.isMap).reads reads).isConj <|
    (reads_winding pos).congr fun t => (profile_unknot (mem (norm_circle t))).symm

/-- **A satellite of the unknot** has the same group in `ℝ⁴` as in the tube. -/
theorem isPiOneIso_unknot {C : Set (R 3 × R 2)} (compact : IsCompact C) (sub : C ⊆ tube 1)
    (connected : IsPathConnected (tube 1 \ C)) : IsPiOneIso unknot (tube 1 \ C) (unknot '' C)ᶜ := by
  obtain ⟨b, nonneg, lt, thin⟩ : ∃ b, 0 ≤ b ∧ b < 1 ∧ ∀ a ∈ C, ‖a.2‖ ≤ b := by
    obtain ⟨c, hc, le⟩ := compact.exists_forall_le' (a := 0) (f := fun a => 1 - ‖a.2‖) (by fun_prop)
      fun a ha => sub_pos.2 (sub ha).2
    exact ⟨max 0 (1 - c), le_max_left _ _, max_lt one_pos (by linarith),
      fun a ha => le_max_of_le_right (by linarith [le a ha])⟩
  obtain ⟨r, above, below⟩ := exists_between lt
  have emb := isPLEmb_unknot.1
  have ring := (isShell_between (V := R 2) nonneg above below).isPiOneIso_of_subset
    (isShell_ne_zero (nonneg.trans_lt above)) fun _ h => norm_pos_iff.1 (nonneg.trans_lt h.1)
  have model := ring.comp (.snd (isSimplyConnected_unitSphere (n := 3) le_rfl) ring.isPathConnected_source)
  have placed := emb.isPiOneIso (fun _ h => ⟨h.1, h.2.2⟩) model.isPathConnected_source
  have far {v} (h : b < ‖profile v‖) : v ∉ unknot '' C := by
    rintro ⟨a, ha, rfl⟩
    exact not_le.2 h (profile_unknot (sub ha) ▸ thin a ha)
  have s : IsSplitting (unknot '' C)ᶜ (unknot '' (tube 1 \ C)) {v | b < ‖profile v‖}
      (unknot '' ({x | ‖x‖ = 1} ×ˢ {y | b < ‖y‖ ∧ ‖y‖ < 1})) := by
    refine ⟨compl_eq_univ_sdiff (unknot '' C) ▸ (emb.diff sub).isOpenIn_image,
      .of_isOpen (isOpen_lt (by fun_prop) (by fun_prop)) fun _ => far,
      fun v hv => (lt_or_ge ‖profile v‖ 1).imp (fun h => ?_) lt.trans_le, fun v => ⟨?_, ?_⟩,
        placed.isPathConnected_target⟩
    · obtain ⟨mem, eq⟩ := unknotInverse_spec h
      exact ⟨_, ⟨mem, fun h => hv ⟨_, h, eq⟩⟩, eq⟩
    · rintro ⟨a, ha, rfl⟩
      have mem : a ∈ tube 1 := ⟨ha.1, ha.2.2⟩
      exact ⟨⟨a, ⟨mem, fun h => not_le.2 ha.2.1 (thin a h)⟩, rfl⟩, by
        rw [mem_ofPred_eq, profile_unknot mem]; exact ha.2.1⟩
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ⟨ha.1.1, profile_unknot ha.1 ▸ h, ha.1.2⟩, rfl⟩
  have outside := isPiOneIso_profile nonneg lt
  have inside := emb.isPiOneIso (fun _ h => h.1) connected
  exact (s.isPiOneIso (placed.of_comp_right (.inclusion s.subset_right) (outside.of_comp_left
    ((IsMap.inclusion s.subset_right).comp placed.isMap) (model.congr fun a ha =>
      (profile_unknot ⟨ha.1, ha.2.2⟩).symm)))
    (.inl inside.isPathConnected_target)).comp inside

end FourSphere.TwistSpin
