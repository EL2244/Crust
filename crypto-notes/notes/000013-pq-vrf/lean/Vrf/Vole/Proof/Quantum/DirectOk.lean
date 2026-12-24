import Vrf.Vole.Proof.Quantum.Direct
/-! # The one step meets the premises of planting -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable {κ : Kit R X ζ} {wit : Wit0 R} {who : X.Salt → Option (R.St × Note R X)} {slot : Pt R X → Option X.Salt} {cm : κ.C.D → S.Leaves S.Com}
theorem picked {g s σ r} (h : some (σ, r) ∈ (κ.pick wit g s).support) : wit s = some r.2 ∧ σ = κ.salt g s r.1 := by
  unfold pick at h
  cases e : wit s <;> rw [e] at h
  · cases (PMF.mem_support_pure_iff ..).1 h
  · obtain ⟨_, -, h⟩ := (PMF.mem_support_map_iff ..).1 h; cases h; exact ⟨rfl, rfl⟩
theorem cell {σ} {w : κ.Cell} (h : w ∈ ((κ.direct wit who slot).cell σ).support) : w.1 ∈ κ.drawn.support := by
  obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ha
theorem plant_none {σ} (e : who σ = none) (w u g) : (κ.direct wit who slot).plant σ w u g = (w.2.1, g) := by
  simp only [direct, e, Option.elim_none]
theorem plant_some {σ s r} (e : who σ = some (s, r)) (w u g) : (κ.direct wit who slot).plant σ w u g = ((κ.inner σ s r w u g).1,
    Late.fill (planOv (κ.d (κ.last σ s r (κ.inner σ s r w u g))) w.1.1) (κ.inner σ s r w u g).2) := by
  simp only [direct, e, Option.elim_some]
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε) (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (af : κ.H.After κ.F κ.A ε)
  (lb : κ.H.Labels ε) (ru : κ.Runs slot cm) (hv : Valid wit) (h0 : 0 ≤ ε)
  (hwho : ∀ g s σ r, some (σ, r) ∈ (κ.pick wit g s).support → who σ = some (s, r))
  (hwit : ∀ σ s r, who σ = some (s, r) → wit s = some r.2)
include ok
include hS in
theorem direct_law (σ) (φ : κ.Coin × Tab X R → ℝ≥0∞) : mean (((κ.direct wit who slot).cell σ).bind fun w => ((κ.direct wit who slot).rest σ).bind fun u =>
    (pi Pt.law).map ((κ.direct wit who slot).plant σ w u)) φ = mean (((κ.direct wit who slot).coins σ).bind fun x => (pi Pt.law).map (x, ·)) φ := by
  simp only [direct, mean_bind, mean_map, mean_drawn]
  rcases who σ with _ | ⟨s, r⟩
  · simp only [Option.elim_none, mean_const, mean_cell]
    exact (congrArg (mean (unif (Plan X))) (funext fun P => by cases κ.found P <;> simp)).trans (mean_const _ _)
  · simp only [Option.elim_some]
    refine (congrArg (mean (unif (Plan X))) (funext fun P => inner_law ok hS σ s r P fun y => φ (y.1, Late.fill (planOv (κ.d (κ.last σ s r y)) P) y.2))).trans ?_
    rw [mean_comm]
    refine congrArg _ (funext fun k => ?_)
    rw [mean_comm, law_plan (ν := Pt.law) (fun z n => rfl) (fun g => κ.d (κ.last σ s r (k, g))) (fun g g' h => congrArg (κ.d ·.1)
      (front_congr ok (fun z n => h z ?_) ..).1) fun g => φ (k, g)]
    rcases n with n | n | n
    · cases z <;> first | exact id | exact n.elim
    · cases z <;> first | exact id | exact n.elim
    · have := κ.chain.sub _ _ n; cases z <;> first | exact id | exact this.elim
include ru in
theorem direct_reads (σ w u g g') (h : (κ.direct wit who slot).Near σ g g') : ((κ.direct wit who slot).plant σ w u g).1 = ((κ.direct wit who slot).plant σ w u g').1 ∧
    (κ.direct wit who slot).Near σ ((κ.direct wit who slot).plant σ w u g).2 ((κ.direct wit who slot).plant σ w u g').2 := by
  rcases e : who σ with _ | ⟨s, r⟩
  · rw [plant_none e, plant_none e]; exact ⟨rfl, h⟩
  · obtain ⟨a, b⟩ := inner_near ok (fun z n => h z (.inl (ru.own σ z n))) s r w u
    rw [plant_some e, plant_some e]
    generalize κ.inner σ s r w u g = y at *
    generalize κ.inner σ s r w u g' = y' at *
    have : κ.last σ s r y = κ.last σ s r y' := by
      rw [last, last, a, (front_congr ok (fun z n => b z (h z (.inl (ru.own σ z n)))) ..).1]
    rw [this]
    generalize planOv _ _ = A
    exact ⟨a, fun z n => fill_congr (b z (h z n))⟩
include ru in
theorem direct_writes (σ w u g z) (h : slot z ≠ some σ) : ((κ.direct wit who slot).plant σ w u g).2 z = g z := by
  simp only [direct]
  rcases who σ with _ | ⟨s, r⟩
  · rfl
  · refine (fill_none (by_contra fun e => h ?_)).trans (inner_off ok (fun n => h (ru.own σ z (n.imp_right .inl))) ..)
    obtain ⟨i, rfl | rfl⟩ := planOv_ne e
    exacts [(ru.last σ _ i (last_I ok ..)).1, (ru.last σ _ i (last_I ok ..)).2]
include hS hR hv hwho in
theorem direct_agree (g s σ r) (hp : some (σ, r) ∈ (κ.pick wit g s).support) (w) (hw : w ∈ ((κ.direct wit who slot).cell σ).support) (u) (ns : ¬ (κ.direct wit who slot).stuck w) :
    (κ.direct wit who slot).left σ r s ((κ.direct wit who slot).plant σ w u g).1 ((κ.direct wit who slot).plant σ w u g).2 =
      ((κ.direct wit who slot).both σ r s w g).map fun y => (y.1, y.2.1) := by
  obtain ⟨⟨P, _ | ⟨i, c, y⟩⟩, b⟩ := w
  · exact (ns rfl).elim
  have hm := cell hw
  have l := inner_last ok hS hR (σ := σ) (b := b) (u := u) (g := g) hv (picked hp).1 hm
  simp only [direct, hwho g s σ r hp, Option.elim_some, PMF.pure_map, l]
  refine congrArg (fun a => PMF.pure (a, (fun _ => none : Ov X R))) (agree ok hS hR (hv s _ (picked hp).1).1 (hv s _ (picked hp).1).2
    (mem_drawn hm).1 (mem_drawn hm).2 rfl (fun z n => ?_) (fun z n => ?_) (fun z n => ?_) fun j => by simp [Late.fill, planOv, kept])
  · exact (fill_none (plan_none (by cases z <;> first | exact id | exact n.elim))).trans
      (fill_congr (fill_none (lack_none (by cases z <;> first | exact id | exact n.elim))))
  · exact (fill_none (plan_none (by cases z <;> first | exact id | exact n.elim))).trans
      (fill_none (hid_none ok (by cases z <;> first | exact id | exact n.elim)))
  · have := κ.chain.sub _ _ n
    exact (fill_none (plan_none (by cases z <;> first | exact id | exact this.elim))).trans (inner_off ok
      (chain_off this σ) s r ((P, some (i, c, y)), b) u)
include af ru in
theorem direct_own (σ r s w g y) (hy : y ∈ ((κ.direct wit who slot).both σ r s w g).support) (z) : (slot z = none → y.2.1 z = y.2.2 z) ∧
    ∀ k', slot z = some k' → k' ≠ σ → y.2.1 z = none ∧ y.2.2 z = none := by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  have key (n : slot z ≠ some σ) (a) : writes (κ.kept g σ s r w a) r.2.1 z = none := by_contra fun e => n (by
    rcases writes_ne af e with ⟨i, rfl | rfl⟩ | e
    exacts [(ru.last σ _ i (mk_I ..)).1, (ru.last σ _ i (mk_I ..)).2, ru.own σ z (e.imp_right .inl)])
  cases w.1.2 with
  | none => exact ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | some a =>
    exact ⟨fun e => (key (by erw [e]; nofun) a).symm, fun k e n => ⟨rfl, key (by erw [e]; exact fun h => n (Option.some.inj h)) a⟩⟩
include hS hR lb ru hv h0 hwit in
theorem direct_before (σ g z) : mean ((κ.direct wit who slot).cell σ) (fun w => mean ((κ.direct wit who slot).rest σ) fun u =>
    ind (((κ.direct wit who slot).plant σ w u g).2 z ≠ g z)) ≤ .ofReal (max ε (1 / card S.Com ^ S.τ) + κ.F.stuck) := by
  have s0 : 0 ≤ κ.F.stuck := ENNReal.toReal_nonneg
  simp only [direct, mean_bind, mean_map]
  rcases e : who σ with _ | ⟨s, r⟩
  · simp
  have one (a) (ha : a ∈ κ.drawn.support) : (mean (unif _) fun b => mean κ.H.rest fun u => ind (Late.fill (planOv (κ.d (κ.last σ s r
      (κ.inner σ s r (a, b) u g))) a.1) (κ.inner σ s r (a, b) u g).2 z ≠ g z)) ≤ ind (a.2 = none) + a.2.elim 0 fun y =>
      mean κ.H.rest fun u => mean (unif _) fun d => mean (unif _) fun l =>
        ind (Hit (κ.mk' g (s, r.2.2) r.1 σ a.1 y.1 y.2.1 (κ.H.opens (r.2.1 ∘ .inl) y.2.1 y.2.2) d l) r.2.1 y.2.2 u z) := by
    obtain ⟨P, _ | ⟨i, c, y⟩⟩ := a
    · exact (mean_le_one _ fun _ => mean_ind_le_one ..).trans (by simp)
    · simp only [inner_last ok hS hR hv (hwit _ _ _ e) ha, Option.elim_some]
      rw [mean_comm]
      refine le_add_left (mean_mono _ fun u _ => ?_)
      rw [mean_cell]
      refine mean_le _ fun k _ => mean_mono _ fun d _ => mean_mono _ fun l _ => ind_mono fun n => by_contra fun c => n ?_
      simp only [Hit, not_or, not_exists, not_not] at c
      exact (fill_none c.2.2).trans ((fill_none (c.1 _)).trans (fill_none c.2.1))
  refine (mean_mono _ one).trans ?_
  rw [mean_add, stuck_eq, add_comm, ENNReal.ofReal_add (le_max_of_le_left h0) s0, mean_drawn]
  refine add_le_add (mean_le _ fun P _ => ?_) le_rfl
  rcases f : κ.found P with _ | ⟨i, c⟩
  · exact zero_le
  · exact hit_share ok lb ru (found_ok f).2 ..
include hS hR af lb ru hv h0 hwho hwit in
theorem direct_ok : (κ.direct wit who slot).Ok (pi Pt.law) (fun _ => True) (max ε (1 / card S.Com ^ S.τ) + κ.F.stuck) := by
  have s0 : 0 ≤ κ.F.stuck := ENNReal.toReal_nonneg
  refine ⟨fun σ => ext_mean (direct_law ok hS σ), fun g g' h => pick_congr (fun z n => h z (ru.salt z n)) wit, direct_reads ok ru,
    direct_writes ok ru, fun σ r s k g g' h => ?_, fun g s σ r hp w hw u _ => direct_agree ok hS hR hv hwho g s σ r hp w hw u,
    direct_own ok af ru, fun σ g z _ _ => direct_before ok hS hR lb ru hv h0 hwit σ g z, fun g s σ r hp w hw ns _ y hy z hz => ?_⟩
  · have i := (front_congr ok (g := g) (g' := g) (σ := σ) (fun _ _ => rfl) (s, r.2.2) r.2.1 k).2
    exact congrArg (fun a => PMF.pure (a, (fun _ => none : Ov X R))) (rest_congr ok (fun z n => h z (.inl (ru.own σ z n)))
      (fun j => ⟨h _ (.inl (ru.last σ _ j i).1), h _ (.inl (ru.last σ _ j i).2)⟩) _)
  · obtain ⟨⟨P, _ | ⟨i, c, y'⟩⟩, b⟩ := w
    · exact (ns rfl).elim
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    have hm := cell hw
    simp only [direct, hwho g s σ r hp, Option.elim_some, inner_last ok hS hR hv (picked hp).1 hm]
    refine (after_share ok af (m := κ.kept g σ s r ((P, some (i, c, y')), b) (i, c, y')) (mem_drawn hm).2 rfl
      (found_ok (mem_drawn hm).1).2 z).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [le_max_left ε (1 / card S.Com ^ S.τ)]
end Kit
end Vrf.Vole
