import Vrf.Vole.Proof.Quantum.Slot
/-! # One step, where the salt names the statement and the transcript runs -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable (κ : Kit R X ζ)
/-- The plan, with the counter, the challenge and the shown part of the paths if it has one. -/
abbrev Drawn := Plan X × Option (Fin κ.C.counters × S.Chal × κ.H.Y)
def found (P : Plan X) : Option (Fin κ.C.counters × S.Chal) := κ.F.found P
def drawn : PMF κ.Drawn := (unif (Plan X)).bind fun P =>
  (κ.found P).elim (.pure (P, none)) fun y => (κ.H.shown y.2).map fun a => (P, some (y.1, y.2, a))
variable {κ}
theorem mem_drawn {P i c y} (h : (P, some (i, c, y)) ∈ κ.drawn.support) : κ.F.found P = some (i, c) ∧ y ∈ (κ.H.shown c).support := by
  obtain ⟨P', -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rcases e : κ.found P' with _ | ⟨i', c'⟩ <;> rw [e] at h
  · cases (PMF.mem_support_pure_iff ..).1 h
  · obtain ⟨a, ha, h⟩ := (PMF.mem_support_map_iff ..).1 h
    cases h; exact ⟨e, ha⟩
theorem mean_drawn (φ : κ.Drawn → ℝ≥0∞) : mean κ.drawn φ = mean (unif (Plan X)) fun P =>
    (κ.found P).elim (φ (P, none)) fun y => mean (κ.H.shown y.2) fun a => φ (P, some (y.1, y.2, a)) := by
  rw [drawn, mean_bind]
  refine congrArg _ (funext fun P => ?_)
  cases κ.found P <;> simp [mean_map]
theorem keepLaw_eq (g x sent σ) : κ.keepLaw g x sent σ = (unif (Plan X)).bind fun P => (κ.found P).elim (.pure none) fun y =>
    (κ.H.opening y.2).bind fun o => (unif S.Draws).bind fun d => (unif S.Left).map fun left =>
      some (κ.mk' g x sent σ P y.1 y.2 o d left) := rfl
theorem mean_cell (φ : κ.Coin × S.Draws × S.Left → ℝ≥0∞) : mean (unif _) φ =
    mean (unif _) fun k => mean (unif _) fun d => mean (unif _) fun l => φ (k, d, l) := by
  rw [mean_unif_prod]; exact congrArg _ (funext fun k => mean_unif_prod _)
theorem stuck_eq : mean κ.drawn (fun a => ind (a.2 = none)) = .ofReal κ.F.stuck := by
  rw [Faker.stuck, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_drawn]
  show _ = mean (unif (Plan X)) fun P => ind (κ.found P = none)
  refine congrArg _ (funext fun P => ?_)
  cases κ.found P <;> simp
variable (κ) (wit : Wit0 R) (who : X.Salt → Option (R.St × Note R X))
abbrev Cell := κ.Drawn × κ.Coin × S.Draws × S.Left
def kept (g : Tab X R) (σ : X.Salt) (s : R.St) (r : Note R X) (w : κ.Cell) (a : Fin κ.C.counters × S.Chal × κ.H.Y) : κ.Kept :=
  κ.mk' g (s, r.2.2) r.1 σ w.1.1 a.1 a.2.1 (κ.H.opens (r.2.1 ∘ .inl) a.2.1 a.2.2) w.2.2.1 w.2.2.2
/-- The coins, and the table before the answers to the counters are written. -/
def inner (σ : X.Salt) (s : R.St) (r : Note R X) (w : κ.Cell) (u : κ.H.U) (g : Tab X R) : κ.Coin × Tab X R :=
  w.1.2.elim (w.2.1, g) fun a => let m := κ.kept g σ s r w a
    ((κ.H.shift (r.2.1 ∘ .inl) a.2.1 (κ.H.base a.2.1 a.2.2 u), (m.unseen r.2.1).2.1),
      Late.fill (κ.H.hid σ a.2.1 a.2.2 u (m.unseen r.2.1).1) (Late.fill (lack m r.2.1) g))
def last (σ : X.Salt) (s : R.St) (r : Note R X) (y : κ.Coin × Tab X R) : κ.C.D := (val y.2 (κ.front (s, r.2.2) r.2.1 σ y.1)).1
@[reducible] def direct (slot : Pt R X → Option X.Salt) : Slots (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt where
  N := Note R X
  X := κ.Coin
  W := κ.Cell
  U := κ.H.U
  slot := slot
  pick := κ.pick wit
  coins _ := unif _
  cell _ := κ.drawn.bind fun a => (unif _).map (a, ·)
  rest _ := κ.H.rest
  plant σ w u g := (who σ).elim (w.2.1, g) fun x => let y := κ.inner σ x.1 x.2 w u g
    (y.1, Late.fill (planOv (κ.d (κ.last σ x.1 x.2 y)) w.1.1) y.2)
  stuck w := w.1.2 = none
  left σ r s k g := .pure (val g (κ.rest (s, r.2.2) r.2.1 r.1 σ k), fun _ => none)
  both σ r s w g := .pure (w.1.2.elim (none, fun _ => none, fun _ => none) fun a => let m := κ.kept g σ s r w a
    (some m.proof, fun _ => none, writes m r.2.1))
variable {κ wit who} {slot : Pt R X → Option X.Salt} {cm : κ.C.D → S.Leaves S.Com} [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
omit [Fintype (Pt R X)] in
theorem direct_left : (κ.direct wit who slot).serveL = κ.fresh wit := by
  funext g s
  simp only [Slots.serveL, direct, fresh, serving, PMF.pure_map]; rfl
include ok
theorem direct_right : (κ.direct wit who slot).serveR = κ.simulated wit := by
  funext g s
  refine ext_mean fun φ => ?_
  simp only [Slots.serveR, direct, simulated, serving, mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | ⟨σ, r⟩
  · rfl
  · simp only [Option.elim_some, mean_bind, mean_map, mean_pure, keepLaw_eq, mean_drawn]
    refine congrArg _ (funext fun P => ?_)
    rcases κ.found P with _ | ⟨i, c⟩
    · simp [outOf]
    · simp only [Option.elim_some, mean_bind, mean_map, ← ok.opening (r.2.1 ∘ .inl) c, mean_cell]
      simp [outOf, kept]
omit ok [Fintype (Pt R X)] in
theorem inner_some (σ s r P a b u g) : κ.inner σ s r ((P, some a), b) u g = (fun m : κ.Kept =>
    ((κ.H.shift (r.2.1 ∘ .inl) a.2.1 (κ.H.base a.2.1 a.2.2 u), (m.unseen r.2.1).2.1),
      Late.fill (κ.H.hid σ a.2.1 a.2.2 u (m.unseen r.2.1).1) (Late.fill (lack m r.2.1) g))) (κ.kept g σ s r ((P, some a), b) a) := rfl
omit ok [Fintype (Pt R X)] in
theorem inner_none (σ s r P b u g) : κ.inner σ s r ((P, none), b) u g = (b.1, g) := rfl
theorem inner_near {σ g g'} (h : ∀ z, κ.Mine σ z → g z = g' z) (s r w u) : (κ.inner σ s r w u g).1 = (κ.inner σ s r w u g').1 ∧
    ∀ z, g z = g' z → (κ.inner σ s r w u g).2 z = (κ.inner σ s r w u g').2 z := by
  obtain ⟨⟨P, _ | a⟩, b⟩ := w
  · rw [inner_none, inner_none]; exact ⟨rfl, fun _ => id⟩
  · have e : κ.kept g σ s r ((P, some a), b) a = κ.kept g' σ s r ((P, some a), b) a := mk_congr ok h ..
    rw [inner_some, inner_some, e]
    clear e
    generalize κ.kept g' σ s r ((P, some a), b) a = m
    exact ⟨rfl, fun z e => fill_congr (fill_congr e)⟩
omit ok [Fintype (Pt R X)] in
theorem chain_off {z : Pt R X} (h : z.isChain) (σ) : ¬ (z.isTree σ ∨ z.isLabel σ) := by
  cases z <;> first | exact h.elim | exact fun n => n.elim id id
theorem inner_off {σ g z} (h : ¬ (z.isTree σ ∨ z.isLabel σ)) (s r w u) : (κ.inner σ s r w u g).2 z = g z := by
  unfold inner
  cases w.1.2 with
  | none => rfl
  | some a => exact (fill_none (hid_none ok fun n => h (.inl n))).trans (fill_none (lack_none fun n => h (.inr n)))
theorem last_I (σ s r y) : κ.I σ (κ.last σ s r y) := (front_congr ok (g' := y.2) (fun _ _ => rfl) ..).2
/-- The point lies among the entries of a proof. -/
def Hit (m : κ.Kept) (w : Bits S.Wit) (y : κ.H.Y) (u : κ.H.U) (z : Pt R X) : Prop :=
  (∃ t, κ.H.hid m.σ m.c y u t z ≠ none) ∨ lack m w z ≠ none ∨ planOv (κ.d m.v.h) m.plan z ≠ none
theorem hit_share (lb : κ.H.Labels ε) (ru : κ.Runs slot cm) {c} (sh : κ.H.short c) (g x sent σ P i w z) :
    (mean (κ.H.shown c) fun y => mean κ.H.rest fun u => mean (unif _) fun d => mean (unif _) fun l =>
      ind (Hit (κ.mk' g x sent σ P i c (κ.H.opens (w ∘ .inl) c y) d l) w y u z)) ≤ .ofReal (max ε (1 / card S.Com ^ S.τ)) := by
  have coms (C : S.Leaves S.Com) (h : ∀ y u d l, let m := κ.mk' g x sent σ P i c (κ.H.opens (w ∘ .inl) c y) d l
      Hit m w y u z → (fun i j => (m.v.t i j).1) = C) : (mean (κ.H.shown c) fun y => mean κ.H.rest fun u => mean (unif _) fun d =>
      mean (unif _) fun l => ind (Hit (κ.mk' g x sent σ P i c (κ.H.opens (w ∘ .inl) c y) d l) w y u z)) ≤
      .ofReal (max ε (1 / card S.Com ^ S.τ)) :=
    mean_le _ fun y _ => mean_le _ fun u _ => (mean_mono _ fun d _ => mean_le _ fun l _ => ind_mono (h y u d l)).trans
      ((hidden_share ..).trans (ENNReal.ofReal_le_ofReal (le_max_right ..)))
  have le := ENNReal.ofReal_le_ofReal (le_max_left ε (1 / card S.Com ^ S.τ))
  by_cases a : z.isTree σ
  · refine le_trans (mean_mono _ fun y _ => mean_mono _ fun u _ => mean_le _ fun d _ => mean_le _ fun l _ => ind_mono fun h => ?_)
      ((ok.before σ c z sh).trans le)
    exact h.elim id fun h => (h.elim (· (lack_none (by cases z <;> first | exact id | exact a.elim)))
      (· (plan_none (by cases z <;> first | exact id | exact a.elim)))).elim
  have rest {m : κ.Kept} {y u} (e : m.σ = σ) (h : Hit m w y u z) := h.resolve_left fun ⟨_, h⟩ => h (hid_none ok (e ▸ a))
  by_cases b : z.isLast
  · obtain ⟨D, hD⟩ : ∃ D, ∀ h i, z = .grind h i ∨ z = .delta h i → h = D := by
      cases z <;> first | exact b.elim | exact ⟨_, fun h i e => by rcases e with e | e <;> cases e <;> rfl⟩
    haveI : Nonempty κ.C.D := ⟨(κ.mk' g x sent σ P i c (κ.H.opens (w ∘ .inl) c
      (κ.H.shown c).support_nonempty.some) (Classical.arbitrary _) (Classical.arbitrary _)).v.h⟩
    refine coms (cm (invFun κ.d D)) fun y u d l h => ?_
    obtain ⟨j, e⟩ := planOv_ne ((rest rfl h).resolve_left (· (lack_none (by cases z <;> first | exact id | exact b.elim))))
    rw [← hD _ _ e, leftInverse_invFun ru.inj]
    exact (ru.look ..).symm
  have lab {m : κ.Kept} {y u} (e : m.σ = σ) (h : Hit m w y u z) := labOv_ne ((rest e h).resolve_right (· (plan_none b)))
  cases z with
  | label σ' t k l =>
    rcases lb with inj | lb
    · refine coms (invFun X.tag t) fun y u d l h => ?_
      obtain ⟨k', e⟩ := lab rfl h
      injection e with _ e
      rw [e, leftInverse_invFun inj]
    · refine le_trans (mean_mono _ fun y hy => mean_le _ fun u _ => mean_le _ fun d _ => mean_le _ fun left _ => ind_mono fun h => ?_)
        ((lb σ (w ∘ .inl) c g k (l + S.cut w) sh).trans le)
      obtain ⟨k', e⟩ := lab rfl h
      injection e with _ _ e1 e2
      obtain ⟨_, _, _, v⟩ := Ops.looks (O := κ.O) g x σ c (κ.seeds g σ c (κ.H.opens (w ∘ .inl) c y)) d
      refine ⟨_, regrows ok sh (by rw [← ok.opening (w ∘ .inl)]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩) g σ, _, _,
        (congrFun v.lab k).symm.trans ?_⟩
      rw [e2, ← e1, add_cancel2]; rfl
  | _ =>
    refine le_trans (mean_le _ fun y _ => mean_le _ fun u _ => mean_le _ fun d _ => mean_le _ fun l _ => (ind_neg fun h => ?_).le) zero_le
    obtain ⟨_, e⟩ := lab rfl h; cases e
variable (hS : S.Exact) (hR : R.Graded (S.dm + 1))
include hS
theorem inner_law (σ s r P) (φ : κ.Coin × Tab X R → ℝ≥0∞) : ((κ.found P).elim
      (mean (unif _) fun b => mean κ.H.rest fun u => mean (pi Pt.law) fun g => φ (κ.inner σ s r ((P, none), b) u g)) fun y =>
      mean (κ.H.shown y.2) fun a => mean (unif _) fun b => mean κ.H.rest fun u => mean (pi Pt.law) fun g =>
        φ (κ.inner σ s r ((P, some (y.1, y.2, a)), b) u g)) = mean (unif _) fun k => mean (pi Pt.law) fun g => φ (k, g) := by
  rcases e : κ.found P with _ | ⟨i, c⟩
  · simp only [Option.elim_none, inner, mean_const]
    rw [mean_cell]; simp only [mean_const]
  · rw [← law_all ok hS (s, r.2.2) r.2.1 r.1 σ P i c (found_ok e).2 fun k g => φ (k, g), Option.elim_some]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun u => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun g => ?_)
    rw [mean_cell]
    simp only [inner, Option.elim_some, kept]
    exact mean_const _ _
include hR
theorem inner_last {σ s r P i c y b u g} (hv : Valid wit) (hw : wit s = some r.2) (hm : (P, some (i, c, y)) ∈ κ.drawn.support) :
    κ.last σ s r (κ.inner σ s r ((P, some (i, c, y)), b) u g) = (κ.kept g σ s r ((P, some (i, c, y)), b) (i, c, y)).v.h :=
  (agree_front ok hS hR (hv s _ hw).1 (hv s _ hw).2 (mem_drawn hm).1 (mem_drawn hm).2 rfl
    (fun z n => fill_congr (fill_none (lack_none (by cases z <;> first | exact id | exact n.elim))))
    (fun z n => fill_none (hid_none ok (by cases z <;> first | exact id | exact n.elim)))
    fun z n => inner_off ok (chain_off (κ.chain.sub _ _ n) σ) s r
      ((P, some (i, c, y)), b) u).1
end Kit
end Vrf.Vole
