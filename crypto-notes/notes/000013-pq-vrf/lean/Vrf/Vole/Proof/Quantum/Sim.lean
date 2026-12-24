import Vrf.Vole.Proof.Quantum.Bridge
/-! # The simulator as a desk, until two requests share a salt -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G α : Type} {RG : G → Type}
/-- The salt of a point that may be hidden. -/
def Pt.under : Pt R X → Option X.Salt | .node σ .. | .leaf σ .. | .label σ .. | .coins _ σ _ => some σ | _ => none
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable (κ : Kit R X ζ)
abbrev tells := hashedTells κ.F κ.A
abbrev Kept := κ.O.Kept κ.F
/-- The simulator's draws after the salt. -/
def keepLaw (g : Tab X R) (x : R.St × R.Say) (sent : X.Sent) (σ : X.Salt) : PMF (Option κ.Kept) :=
  (unif (Plan X)).bind fun P => (κ.F.found P).elim (.pure none) fun y => (κ.H.opening y.2).bind fun o =>
    (unif S.Draws).bind fun d => (unif S.Left).map fun left => some (κ.mk' g x sent σ P y.1 y.2 o d left)
variable {κ}
def writes (m : κ.Kept) (w : Bits S.Wit) : Ov X R := (planOv (κ.d m.v.h) m.plan).or (told κ.tells m w)
def outOf (σ : X.Salt) (w : Bits S.Wit) (m : Option κ.Kept) : κ.Out' :=
  ⟨m.map (·.proof), some σ, m.elim (fun _ => none) (writes · w), m = none⟩
variable (κ) in
def simulated (wit : Wit0 R) := κ.serving wit fun g s σ r => (κ.keepLaw g (s, r.2.2) r.1 σ).map (outOf σ r.2.1)
theorem install_eq (P h z) : κ.F.install P h z = planOv (κ.d h) P z := by cases z <;> rfl
theorem fixed_nonce (g : Tab X R) : fixed g κ.O.nonce = κ.nonce := by
  unfold nonce; simp only [O, hashed]; cases κ.co <;> first | rfl | exact PMF.bind_pure _
theorem guess_salt {ε} (af : κ.H.After κ.F κ.A ε) {m : κ.Kept} {z δ} (h : κ.tells.guess m z = some δ) : z.isTree m.σ ∨ z.isLabel m.σ := by
  by_contra n
  have := af.own m z fun t => n (.inl t)
  cases z with
  | label σ t k l => exact n (.inr (Option.ite_none_right_eq_some.1 h).1.1)
  | _ => exact Option.some_ne_none _ (h.symm.trans this)
theorem under_of {z : Pt R X} {σ} (h : z.isTree σ ∨ z.isLabel σ) : z.under = some σ := by
  rcases h with h | h <;> cases z <;> first | exact congrArg some h | exact h.elim
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
theorem regrows {c} (sh : κ.H.short c) {o} (ho : o ∈ (κ.H.opening c).support) (g σ) :
    val g (κ.T.regrow σ c o) = some (κ.seeds g σ c o) := by
  rw [← ok.opening 0 c] at ho
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  obtain ⟨u, -⟩ := κ.H.rest.support_nonempty
  obtain ⟨-, ⟨s, hs, -⟩, -⟩ := ok.opened σ 0 c y hy u (Late.fill (κ.H.nodes σ c y u) g) sh fun z v e => by rw [Late.fill, e]; rfl
  rw [ok.unread σ 0 c y hy u g sh] at hs
  rw [seeds, show val g _ = some s from hs]; rfl
theorem fixed_keep (g : Tab X R) (x) : fixed g (κ.O.keep κ.F x) = κ.nonce.bind fun r => κ.keepLaw g x r (κ.salt g x.1 r) := by
  rw [Ops.keep, fixed_bind, fixed_nonce]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_bind_val _ (κ.plainO.salt _ _), fixed_bind, Math.fixed_sample]
  refine congrArg _ (funext fun P => ?_)
  rcases e : κ.F.found P with _ | ⟨i, c⟩
  · rfl
  · simp only [fixed_bind, Math.fixed_sample, Option.elim_some]
    refine bind_congr_support _ fun o ho => congrArg _ (funext fun d => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun left => ?_)
    erw [fixed_eq_val _ (ok.regrow ..).1, PMF.pure_bind, regrows ok (found_ok e).2 ho]
    exact fixed_bind_val _ (noDraw_look ..) _
omit ok
/-- The state of the desk with what the simulator kept. -/
abbrev Rich (κ : Kit R X ζ) := List (R.St × Option (X.Salt × Bits S.Wit × Option κ.Kept))
def entry (a : Option (X.Salt × Bits S.Wit × Option κ.Kept)) : κ.Out' :=
  a.elim ⟨none, none, fun _ => none, False⟩ fun a => outOf a.1 a.2.1 a.2.2
def book (l : κ.Rich) : Book (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt := l.map fun y => (y.1, entry y.2)
def sims (l : κ.Rich) : List (R.St × Option κ.Kept) := l.filterMap fun y => y.2.map fun a => (y.1, a.2.2)
def Sound (wit : Wit0 R) (l : κ.Rich) : Prop := ∀ y ∈ l, (y.2 = none → wit y.1 = none) ∧
  ∀ a ∈ y.2, (∃ t, wit y.1 = some (a.2.1, t)) ∧ ∀ m ∈ a.2.2, m.x.1 = y.1 ∧ m.σ = a.1
omit [Fintype (Pt R X)] in
theorem query_view (af : ∀ {m : κ.Kept} {z δ}, κ.tells.guess m z = some δ → z.under = some m.σ) {wit : Wit0 R} {t : (c : Probe G (Pt R X) R.St (Bits S.Label)) → c.Reply R RG Pt.Ans}
    {g : Tab X R} (h1 : ∀ z, t (.hash z) = g z) (h2 : ∀ s δ, t (.test s δ) = (wit s).bind fun x => if S.cut x.1 = δ then some x.1 else none)
    {l : κ.Rich} (hl : Sound wit l) (nd : ((book l).filterMap (·.2.key)).Nodup) (z) :
    val t (κ.tells.query (sims l) z) = view (book l) g z := by
  by_cases last : z.isLast
  · have ng (m : κ.Kept) : κ.tells.guess m z = none := Option.eq_none_iff_forall_ne_some.2 fun δ h => by
      have := af h
      cases z <;> first | exact last | cases this
    have e : ((sims l).findSome? fun y => y.2.bind fun m => κ.F.install m.plan m.v.h z) = (book l).findSome? (·.2.writes z) := by
      clear hl nd
      induction l with
      | nil => rfl
      | cons y l ih =>
        rcases y with ⟨s, _ | ⟨σ, w, _ | m⟩⟩
        · exact ih
        · exact ih
        · have : writes m w z = κ.F.install m.plan m.v.h z := by rw [install_eq]; simp [writes, Ov.or, told, ng]
          simp only [sims, book, List.map_cons, List.filterMap_cons, Option.map_some, List.findSome?_cons] at ih ⊢
          rw [ih, show (entry (some (σ, w, some m))).writes z = _ from this]; rfl
    rw [Ops.Tells.query, view, e]
    cases (book l).findSome? (·.2.writes z) with
    | some v => rfl
    | none =>
      simp only [ng, Option.map_none, Option.bind_fun_none]
      rw [show ((sims l).findSome? fun _ => (none : Option (κ.Kept × Bits S.Label))) = none from List.findSome?_eq_none_iff.2 fun _ _ => rfl]
      exact h1 z
  · have np (h P) : planOv h P z = none := by cases z <;> first | rfl | exact (last trivial).elim
    rw [Ops.Tells.query, show ((sims l).findSome? fun y => y.2.bind fun m => κ.F.install m.plan m.v.h z) = none from
      List.findSome?_eq_none_iff.2 fun y _ => by cases y.2 <;> first | rfl | exact (install_eq ..).trans (np ..)]
    have wr (m : κ.Kept) (w σ) : (entry (some (σ, w, some m))).writes z = told κ.tells m w z := by
      show (planOv _ _ z).or _ = _
      rw [np]; rfl
    induction l with
    | nil => exact h1 z
    | cons y l ih =>
      have hy := hl y List.mem_cons_self
      have hl' : Sound wit l := fun y h => hl y (List.mem_cons_of_mem _ h)
      rcases y with ⟨s, _ | ⟨σ, w, _ | m⟩⟩
      · exact ih hl' nd
      · exact ih hl' (List.nodup_cons.1 nd).2
      · obtain ⟨⟨τ, hw⟩, hm⟩ := hy.2 _ rfl
        obtain ⟨rfl, rfl⟩ := hm m rfl
        have nd' := List.nodup_cons.1 nd
        cases e : κ.tells.guess m z with
        | none =>
          have := ih hl' nd'.2
          simp only [sims, book, view, List.map_cons, List.filterMap_cons, Option.map_some, List.findSome?_cons, wr, told, e,
            Option.bind_some, Option.map_none, Option.bind_none] at this ⊢
          exact this
        | some δ =>
          have rest : (book l).findSome? (·.2.writes z) = none := List.findSome?_eq_none_iff.2 fun y hy => by
            obtain ⟨⟨s', a⟩, ha, rfl⟩ := List.mem_map.1 hy
            rcases a with _ | ⟨σ', w', _ | m'⟩
            · rfl
            · rfl
            · have : κ.tells.guess m' z = none := Option.eq_none_iff_forall_ne_some.2 fun δ' h => nd'.1 (List.mem_filterMap.2
                ⟨_, hy, congrArg some ((((hl' _ ha).2 _ rfl).2 m' rfl).2.symm.trans (Option.some.inj ((af h).symm.trans (af e))))⟩)
              rw [wr, told, this]; rfl
          have a : view (book (⟨m.x.1, some (m.σ, w, some m)⟩ :: l)) g z = (told κ.tells m w z).getD (g z) := by
            rw [view, book, List.map_cons, List.findSome?_cons]
            erw [rest]
            simp only [wr]
            cases told κ.tells m w z <;> rfl
          rw [a]
          simp only [sims, List.filterMap_cons, Option.map_some, List.findSome?_cons, Option.bind_some, e, val_bind, val_call, h2, hw, told]
          split
          · rw [Option.bind_some]
            cases κ.tells.tell m w z
            · exact h1 z
            · rfl
          · exact h1 z
variable (κ) in
def rich (once : Prop) (side : Table RG) (wit : Wit0 R) (g : Tab X R) : (c : Ask G (Pt R X) R.St Unit) → κ.Rich →
    PMF (c.Reply RG Pt.Ans (Proof κ.O) × κ.Rich)
  | .other x, l => .pure (side x, l)
  | .hash z, l => .pure (view (book l) g z, l)
  | .prove s _, l => match l.find? fun y => decide (once ∧ y.1 = s) with
    | some y => .pure ((entry y.2).reply, l)
    | none => (wit s).elim (.pure (none, (s, none) :: l)) fun y => κ.nonce.bind fun r =>
      (κ.keepLaw g (s, y.2) r (κ.salt g s r)).map fun m => (m.map (·.proof), (s, some (κ.salt g s r, y.1, m)) :: l)
omit [Fintype (Pt R X)] in
theorem rich_book (once : Prop) (side : Table RG) (wit : Wit0 R) (g) (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) α) (φ) :
    mean (lawWith (κ.rich once side wit g) p []) (fun r => φ (r.1, book r.2)) =
      mean (lawWith (desk side once g (κ.simulated wit g)) p []) φ := by
  refine through book (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x l _ ψ => ?_) p φ [] trivial
  cases x with
  | prove s u =>
    simp only [rich, desk, book, List.find?_map, comp_def]
    cases l.find? fun y => decide (once ∧ y.1 = s) with
    | some y => simp
    | none =>
      simp only [simulated, serving, pick, Option.map_none]
      cases wit s <;> simp [mean_map, entry, outOf]
  | _ => simp [rich, desk]
omit [Fintype (Pt R X)] in
theorem mem_keepLaw {g x r σ} {m : κ.Kept} (h : some m ∈ (κ.keepLaw g x r σ).support) : ∃ P i c o d left,
    κ.F.found P = some (i, c) ∧ o ∈ (κ.H.opening c).support ∧ m = κ.mk' g x r σ P i c o d left := by
  obtain ⟨P, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rcases e : κ.F.found P with _ | ⟨i, c⟩
  · erw [e] at h; cases (PMF.mem_support_pure_iff ..).1 h
  · erw [e] at h
    obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨d, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨left, -, h⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨P, i, c, o, d, left, e, ho, (Option.some.inj h).symm⟩
include ok in
/-- The simulated world at a fixed side table. -/
theorem sim_desk (af : κ.H.After κ.F κ.A ε) (once : Prop) (τ : PMF (Tab X R)) (side : Table RG) (wit : Wits R RG) (hw : wit.Valid)
    (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) :
    let μ := play side once τ (κ.simulated fun s => val side (wit s)) p
    |(mean τ fun g => mean (fixed (Math.join side g) ((κ.tells.simulate once p).via wit.answer)) ind).toReal - won μ| ≤
      lost μ := by
  intro μ
  let w0 : Wit0 R := fun s => val side (wit s)
  let t (g : Tab X R) : (c : Probe G (Pt R X) R.St (Bits S.Label)) → c.Reply R RG Pt.Ans
    | .other x => side x | .hash z => g z | .said s => (w0 s).map (·.2)
    | .test s δ => (w0 s).bind fun x => if S.cut x.1 = δ then some x.1 else none
  have one (g) := until' _ Prop _ _ _ (fun x l => fixed (t g) (κ.tells.host (RG := RG) once x l)) (κ.rich once side w0 g) sims (Sound w0)
    (fun l => Bad (book l)) p (fun r => ind r.1) [] (by simp [Sound]) (fun x l i r hr => ?_) (fun x l i b => ?_) fun _ => ind_le_one _
  · have two (g) : mean (fixed (Math.join side g) ((κ.tells.simulate once p).via wit.answer)) ind =
        mean (lawWith (fun x l => fixed (t g) (κ.tells.host (RG := RG) once x l)) p []) fun r => ind r.1 := by
      rw [Math.fixed_via _ _ (t g) (fun c => by
        cases c <;> first | rfl | exact (fixed_map ..).trans (by rw [fixed_wit side g (hw _).1, PMF.pure_map])), Ops.Tells.simulate,
        fixed_map, mean_map, Late.fixed_serve]
    have three (φ) : mean μ φ = mean τ fun g => mean (lawWith (κ.rich once side w0 g) p []) fun r => φ (r.1, book r.2) := by
      simp only [μ, play, mean_bind, rich_book]; rfl
    simp only [two, won, lost, three]
    refine abs_le_of (mean_ne_top _ fun _ => mean_ind_le_one ..) (mean_ne_top _ fun _ => mean_ind_le_one ..)
      (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_ ?_ <;> rw [← mean_add] <;> refine mean_mono _ fun g _ => ?_
    · refine (one g).2.trans (add_le_add (mean_mono _ fun _ _ => mul_le_of_le_one_right' (ind_le_one _)) le_rfl)
    · refine le_trans ?_ (add_le_add (one g).1 le_rfl)
      rw [← mean_add]
      refine mean_mono _ fun r _ => ?_
      by_cases b : Bad (book r.2) <;> simp [b, ind_le_one, ind_pos, ind_neg]
  · cases x with
    | prove s u =>
      simp only [rich] at hr
      split at hr
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨i, id⟩
      · rcases e : w0 s with _ | y
        · rw [e] at hr
          rw [(PMF.mem_support_pure_iff ..).1 hr]
          exact ⟨List.forall_mem_cons.2 ⟨⟨fun _ => e, nofun⟩, i⟩, fun b => bad_cons.2 (.inl b)⟩
        · rw [e] at hr
          obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
          obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          refine ⟨List.forall_mem_cons.2 ⟨⟨nofun, ?_⟩, i⟩, fun b => bad_cons.2 (.inl b)⟩
          rintro _ ⟨⟩
          refine ⟨⟨_, e⟩, ?_⟩
          rintro m (rfl : _ = some m)
          obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := mem_keepLaw hm
          exact ⟨rfl, rfl⟩
    | _ => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨i, id⟩
  · cases x with
    | other x => exact PMF.pure_map ..
    | hash z =>
      have nd : NoDraw (κ.tells.query (RG := RG) (sims l) z) := by
        unfold Ops.Tells.query
        split
        · trivial
        · split
          · exact noDraw_call _
          · exact noDraw_bind (noDraw_call _) fun a => by cases a.bind _ <;> first | exact noDraw_call _ | trivial
      simp only [rich, Ops.Tells.host, fixed_map, fixed_eq_val _ nd, PMF.pure_map]
      rw [query_view (fun h => under_of (guess_salt af h)) (wit := w0) (g := g) (fun _ => rfl) (fun _ _ => rfl) i (not_not.1 fun n => b (.inl n))]; rfl
    | prove s u =>
      have fd : (sims l).find? (fun y => decide (once ∧ y.1 = s)) =
          (l.find? fun y => decide (once ∧ y.1 = s)).bind fun y => y.2.map fun a => (y.1, a.2.2) := by
        clear b
        induction l with
        | nil => rfl
        | cons y l ih =>
          have i' : Sound w0 l := fun y h => i y (List.mem_cons_of_mem _ h)
          rcases y with ⟨s', _ | a⟩
          · by_cases c : once ∧ s' = s
            · rw [List.find?_cons_of_pos (by simpa using c)]
              refine List.find?_eq_none.2 fun y hy n => ?_
              obtain ⟨⟨s'', a⟩, ha, e⟩ := List.mem_filterMap.1 hy
              rcases a with _ | a
              · cases e
              · cases e
                obtain ⟨τ, hτ⟩ := ((i _ ha).2 _ rfl).1
                rw [(of_decide_eq_true n).2, ← c.2, (i _ List.mem_cons_self).1 rfl] at hτ; cases hτ
            · rw [List.find?_cons_of_neg (by simpa using c)]; exact ih i'
          · by_cases c : once ∧ s' = s
            · rw [List.find?_cons_of_pos (by simpa using c)]; exact List.find?_cons_of_pos (by simpa using c)
            · rw [List.find?_cons_of_neg (by simpa using c)]; exact (List.find?_cons_of_neg (by simpa using c)).trans (ih i')
      simp only [rich, Ops.Tells.host]
      erw [fd]
      rcases e : l.find? fun y => decide (once ∧ y.1 = s) with _ | ⟨s', _ | a⟩ <;> erw [e]
      · simp only [Option.bind_none, fixed_bind, Math.fixed_call, PMF.pure_bind, t]
        cases w0 s with
        | none => exact PMF.pure_map ..
        | some y =>
          simp only [Option.map_some, Option.elim_some, fixed_bind]
          rw [Math.fixed_via _ _ g (fun _ => rfl), fixed_keep ok]
          exact ext_mean fun φ => by simp [mean_map, sims]
      · have c := List.find?_some e
        have := (i _ (List.mem_of_find?_eq_some e)).1 rfl
        rw [show s' = s from (of_decide_eq_true c).2] at this
        simp only [Option.bind_some, Option.map_none, fixed_bind, Math.fixed_call, PMF.pure_bind, t, this]
        exact PMF.pure_map ..
      · exact PMF.pure_map ..
end Kit
end Vrf.Vole
