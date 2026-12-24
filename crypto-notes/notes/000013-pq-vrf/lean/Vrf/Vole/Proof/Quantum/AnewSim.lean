import Vrf.Vole.Proof.Quantum.Salted
/-! # The simulator that draws salts, as a desk -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G α : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable {κ : Kit R X ζ} (r : X.Sent)
def entryAt (y : R.St × Option (X.Salt × Bits S.Wit × Option κ.Kept)) : κ.Out' :=
  y.2.elim ⟨none, none, fun _ => none, False⟩ fun a => { outOf a.1 a.2.1 a.2.2 with writes := (saltOv y.1 r a.1).or (outOf a.1 a.2.1 a.2.2).writes }
def bookAt (l : κ.Rich) : Book (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt := l.map fun y => (y.1, entryAt r y)
def simsAt (l : κ.Rich) : List (R.St × X.Salt × Option κ.Kept) := l.filterMap fun y => y.2.map fun a => (y.1, a.1, a.2.2)
theorem simsAt_map (l : κ.Rich) : (simsAt l).map (fun y => (y.1, y.2.2)) = sims l := by
  simp only [simsAt, sims, List.map_filterMap, Option.map_map]; rfl
theorem keys_at (l : κ.Rich) : (bookAt r l).filterMap (·.2.key) = (book l).filterMap (·.2.key) := by
  simp only [bookAt, book, List.filterMap_map]
  exact congrArg (l.filterMap ·) (funext fun y => by rcases y with ⟨s, _ | a⟩ <;> rfl)
theorem view_off (l : κ.Rich) (g) {z : Pt R X} (n : ¬ Pt.isSalt z) : view (bookAt r l) g z = view (book l) g z := by
  simp only [view, bookAt, book, List.findSome?_map]
  refine congrArg (fun f => (l.findSome? f).getD _) (funext fun y => ?_)
  rcases y with ⟨s, _ | a⟩
  · rfl
  · cases z <;> first | rfl | exact (n trivial).elim
theorem Whole.under (h : κ.Whole) {m : κ.Kept} {z δ} (e : κ.tells.guess m z = some δ) : z.under = some m.σ := by
  cases z with
  | label σ t k l => exact congrArg some (Option.ite_none_right_eq_some.1 e).1.1
  | _ =>
    rcases h.own m _ δ e with a | ⟨_, _, a⟩
    · exact under_of (.inl a)
    · rw [a]; rfl
theorem view_salt (h : κ.Whole) (l : κ.Rich) (g s r') : view (bookAt r l) g (.salt s r') =
    ((simsAt l).find? fun y => decide (y.1 = s ∧ r' = r)).elim (g (.salt s r')) (·.2.1) := by
  have n (σ w) (m : Option κ.Kept) : (outOf σ w m).writes (.salt s r') = none := by
    rcases m with _ | m
    · rfl
    · show (told κ.tells m w (.salt s r')) = none
      cases e : κ.tells.guess m (.salt s r') with
      | none => rw [told, e]; rfl
      | some δ => cases h.under e
  induction l with
  | nil => rfl
  | cons y l ih =>
    rcases y with ⟨s', _ | a⟩
    · exact ih
    · simp only [view, bookAt, simsAt, List.map_cons, List.findSome?_cons, List.filterMap_cons, Option.map_some, entryAt, Option.elim_some,
        Ov.or, saltOv, n, Option.or_none] at ih ⊢
      by_cases c : s' = s ∧ r' = r
      · rw [if_pos c, List.find?_cons_of_pos (by simpa using c)]; rfl
      · rw [if_neg c, List.find?_cons_of_neg (by simpa using c)]; exact ih
variable (κ) in
def richAt (side : Table RG) (wit : Wit0 R) (g : Tab X R) : (c : Ask G (Pt R X) R.St Unit) → κ.Rich →
    PMF (c.Reply RG Pt.Ans (Proof κ.O) × κ.Rich)
  | .other x, l => .pure (side x, l)
  | .hash z, l => .pure (view (bookAt r l) g z, l)
  | .prove s _, l => match l.find? (same True s) with
    | some y => .pure ((entryAt r y).reply, l)
    | none => (wit s).elim (.pure (none, (s, none) :: l)) fun y => (unif X.Salt).bind fun σ =>
      (κ.keepLaw g (s, y.2) r σ).map fun m => (m.map (·.proof), (s, some (σ, y.1, m)) :: l)
theorem richAt_book (side : Table RG) (wit : Wit0 R) (g) (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) α) (φ) :
    mean (lawWith (κ.richAt r side wit g) p []) (fun a => φ (a.1, bookAt r a.2)) =
      mean (lawWith (desk side True g (κ.anewing wit r κ.simAt g)) p []) φ := by
  refine through (bookAt r) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x l _ ψ => ?_) p φ [] trivial
  cases x with
  | prove s u =>
    have e : (bookAt r l).find? (same True s) = (l.find? (same True s)).map fun y => (y.1, entryAt r y) := List.find?_map ..
    simp only [richAt, desk]
    erw [e]
    cases l.find? (same True s) with
    | some y => simp
    | none =>
      simp only [anewing, simAt, Option.map_none]
      cases wit s <;> simp [mean_map, entryAt, outOf, bookAt]
  | _ => simp [richAt, desk]
variable {r} [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
theorem fixed_keepAt (g : Tab X R) (x sent σ) : fixed g (κ.O.keepAt κ.F x sent σ) = κ.keepLaw g x sent σ := by
  rw [Ops.keepAt, fixed_bind, Math.fixed_sample]
  refine congrArg _ (funext fun P => ?_)
  rcases e : κ.F.found P with _ | ⟨i, c⟩
  · rfl
  · simp only [fixed_bind, Math.fixed_sample, Option.elim_some]
    refine bind_congr_support _ fun o ho => congrArg _ (funext fun d => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun left => ?_)
    erw [fixed_eq_val _ (ok.regrow ..).1, PMF.pure_bind, regrows ok (found_ok e).2 ho]
    exact fixed_bind_val _ (noDraw_look ..) _
theorem anew_desk (wh : κ.Whole) (side : Table RG) (wit : Wits R RG) (hw : wit.Valid) (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) :
    let μ := play side True (pi Pt.law) (κ.anewing (fun s => val side (wit s)) r κ.simAt) p
    |(mean (pi Pt.law) fun g => mean (fixed (Math.join side g) ((resalted κ.tells r p).via wit.answer)) ind).toReal - won μ| ≤ lost μ := by
  intro μ
  let w0 : Wit0 R := fun s => val side (wit s)
  let t (g : Tab X R) : (c : Probe G (Pt R X) R.St (Bits S.Label)) → c.Reply R RG Pt.Ans
    | .other x => side x | .hash z => g z | .said s => (w0 s).map (·.2)
    | .test s δ => (w0 s).bind fun x => if S.cut x.1 = δ then some x.1 else none
  have one (g) := until' _ Prop _ _ _ (fun x l => fixed (t g) (anewHost (RG := RG) κ.tells r x l)) (κ.richAt r side w0 g) simsAt (Sound w0)
    (fun l => Bad (bookAt r l)) p (fun r => ind r.1) [] (by simp [Sound]) (fun x l i r hr => ?_) (fun x l i b => ?_) fun _ => ind_le_one _
  · have two (g) : mean (fixed (Math.join side g) ((resalted κ.tells r p).via wit.answer)) ind =
        mean (lawWith (fun x l => fixed (t g) (anewHost (RG := RG) κ.tells r x l)) p []) fun r => ind r.1 := by
      rw [Math.fixed_via _ _ (t g) (fun c => by
        cases c <;> first | rfl | exact (fixed_map ..).trans (by rw [fixed_wit side g (hw _).1, PMF.pure_map])), resalted,
        fixed_map, mean_map, Late.fixed_serve]
    have three (φ) : mean μ φ = mean (pi Pt.law) fun g => mean (lawWith (κ.richAt r side w0 g) p []) fun a => φ (a.1, bookAt r a.2) := by
      simp only [μ, play, mean_bind, richAt_book]; rfl
    simp only [two, won, lost, three]
    refine abs_le_of (mean_ne_top _ fun _ => mean_ind_le_one ..) (mean_ne_top _ fun _ => mean_ind_le_one ..)
      (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_ ?_ <;> rw [← mean_add] <;> refine mean_mono _ fun g _ => ?_
    · refine (one g).2.trans (add_le_add (mean_mono _ fun _ _ => mul_le_of_le_one_right' (ind_le_one _)) le_rfl)
    · refine le_trans ?_ (add_le_add (one g).1 le_rfl)
      rw [← mean_add]
      refine mean_mono _ fun a _ => ?_
      by_cases b : Bad (bookAt r a.2) <;> simp [b, ind_le_one, ind_pos, ind_neg]
  · cases x with
    | prove s u =>
      simp only [richAt] at hr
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
      by_cases a : Pt.isSalt z
      · cases z with
        | salt s r' =>
          simp only [richAt, anewHost, fixed_map, PMF.pure_map, view_salt r wh]
          cases (simsAt l).find? fun y => decide (y.1 = s ∧ r' = r) <;> symm <;> exact PMF.pure_map ..
        | _ => exact a.elim
      have nd : NoDraw (κ.tells.query (RG := RG) (sims l) z) := by
        unfold Ops.Tells.query
        split
        · trivial
        · split
          · exact noDraw_call _
          · exact noDraw_bind (noDraw_call _) fun a => by cases a.bind _ <;> first | exact noDraw_call _ | trivial
      have e : anewHost (RG := RG) κ.tells r (.hash z) (simsAt l) = (·, simsAt l) <$> κ.tells.query (sims l) z := by
        rw [← simsAt_map]; cases z <;> first | rfl | exact (a trivial).elim
      simp only [richAt, e, fixed_map, fixed_eq_val _ nd, PMF.pure_map, view_off r l g a]
      rw [query_view (fun h => wh.under h) (wit := w0) (g := g) (fun _ => rfl) (fun _ _ => rfl) i
        (not_not.1 fun n => b (.inl (keys_at r l ▸ n)))]; rfl
    | prove s u =>
      have fd : (simsAt l).find? (fun y => decide (y.1 = s)) = (l.find? (same True s)).bind fun y => y.2.map fun a => (y.1, a.1, a.2.2) := by
        clear b
        induction l with
        | nil => rfl
        | cons y l ih =>
          have i' : Sound w0 l := fun y h => i y (List.mem_cons_of_mem _ h)
          rcases y with ⟨s', _ | a⟩
          · by_cases c : s' = s
            · rw [List.find?_cons_of_pos (by simpa [same] using c)]
              refine List.find?_eq_none.2 fun y hy n => ?_
              obtain ⟨⟨s'', a⟩, ha, e⟩ := List.mem_filterMap.1 hy
              rcases a with _ | a
              · cases e
              · cases e
                obtain ⟨τ, hτ⟩ := ((i _ ha).2 _ rfl).1
                rw [show s'' = s from of_decide_eq_true n, ← c, (i _ List.mem_cons_self).1 rfl] at hτ; cases hτ
            · rw [List.find?_cons_of_neg (by simpa [same] using c)]; exact ih i'
          · by_cases c : s' = s
            · rw [List.find?_cons_of_pos (by simpa [same] using c)]; exact List.find?_cons_of_pos (by simpa using c)
            · rw [List.find?_cons_of_neg (by simpa [same] using c)]; exact (List.find?_cons_of_neg (by simpa using c)).trans (ih i')
      simp only [richAt, anewHost]
      erw [fd]
      rcases e : l.find? (same True s) with _ | ⟨s', _ | a⟩
      · simp only [Option.bind_none, fixed_bind, Math.fixed_call, PMF.pure_bind, t]
        cases w0 s with
        | none => exact PMF.pure_map ..
        | some y =>
          simp only [Option.map_some, Option.elim_some, fixed_bind, Math.fixed_sample]
          exact ext_mean fun φ => by
            simp only [mean_map, mean_bind]
            refine congrArg _ (funext fun σ => ?_)
            erw [Math.fixed_via _ _ g (fun _ => rfl), fixed_keepAt ok]
            exact congrArg _ (funext fun m => by symm; exact mean_pure _ _)
      · have := (i _ (List.mem_of_find?_eq_some e)).1 rfl
        rw [show s' = s from same_eq (List.find?_some e)] at this
        simp only [Option.bind_some, Option.map_none, fixed_bind, Math.fixed_call, PMF.pure_bind, t, this]
        exact PMF.pure_map ..
      · exact PMF.pure_map ..
end Kit
end Vrf.Vole
