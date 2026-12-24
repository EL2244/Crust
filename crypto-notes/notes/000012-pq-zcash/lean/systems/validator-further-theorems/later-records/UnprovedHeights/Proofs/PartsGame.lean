import UnprovedHeights.Proofs.OtherInterface
import Authority.AuthorityProofs.Join
/-! The join: supply from the parts. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
namespace Play
variable {W : Warden} {Hd : Cfg → W.Files → Claims → Chain → (Str → Str → Prop) → Prop} {U T N : ℕ} (P : Play W.1 U) {ω ω' : Tape T} (R : PartsO W Hd)
/-- A good octet, with the steps of its points. -/
structure GdO (ω : Tape T) (o : Oc0) (s : Fin 7 → Fin T) : Prop where
  good : P.Good ω false (R.L.pub o)
  der : R.L.Der (P.G ω T) o
  pt : ∀ i, P.pt ω (s i) = (o.rd i).pt
  new : ∀ i, P.G ω (s i) (P.pt ω (s i)) = none
section
variable {P R} {o o' : Oc0} {s s' : Fin 7 → Fin T}
theorem stepsO (a : P.Good ω false (R.L.pub o)) (d : R.L.Der (P.G ω T) o) : ∃ s, GdO P R ω o s := by
  obtain ⟨_, _, h⟩ := d.is
  choose s _ x _ y using fun i : Fin 7 => tab_src (P.G_eq ω T ▸ (h.stp i i.2).choose_spec.2.1 : Core.tab P.ask0 ω T _ = _)
  exact ⟨s, a, d, x, fun i => by rw [P.G_eq]; exact (congrArg _ (x i)).trans (y i)⟩
namespace GdO
variable (h : GdO P R ω o s)
include h
theorem ans (i : Fin 7) : ω (s i) = o.an i := by
  obtain ⟨_, _, x⟩ := h.der.is
  have a := (x.stp i i.2).choose_spec.2.1
  have b := h.new i
  rw [P.G_eq] at a b
  exact Option.some.inj ((tab_mono (s i).2 (tab_new b)).symm.trans ((congrArg _ (h.pt i)).trans (a.trans (congrArg _ (o.an_eq i).symm))))
theorem dep (i : Fin 7) (p) (m : p ∈ (o.rd i).deps ++ o.D) : P.G ω (s i) p ≠ none := h.good.2.2.1 i (s i) (by
  have b := h.new i
  rw [P.G_eq] at b ⊢
  rw [Leaf0.pt_eq, ← h.pt i]
  exact fun e => nomatch e.symm.trans (tab_new b)) p (by rwa [h.der.dp, if_pos i.2])
theorem lt (i : Fin 7) (l : 0 < i.1) : s 0 < s i := by
  obtain ⟨_, _, x⟩ := h.der.is
  have a := h.dep i _ (List.mem_append_left _ (dd_sub x.stp (j := 1) l i.2 (.head _)))
  have b := h.new 0
  rw [P.G_eq] at a b
  exact not_le.1 fun c => a ((tab_ne c a).symm.trans ((congrArg _ (h.pt 0).symm).trans b))
theorem back (h' : GdO P R ω' o' s') (c : Clean P.ask0 ω) {i i'} (e : s i = s' i') (u : Same (s i) ω ω') :
    i = i' ∧ (o.κ = o'.κ ∧ o.xs.length = o'.xs.length ∧ ∀ j < o.xs.length, R.L.nm o.xs[j]! = R.L.nm o'.xs[j]!) ∧ (∀ j ≤ i.1, (o.rd j).pt = (o'.rd j).pt) ∧ ∀ j < i.1, o.an j = o'.an j := by
  refine (h.der.back (c.inj (s i)) h'.der i.2 i'.2 (fun p m => ?_) (fun p m => ?_)
    ((h.pt i).symm.trans ((u.pt (ask := P.ask0)).trans (e ▸ h'.pt i')))).imp_left Fin.ext
  · rw [P.G_eq]; exact (tab_ne (s i).2.le (P.G_eq ω _ ▸ h.dep i p m)).symm
  · rw [P.G_eq, u.tab, e]; exact (tab_ne (s' i').2.le (P.G_eq ω' _ ▸ h'.dep i' p m)).symm
theorem pts : (R.L.pub o).pts = (List.range 7).map fun i => (o.rd i).pt := by
  obtain ⟨_, _, x⟩ := h.der.is
  exact List.ext_getElem (by simp [Leaf0.pub, x.len.2]) fun i a b => by
    rw [List.getElem_map, List.getElem_range]; exact (List.getD_eq_getElem _ _ a).symm.trans (R.L.pt_eq o i)
theorem want {i : Fin 7} {p} (l : p < 2 ^ 16) (m : if i = 0 then p ∈ R.L.places (o.an 6) else p = 0) : p ∈ P.want ω false (s i) := by
  obtain ⟨_, _, x⟩ := h.der.is
  refine ⟨⟨l, ?_⟩, h.new i, _, h.good, ?_⟩
  · rw [h.pt, h.ans, Oc.an_eq]; exact clear_iff (x.digest i.2).2 i.2 (x.stp i i.2).choose_spec.2.2.1
  · rw [h.pts, h.pt]
    split_ifs at m with e
    · exact .inl ⟨e ▸ rfl, m⟩
    · refine .inr ⟨List.mem_map_of_mem (f := fun i => (o.rd i).pt) (l := (List.range 7).tail) ?_, m⟩
      revert i; decide
end GdO
theorem GdO.raw (h : GdO P R (P.eff ω) o s) (i) : ω (s i) = o.an i := (P.eff_free (h.good.2.1 _ (s i).2 (by
  rw [h.pts, h.pt]; exact List.mem_map_of_mem (f := fun i => (o.rd i).pt) (List.mem_range.2 i.2)) (h.new i))).symm.trans (h.ans i)
end
noncomputable def ifLO (T : ℕ) : Iface Ans T (P.want' false) mL where
  Oct := Oc0 × (Fin 7 → Fin T)
  Grp := ℕ
  Body := Body
  Col := Str
  Pre := (Ty × Stmt × Str × Str) × List Str × List Ans
  c0 := []
  good ω o := GdO P R (P.eff ω) o.1 o.2
  step _ o := o.2
  gs _ o := range o.1.xs.length
  pos a := {p | p ∈ R.L.places a}
  first _ _ i h := (Nat.eq_zero_or_pos i).elim (fun e => by rw [show i = 0 from Fin.ext e]) fun l => (h.lt i l).le
  eight _ _ h := h.der.is.elim fun _ ⟨_, x⟩ => (card_range _).trans_le (x.len.1.trans_le (min_le_left _ _))
  want_of ω o h := by
    have k := R.L.places_ok (o.1.an 6)
    refine ⟨fun i => ?_, fun p m => h.want (k.2 p (h.raw 6 ▸ m :)) ((if_pos rfl).mpr (h.raw 6 ▸ m :))⟩
    obtain ⟨p, m⟩ := List.exists_mem_of_ne_nil _ k.1
    by_cases e : i = 0
    exacts [⟨p, h.want (k.2 p m) ((if_pos e).mpr m)⟩, ⟨0, h.want (by norm_num) ((if_neg e).mpr rfl)⟩]
  of_want := by
    rintro ω j p ⟨-, n, o, g, x⟩
    obtain ⟨_, r, r1, m⟩ := g.1
    obtain ⟨_, os, ⟨-, e⟩, d, -⟩ := R.glue _ _ _ _ _ _ r1.2
    obtain ⟨o, mo, rfl⟩ := List.mem_map.1 (e ▸ (m : o ∈ r.octets))
    obtain ⟨s, h⟩ := stepsO g (d o mo).1
    rw [h.pts] at x
    rcases x with ⟨x, y⟩ | ⟨x, -⟩
    · exact ⟨(o, s), 0, h, P.new_uniq ((h.pt 0).trans (Option.some.inj x)) (h.new 0) n, fun _ => (h.raw 6).symm ▸ y⟩
    · obtain ⟨i, a, b⟩ := (List.mem_map (f := fun i => (o.rd i).pt) (l := (List.range 7).tail)).1 x
      have : 0 < i ∧ i < 7 := by clear b; revert i; decide
      exact ⟨(o, s), ⟨i, this.2⟩, h, P.new_uniq ((h.pt _).trans b) (h.new _) n, fun e => absurd (congrArg Fin.val e) this.1.ne'⟩
  Sp ω o c b := (R.L.pub o.1).Sp (P.Known (P.eff ω)) c b
  opened ω o h c m := by
    obtain ⟨a, b⟩ := h.good.2.2.2 c (mem_range.1 m)
    choose! col a using a
    choose! ms b using b
    obtain ⟨p, u⟩ := List.exists_mem_of_ne_nil _ (R.L.places_ok (o.1.an 6)).1
    obtain ⟨c1, x⟩ := under_pre (os := []) (a p u)
    obtain ⟨rt, y⟩ := under_pre (os := [1760]) (a p u)
    exact ⟨⟨c1, rt, fun i => ms (i - 1), col⟩, x, y, b, a⟩
  col := Body.col
  pre _ o c b i := ((o.1.κ, R.L.nm o.1.xs[c]!, b.c1, b.rt), b.ms i, (List.range i).map o.1.an)
  Clean ω := Clean P.ask0 (P.eff ω)
  Free ω ω' := ¬ Pair (·.take 60) fun s => P.Known (P.eff ω) s ∨ P.Known (P.eff ω') s
  back ω ω' o o' i i' c h h' e u := by
    replace u := P.eff_loc _ _ _ u
    obtain ⟨rfl, a, b, -⟩ := h.back h' c e u
    refine ⟨rfl, congrArg _ a.2.1, (Nat.eq_zero_or_pos i).elim (fun z => by rwa [show i = 0 from Fin.ext z] at e) fun l => ?_⟩
    have v := u.mono ((h'.lt i l).trans_eq e.symm).le
    have w := h'.new 0
    rw [P.G_eq, ← v.tab, ← P.G_eq, show P.pt (P.eff ω') _ = P.pt (P.eff ω) _ from (v.pt (ask := P.ask0)).symm] at w
    exact P.new_uniq ((h.pt 0).trans ((b 0 (Nat.zero_le _)).trans ((h'.pt 0).symm.trans (v.pt (ask := P.ask0)).symm))) (h.new 0) w
  bind ω ω' o o' i c b b' cl fr h h' e u m x x' := by
    obtain ⟨-, a1, a2, a3⟩ := h.back h' cl e (P.eff_loc _ _ _ u)
    have k : ∀ j ≤ i.1, ∀ {os s s'}, (R.L.pub o.1).Under (P.Known (P.eff ω)) j c os s → (R.L.pub o'.1).Under (P.Known (P.eff ω')) j c os s' → s = s' :=
      fun j l _ _ _ y y' => path_uniq fr y (under_eq ((R.L.pt_eq o'.1 j).trans ((a2 j l).symm.trans (R.L.pt_eq o.1 j).symm)) ▸ y' :
        (R.L.pub o.1).Under (P.Known (P.eff ω')) j c _ _)
    refine ⟨Prod.ext (by rw [a1.1, a1.2.2 c (mem_range.1 m), k 0 i.1.zero_le x.1 x'.1, k 0 i.1.zero_le x.2.1 x'.2.1]) (Prod.ext (List.map_congr_left fun j m => ?_)
      (List.map_congr_left fun j m => a3 j (List.mem_range.1 m))), fun _ p m m' => k 0 i.1.zero_le (x.2.2.2 p (h.raw 6 ▸ m :)) (x'.2.2.2 p (h'.raw 6 ▸ m' :))⟩
    have := List.mem_range.1 m
    exact k _ this (x.2.2.1 j (by omega)) (x'.2.2.1 j (by omega))
  bad i Q f := Spoils mL (R.L.ok Q.1.1) (R.L.fin Q.1 f) (6 - 1 - i) Q.2.1 Q.2.2
  small _ _ _ := spoils_small mL0 _ _ _
  acc Q f a := R.L.ok Q.1.1 6 a ∧ ∀ p ∈ R.L.places a, R.L.keep Q.1.1 Q.2.2 Q.2.1[0]! Q.2.1[5]! p (f p)
  loc _ _ _ _ e h := ⟨h.1, fun p m => e p m ▸ h.2 p m⟩
/-! Approvals. -/
variable {P} {o o' : Ap0} {s s' : Fin 3 → Fin T}
include R in
theorem GdA.wantO (h : GdA P ω o s) {i : Fin 3} {p} (m : if i = 0 then p ∈ apPlaces (acoin 2 (o.rd 2).ans) else p = 0) : p ∈ P.want ω true (s i) := by
  refine ⟨(?_ : p < 2 ^ 10), h.new i, _, h.good, ?_⟩
  · split_ifs at m; exacts [(R.pl _).2 p m, by omega]
  · rw [h.pts, h.pt, h.pl]
    fin_cases i
    exacts [.inl ⟨rfl, m⟩, .inr ⟨.head _, m⟩, .inr ⟨.tail _ (.head _), m⟩]
variable (P)
def finAO (hm rt : Str) (f : ℕ → Str) (ms : List Str) (as : List Ans) : Prop := let co := acoin 0 as[0]! ++ acoin 1 as[1]!
  R.achk hm co rt ms[0]! ms[1]! → mA < (Core.U Ans).P (fun a => ∀ p ∈ apPlaces (acoin 2 a), R.akeep hm co ms[0]! ms[1]! p (f p)) →
  ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ sl rt 0 112 = lk hm k (vk z)
noncomputable def ifAO (T : ℕ) : Ifn Ans T 2 (P.want' true) mA where
  Oct := Ap0 × (Fin 3 → Fin T)
  Grp := Unit
  Body := Body
  Col := Str
  Pre := (Str × Str) × List Str × List Ans
  c0 := []
  good ω o := GdA P (P.eff ω) o.1 o.2
  step _ o := o.2
  gs _ _ := {()}
  pos a := {p | p ∈ apPlaces (acoin 2 a)}
  first _ _ i h := (Nat.eq_zero_or_pos i).elim (fun e => by rw [show i = 0 from Fin.ext e]) fun l => (h.lt i l).le
  eight _ _ _ := le_rfl
  want_of ω o h := by
    refine ⟨fun i => ?_, fun p m => h.wantO R ((if_pos rfl).mpr (h.raw 2 ▸ m :))⟩
    obtain ⟨p, m⟩ := List.exists_mem_of_length_pos ((by decide : 0 < 37).trans_eq (R.pl (acoin 2 (o.1.rd 2).ans)).1.symm)
    by_cases e : i = 0
    exacts [⟨p, h.wantO R ((if_pos e).mpr m)⟩, ⟨0, h.wantO R ((if_neg e).mpr rfl)⟩]
  of_want := by
    rintro ω j p ⟨-, n, o, g, x⟩
    obtain ⟨_, r, r1, m⟩ := g.1
    obtain ⟨_, _, -, -, d, -⟩ := R.glue _ _ _ _ _ _ r1.2
    obtain ⟨o, d, rfl⟩ := d o m
    obtain ⟨s, h⟩ := asteps g d
    rw [h.pts, h.pl] at x
    rcases x with ⟨x, y⟩ | ⟨x, -⟩
    · exact ⟨(o, s), 0, h, P.new_uniq ((h.pt 0).trans (Option.some.inj x)) (h.new 0) n, fun _ => (h.raw 2).symm ▸ y⟩
    · rcases List.mem_pair.1 x with x | x
      exacts [⟨(o, s), 1, h, P.new_uniq ((h.pt 1).trans x.symm) (h.new _) n, nofun⟩, ⟨(o, s), 2, h, P.new_uniq ((h.pt 2).trans x.symm) (h.new _) n, nofun⟩]
  Sp ω o _ b := o.1.Sp (P.Known (P.eff ω)) b
  opened ω o h _ _ := by
    obtain ⟨⟨m1, a1⟩, ⟨m2, a2⟩, a⟩ := h.good.2.2.2
    simp only [Sub, h.pl, Ap0.pt_eq] at a a1 a2
    choose! col a using a
    obtain ⟨p, m⟩ := List.exists_mem_of_length_pos ((by decide : 0 < 37).trans_eq (R.pl (acoin 2 (o.1.rd 2).ans)).1.symm)
    obtain ⟨rt, y⟩ := path_pre (os := [64]) (a p m)
    exact ⟨⟨[], rt, fun i => if i = 1 then m1 else m2, col⟩, y, fun i l => by interval_cases i; exacts [a1, a2], a⟩
  col := Body.col
  pre _ o _ b i := ((sl o.1.κ 76 144, b.rt), b.ms i, (List.range i).map fun j => (o.1.rd j).ans)
  Clean ω := Clean P.ask0 (P.eff ω)
  Free ω ω' := ¬ Pair (·.take 60) fun s => P.Known (P.eff ω) s ∨ P.Known (P.eff ω') s
  back ω ω' o o' i i' c h h' e u := by
    replace u := P.eff_loc _ _ _ u
    obtain ⟨rfl, -, b, -⟩ := h.back h' c e u
    refine ⟨rfl, rfl, (Nat.eq_zero_or_pos i).elim (fun z => by rwa [show i = 0 from Fin.ext z] at e) fun l => ?_⟩
    have v := u.mono ((h'.lt i l).trans_eq e.symm).le
    have w := h'.new 0
    rw [P.G_eq, ← v.tab, ← P.G_eq, show P.pt (P.eff ω') _ = P.pt (P.eff ω) _ from (v.pt (ask := P.ask0)).symm] at w
    exact P.new_uniq ((h.pt 0).trans ((b 0 (Nat.zero_le _)).trans ((h'.pt 0).symm.trans (v.pt (ask := P.ask0)).symm))) (h.new 0) w
  bind ω ω' o o' i c b b' cl fr h h' e u _ x x' := by
    obtain ⟨-, a1, a2, a3⟩ := h.back h' cl e (P.eff_loc _ _ _ u)
    refine ⟨Prod.ext (Prod.ext (congrArg (sl · 76 144) a1) (path_uniq fr x.1 (a2 0 i.1.zero_le ▸ x'.1 :))) (Prod.ext (List.map_congr_left fun j m => ?_) (List.map_congr_left fun j m => a3 j (List.mem_range.1 m))),
      fun _ p m m' => path_uniq fr (x.2.2 p (h.raw 2 ▸ m :)) (a2 0 i.1.zero_le ▸ x'.2.2 p (h'.raw 2 ▸ m' :) :)⟩
    have := List.mem_range.1 m
    exact path_uniq fr (x.2.1 j (by omega)) (a2 (j + 1) this ▸ x'.2.1 j (by omega) :)
  bad i Q f := Spoils (8 * mA) (fun _ _ => True) (finAO R Q.1.1 Q.1.2 f) (2 - 1 - i) Q.2.1 Q.2.2
  small _ _ _ := le_of_mul_le_mul_left (spoils_small (mul_nonneg (by norm_num) mA0) _ _ _) (by norm_num)
  acc Q f a := ∀ p ∈ apPlaces (acoin 2 a), R.akeep Q.1.1 (acoin 0 Q.2.2[0]! ++ acoin 1 Q.2.2[1]!) Q.2.1[0]! Q.2.1[1]! p (f p)
  loc _ _ _ _ e h := fun p m => e p m ▸ h p m
end Play
end ByteValidator
