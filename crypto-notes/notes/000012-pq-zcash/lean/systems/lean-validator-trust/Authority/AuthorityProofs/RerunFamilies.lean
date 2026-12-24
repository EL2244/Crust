import Authority.AuthorityProofs.JoinInterface
import Authority.AuthorityProofs.Fair
import Authority.AuthorityProofs.RewindingCore
/-! The two families of reruns, as instances of the rewinding theorem. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
theorem clear0 {x} {a a' : Ans} (e : a 0 = a' 0) (h : Play.clear x a = a) : Play.clear x a' = a' := funext fun j => by
  by_cases u : j = 0
  · subst u; have := congrFun h 0; simp only [Play.clear, e] at this ⊢; exact this
  · exact if_pos u
namespace Play
variable {W : Warden} {U T N : ℕ} (P : Play W.1 U) {ω ω' : Tape T} {τ : Fin N → Tape T} {b : Bool}
noncomputable def ask (l : List Ans) : Pt := P.ask0 (P.effL l)
noncomputable def clr (b : Bool) : Pt → Ans → Ans := if b then fun _ a => a else Play.clear
def want' (b : Bool) (ω : Tape T) (j : Fin T) : Set ℕ := P.want (P.eff ω) b j
theorem pt_ask (ω : Tape T) (j) : Core.pt P.ask ω j = P.pt (P.eff ω) j := by rw [Play.pt, ofFn_eff, effL_take]; rfl
theorem rerun_eq (ω : Tape T) (τ : Fin N → Tape T) (b j k) : P.rerun (P.eff ω) τ b j k = P.eff (Core.rerun P.ask (clr b) ω j (τ k)) := by
  exact (P.eff_splice ω _ j).trans (congrArg _ (funext fun i => by cases b <;> simp [Core.rerun, pt_ask, clr]))
theorem cover_eq (ω : Tape T) (τ : Fin N → Tape T) (b j) : P.cover (P.eff ω) τ b j = Core.cover P.ask (clr b) (P.want' b) ω τ j := by
  funext n; simp only [cover, rerun_eq]; rfl
theorem reads_eq (ω : Tape T) (τ : Fin N → Tape T) (b j) : P.reads (P.eff ω) τ b j = Core.reads P.ask (clr b) (P.want' b) ω τ j := by
  simp only [reads, cover_eq]; rfl
theorem reads_le (b : Bool) : (Core.U (Tape T)).E (fun ω => (Core.U (Fin N → Tape T)).E fun τ => ∑ j, (Core.reads P.ask (clr b) (P.want' b) ω τ j : ℝ)) ≤
    T * if b then 1024 else 1 / 4 := by
  cases b
  · exact cost (ℓ := fun _ => 2 ^ 16) clear_law (fun _ => Law.P_nonneg _ _) (fun ω j _ m => ⟨P.pt_ask ω j ▸ clear0 (P.eff_0 ω j) m.1.2, m.1.1⟩) fun p =>
      (mul_le_mul_of_nonneg_right (clear_few p) (Nat.cast_nonneg _)).trans (by norm_num)
  · exact cost (Z := fun _ _ => True) (γ := fun _ => 1) (ℓ := fun _ => 2 ^ 10) (fun _ _ => by simp [ind, clr]) (fun _ => zero_le_one) (fun _ _ _ m => ⟨trivial, m.1⟩)
      fun _ => by norm_num
theorem tab_rel (ω : Tape T) (p) : ∀ n, Core.tab P.ask ω n p = none ∧ P.G (P.eff ω) n p = none ∨
    ∃ j, Core.tab P.ask ω n p = some (ω j) ∧ P.G (P.eff ω) n p = some (P.eff ω j) ∧ P.pt (P.eff ω) j = p
  | 0 => .inl ⟨rfl, rfl⟩
  | n + 1 => by
    rw [Core.tab, G, pt_ask]
    rcases tab_rel ω p n with ⟨x, y⟩ | ⟨j, x, y, z⟩ <;> rw [x, y]
    · by_cases u : P.pt (P.eff ω) n = p
      · by_cases l : n < T
        exacts [.inr ⟨⟨n, l⟩, by simp [u, l], by simp [u, l], u⟩, .inl (by simp [l])]
      · exact .inl (by simp [u])
    · exact .inr ⟨j, rfl, rfl, z⟩
def Unset (ω : Tape T) (o : Octet) : Prop := ∀ j < T, P.pt ω j ∈ o.pts → P.G ω j (P.pt ω j) = none → P.put ((List.ofFn ω).take j) = none
theorem eff_free {j : Fin T} (h : P.put ((List.ofFn (P.eff ω)).take j) = none) : P.eff ω j = ω j := by rw [eff_eq, h, mix_none]
variable {P}
theorem Fair.set (F : P.Fair) {x r} (e : P.Ends ω x r) {j} (l : j < T) (h : P.put ((List.ofFn ω).take j) ≠ none) :
    ∃ n, P.Marks ω n ∧ FairAt (W.hm x.files) P.Y (P.G ω T) (P.pt ω j) n := by
  obtain ⟨_, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨n, h, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, a, b⟩ := F ((List.ofFn ω).take T)
  rw [b x (by rw [take_all]; exact congrArg Q.out ((go_step _ P.t.init).symm.trans e.1))]
  exact ⟨n, ⟨j, l, h⟩, P.G_st ω T le_rfl ▸ a (_, n) ((P.ms_iff ω T le_rfl).2 ⟨j, l, Prod.ext rfl h⟩)⟩
variable (P) (R : PartsZ W)
/-- A good octet, with the steps of its points. -/
structure Gd (ω : Tape T) (o : Oc0) (s : Fin 7 → Fin T) : Prop where
  good : P.Good ω false (R.L.pub o)
  der : R.L.Der (P.G ω T) o
  pt : ∀ i, P.pt ω (s i) = (o.rd i).pt
  new : ∀ i, P.G ω (s i) (P.pt ω (s i)) = none
section
variable {P R} {o o' : Oc0} {s s' : Fin 7 → Fin T}
theorem steps (a : P.Good ω false (R.L.pub o)) (d : R.L.Der (P.G ω T) o) : ∃ s, Gd P R ω o s := by
  obtain ⟨_, _, h⟩ := d.is
  choose s _ x _ y using fun i : Fin 7 => tab_src (P.G_eq ω T ▸ (h.stp i i.2).choose_spec.2.1 : Core.tab P.ask0 ω T _ = _)
  exact ⟨s, a, d, x, fun i => by rw [P.G_eq]; exact (congrArg _ (x i)).trans (y i)⟩
namespace Gd
variable (h : Gd P R ω o s)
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
theorem back (h' : Gd P R ω' o' s') (c : Clean P.ask0 ω) {i i'} (e : s i = s' i') (u : Same (s i) ω ω') :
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
end Gd
theorem Gd.raw (h : Gd P R (P.eff ω) o s) (i) : ω (s i) = o.an i := (P.eff_free (h.good.2.1 _ (s i).2 (by
  rw [h.pts, h.pt]; exact List.mem_map_of_mem (f := fun i => (o.rd i).pt) (List.mem_range.2 i.2)) (h.new i))).symm.trans (h.ans i)
end
def _root_.ByteValidator.Leaf0.fin {V} (L : Leaf0 V) (h : Ty × Stmt × Str × Str) (f : ℕ → Str) (ms : List Str) (as : List Ans) : Prop := ∀ T : Finset ℕ,
  (∀ p ∈ T, p < 2 ^ 16 ∧ L.keep h.1 as ms[0]! ms[5]! p (f p)) → mL < (Core.U Ans).P (fun a => L.ok h.1 6 a ∧ ∀ p ∈ L.places a, p ∈ T) → L.chk h.1 h.2.1 h.2.2.1 h.2.2.2 ms as →
  ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows V T f) s → Kn s) → L.Has h.1 Kn h.2.1 h.2.2.1 h.2.2.2
noncomputable def ifL (T : ℕ) : Iface Ans T (P.want' false) mL where
  Oct := Oc0 × (Fin 7 → Fin T)
  Grp := ℕ
  Body := Body
  Col := Str
  Pre := (Ty × Stmt × Str × Str) × List Str × List Ans
  c0 := []
  good ω o := Gd P R (P.eff ω) o.1 o.2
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
    obtain ⟨s, h⟩ := steps g (d o mo).1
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
structure GdA (ω : Tape T) (o : Ap0) (s : Fin 3 → Fin T) : Prop where
  good : P.Good ω true o.pub
  der : o.Der (P.G ω T)
  pt : ∀ i, P.pt ω (s i) = (o.rd i).pt
  new : ∀ i, P.G ω (s i) (P.pt ω (s i)) = none
variable {P} {o o' : Ap0} {s s' : Fin 3 → Fin T}
theorem asteps (a : P.Good ω true o.pub) (d : o.Der (P.G ω T)) : ∃ s, GdA P ω o s := by
  choose s _ u _ y using fun i : Fin 3 => tab_src (P.G_eq ω T ▸ ((apx_spec d.2.1).2.2 i i.2).choose_spec.2.1 : Core.tab P.ask0 ω T _ = _)
  exact ⟨s, a, d, u, fun i => by rw [P.G_eq]; exact (congrArg _ (u i)).trans (y i)⟩
theorem _root_.ByteValidator.Ap0.pt_eq (o : Ap0) (i) : o.pub.pts.getD i [] = (o.rd i).pt := List.getD_map (f := Rnd.pt) (d := default) ..
theorem _root_.ByteValidator.Ap0.Der.dp {g} (d : o.Der g) (i) : o.pub.deps.getD i [] = if i < 3 then (o.rd i).deps ++ o.D else [] := by
  rw [show 3 = o.rs.length from (congrArg List.length (apx_spec d.2.1).2.1).symm]
  split_ifs with l <;> simp [Ap0.pub, Apx.rd, l]
theorem _root_.ByteValidator.Ap0.Der.early {g Bf} (O : Ord g Bf) (O2 : OrdCross g Bf) (d : o.Der g) : ∀ i < 3, ∀ p ∈ (o.rd i).deps ++ o.D, Bf p (o.rd i).pt := by
  have st := (apx_spec d.2.1).2.2
  have e := aearly O O2 st d.1
  have k := (dig_top O d.2.2).bf O fun _ _ u v => gb_str3 O O2 (st 0 (by decide)).choose_spec.1 rQa_len u (aq_len (i := 0) d.1 rfl (by decide)) (by
    simp only [aq, List.append_assoc]; exact (List.take_left' d.1.1).trans v)
  exact fun i lt => List.forall_mem_append.2 ⟨e i lt, fun p m => (Nat.eq_zero_or_pos i).elim (· ▸ k p m) fun l =>
    O.trans (k p m) (e i lt _ (add_sub st (j := 1) l lt (.head _)))⟩
theorem ac_cut {o : Apx} {g aty x} (d : apx g aty x = some o) : o.ac.take 1232 = acoin 0 (o.rd 0).ans ++ acoin 1 (o.rd 1).ans ∧ o.ac.drop 1232 = acoin 2 (o.rd 2).ans := by
  have e : o.ac = acoin 0 (o.rd 0).ans ++ acoin 1 (o.rd 1).ans ++ acoin 2 (o.rd 2).ans := by rw [Apx.ac, (apx_spec d).2.1]; simp [List.zipIdx]
  have l : (acoin 0 (o.rd 0).ans ++ acoin 1 (o.rd 1).ans).length = 1232 := by simp [acoin, out_len]
  rw [e]; exact ⟨List.take_left' l, List.drop_left' l⟩
namespace GdA
variable (h : GdA P ω o s)
include h
theorem pts : o.pub.pts = [(o.rd 0).pt, (o.rd 1).pt, (o.rd 2).pt] := congrArg (List.map Rnd.pt) (apx_spec h.der.2.1).2.1
theorem pl (p) : p ∈ o.pub.places ↔ p ∈ apPlaces (acoin 2 (o.rd 2).ans) := (ac_cut h.der.2.1).2 ▸ .rfl
theorem ans (i : Fin 3) : ω (s i) = (o.rd i).ans := by
  have x := h.der.2.1
  have a := ((apx_spec x).2.2 i i.2).choose_spec.2.1
  have b := h.new i
  rw [P.G_eq] at a b
  exact Option.some.inj ((tab_mono (s i).2 (tab_new b)).symm.trans ((congrArg _ (h.pt i)).trans a))
theorem dep (i : Fin 3) (p) (m : p ∈ (o.rd i).deps ++ o.D) : P.G ω (s i) p ≠ none := h.good.2.2.1 i (s i) (by
  have b := h.new i
  rw [P.G_eq] at b ⊢
  rw [Ap0.pt_eq, ← h.pt i]
  exact fun e => nomatch e.symm.trans (tab_new b)) p (by rwa [h.der.dp, if_pos i.2])
theorem lt (i : Fin 3) (l : 0 < i.1) : s 0 < s i := by
  have x := h.der.2.1
  have a := h.dep i _ (List.mem_append_left _ (add_sub (apx_spec x).2.2 (j := 1) l i.2 (.head _)))
  have b := h.new 0
  rw [P.G_eq] at a b
  exact not_le.1 fun c => a ((tab_ne c a).symm.trans ((congrArg _ (h.pt 0).symm).trans b))
theorem back (h' : GdA P ω' o' s') (c : Clean P.ask0 ω) {i i'} (e : s i = s' i') (u : Same (s i) ω ω') :
    i = i' ∧ o.κ = o'.κ ∧ (∀ j ≤ i.1, (o.rd j).pt = (o'.rd j).pt) ∧ ∀ j < i.1, (o.rd j).ans = (o'.rd j).ans := by
  obtain ⟨w, x, y⟩ := h.der
  obtain ⟨w', x', y'⟩ := h'.der
  have a : ∀ p ∈ (o.rd i).deps ++ o.D, Core.tab P.ask0 ω (s i) p = P.G ω T p := fun p m => by
    rw [P.G_eq]; exact (tab_ne (s i).2.le (P.G_eq ω _ ▸ h.dep i p m)).symm
  have b : ∀ p ∈ (o'.rd i').deps ++ o'.D, Core.tab P.ask0 ω (s i) p = P.G ω' T p := fun p m => by
    rw [P.G_eq, u.tab, e]; exact (tab_ne (s' i').2.le (P.G_eq ω' _ ▸ h'.dep i' p m)).symm
  rw [List.forall_mem_append] at a b
  exact (aback (c.inj (s i)) (apx_spec x).2.2 (apx_spec x').2.2 w w' i.2 i'.2 a.1 b.1 ((h.pt i).symm.trans ((u.pt (ask := P.ask0)).trans (e ▸ h'.pt i')))).imp Fin.ext
    (.imp_left (dig_inj (c.inj (s i)) (by decide +kernel) (dig_loc y a.2) (dig_loc y' b.2)))
include R in
theorem want {i : Fin 3} {p} (m : if i = 0 then p ∈ apPlaces (acoin 2 (o.rd 2).ans) else p = 0) : p ∈ P.want ω true (s i) := by
  refine ⟨(?_ : p < 2 ^ 10), h.new i, _, h.good, ?_⟩
  · split_ifs at m; exacts [(R.pl _).2 p m, by omega]
  · rw [h.pts, h.pt, h.pl]
    fin_cases i
    exacts [.inl ⟨rfl, m⟩, .inr ⟨.head _, m⟩, .inr ⟨.tail _ (.head _), m⟩]
end GdA
theorem GdA.raw (h : GdA P (P.eff ω) o s) (i) : ω (s i) = (o.rd i).ans := (P.eff_free (h.good.2.1 _ (s i).2 (by
  rw [h.pts, h.pt]; fin_cases i; exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]) (h.new i))).symm.trans (h.ans i)
def _root_.ByteValidator.Apx.Sp (o : Apx) (S : Str → Prop) (b : Body) : Prop := Path (Op S) 64 [64] ((o.rd 0).pt.drop 68) b.rt ∧
  (∀ i < 2, Path (Op S) 64 [64] ((o.rd (i + 1)).pt.drop 68) (b.m (i + 1))) ∧
  ∀ p ∈ apPlaces (acoin 2 (o.rd 2).ans), Path (Op S) 64 (64 :: (112 + 64 * (p / 16)) :: (down 4 p).map (64 * ·)) ((o.rd 0).pt.drop 68) (b.col p)
variable (P)
def finA (hm rt : Str) (f : ℕ → Str) (ms : List Str) (as : List Ans) : Prop := let co := acoin 0 as[0]! ++ acoin 1 as[1]!
  R.achk hm co rt ms[0]! ms[1]! → mA < (Core.U Ans).P (fun a => ∀ p ∈ apPlaces (acoin 2 a), R.akeep hm co ms[0]! ms[1]! p (f p)) →
  ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ sl rt 0 112 = lk hm k (vk z)
theorem _root_.ByteValidator.mA0 : 0 ≤ mA := by unfold mA; positivity
noncomputable def ifA (T : ℕ) : Ifn Ans T 2 (P.want' true) mA where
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
    refine ⟨fun i => ?_, fun p m => h.want R ((if_pos rfl).mpr (h.raw 2 ▸ m :))⟩
    obtain ⟨p, m⟩ := List.exists_mem_of_length_pos ((by decide : 0 < 37).trans_eq (R.pl (acoin 2 (o.1.rd 2).ans)).1.symm)
    by_cases e : i = 0
    exacts [⟨p, h.want R ((if_pos e).mpr m)⟩, ⟨0, h.want R ((if_neg e).mpr rfl)⟩]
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
  bad i Q f := Spoils (8 * mA) (fun _ _ => True) (finA R Q.1.1 Q.1.2 f) (2 - 1 - i) Q.2.1 Q.2.2
  small _ _ _ := le_of_mul_le_mul_left (spoils_small (mul_nonneg (by norm_num) mA0) _ _ _) (by norm_num)
  acc Q f a := ∀ p ∈ apPlaces (acoin 2 a), R.akeep Q.1.1 (acoin 0 Q.2.2[0]! ++ acoin 1 Q.2.2[1]!) Q.2.1[0]! Q.2.1[1]! p (f p)
  loc _ _ _ _ e h := fun p m => e p m ▸ h p m
end Play
end ByteValidator
