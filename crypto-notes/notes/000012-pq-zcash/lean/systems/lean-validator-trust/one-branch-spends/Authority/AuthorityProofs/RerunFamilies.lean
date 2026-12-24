import Authority.AuthorityProofs.JoinInterface
import Authority.AuthorityProofs.Fair
import Authority.AuthorityProofs.RewindingCore
/-! The two families of reruns, as instances of the rewinding theorem. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
theorem clear0 {x} {a a' : Ans} (e : a 0 = a' 0) (h : Game.clear x a = a) : Game.clear x a' = a' := funext fun j => by
  by_cases u : j = 0
  · subst u; have := congrFun h 0; simp only [Game.clear, e] at this ⊢; exact this
  · exact if_pos u
namespace Play
variable {W : Warden} {U T N : ℕ} (P : Play W U) {ω ω' : Tape T} {τ : Fin N → Tape T} {b : Bool}
noncomputable def ask (l : List Ans) : Pt := P.Γ.A.ask (P.effL l)
noncomputable def clr (b : Bool) : Pt → Ans → Ans := if b then fun _ a => a else Game.clear
def want' (b : Bool) (ω : Tape T) (j : Fin T) : Set ℕ := P.want (P.eff ω) b j
theorem pt_ask (ω : Tape T) (j) : pt P.ask ω j = P.Γ.pt (P.eff ω) j := by rw [Game.pt, ofFn_eff, effL_take]; rfl
theorem rerun_eq (ω : Tape T) (τ : Fin N → Tape T) (b j k) : P.rerun (P.eff ω) τ b j k = P.eff (Core.rerun P.ask (clr b) ω j (τ k)) := by
  cases b <;> exact (P.eff_splice ω _ j).trans (congrArg _ (funext fun i => by simp [Core.rerun, pt_ask, clr]))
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
theorem tab_rel (ω : Tape T) (p) : ∀ n, Core.tab P.ask ω n p = none ∧ P.Γ.G (P.eff ω) n p = none ∨
    ∃ j, Core.tab P.ask ω n p = some (ω j) ∧ P.Γ.G (P.eff ω) n p = some (P.eff ω j) ∧ P.Γ.pt (P.eff ω) j = p
  | 0 => .inl ⟨rfl, rfl⟩
  | n + 1 => by
    rw [Core.tab, Game.G, pt_ask]
    rcases tab_rel ω p n with ⟨x, y⟩ | ⟨j, x, y, z⟩ <;> rw [x, y]
    · by_cases u : P.Γ.pt (P.eff ω) n = p
      · by_cases l : n < T
        exacts [.inr ⟨⟨n, l⟩, by simp [u, l], by simp [u, l], u⟩, .inl (by simp [l])]
      · exact .inl (by simp [u])
    · exact .inr ⟨j, rfl, rfl, z⟩
def Unset (ω : Tape T) (o : Octet) : Prop := ∀ j < T, P.Γ.pt ω j ∈ o.pts → P.Γ.G ω j (P.Γ.pt ω j) = none → P.put ((List.ofFn ω).take j) = none
theorem eff_free {j : Fin T} (h : P.put ((List.ofFn (P.eff ω)).take j) = none) : P.eff ω j = ω j := by rw [eff_eq, h, mix_none]
variable {P}
theorem Fair.set (F : P.Fair) {j} (l : j < T) (h : P.put ((List.ofFn ω).take j) ≠ none) : ∃ n, P.Marks ω n ∧ FairAt (W.hm P.files) P.Y (P.Γ.G ω T) (P.Γ.pt ω j) n := by
  obtain ⟨_, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨n, h, -⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨n, ⟨j, l, h⟩, P.G_st ω T le_rfl ▸ F _ (_, n) ((P.ms_iff ω T le_rfl).2 ⟨j, l, Prod.ext rfl h⟩)⟩
variable (R : PartsGlue W P.Γ.c P.Γ.files P.Γ.r)
def finKeep (h : Hd) (f : ℕ → Str) (ms : List Str) (as : List Ans) : Prop := ∀ T : Finset ℕ,
  (∀ p ∈ T, p < 2 ^ 16 ∧ R.L.keep (R.L.ctx h.xs as) ms[0]! ms[5]! p (f p)) → mL < (Core.U Ans).P (fun a => R.L.ok h.xs 6 a ∧ ∀ p ∈ R.L.places a, p ∈ T) → R.L.chk h ms as →
  ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows W.toValidator T f) s → Kn s) →
  ∃ w s, RelSeat P.c Kn (fun k Y pc => pc = lk (W.hm P.files) k Y) h.xs[h.j]! (R.L.ports h.c1) (pcOf h.c1 h.rt) w s
def GdL (ω : Tape T) (o : Oc × (Fin 7 → Fin T)) : Prop := Gd (Γ := P.Γ) R.toParts (P.eff ω) o.1 o.2 ∧ P.Unset (P.eff ω) (R.L.pub o.1)
variable {R}
theorem GdL.free {o} (h : GdL R ω o) (i) : P.eff ω (o.2 i) = ω (o.2 i) := P.eff_free (h.2 _ (o.2 i).2 (by
  rw [h.1.pts, h.1.pt]; exact List.mem_map_of_mem (f := fun i => (o.1.rd i).pt) (List.mem_range.2 i.2)) (h.1.new i))
theorem GdL.ans {o} (h : GdL R ω o) (i) : ω (o.2 i) = o.1.an i := (h.free i).symm.trans (h.1.ans i)
theorem GdL.want {o} (h : GdL R ω o) {i : Fin 7} {p} (l : p < 2 ^ 16) (m : if i = 0 then p ∈ R.L.places (o.1.an 6) else p = 0) : p ∈ P.want' false ω (o.2 i) := by
  refine ⟨⟨l, (h.1.want l m).2.2.1⟩, h.1.new i, _, ⟨h.2, h.1.good⟩, ?_⟩
  rw [h.1.pts, h.1.pt]
  split_ifs at m with e
  · exact .inl ⟨e ▸ rfl, m⟩
  · refine .inr ⟨List.mem_map_of_mem (f := fun i => (o.1.rd i).pt) (l := (List.range 7).tail) ?_, m⟩
    revert i; decide
variable (R)
noncomputable def ifL (T : ℕ) : Iface Ans T (P.want' false) mL := let I := iface (Γ := P.Γ) R.toParts T
  { I with
    good := GdL R
    first := fun ω o i h => I.first (P.eff ω) o i h.1
    eight := fun ω o h => I.eight (P.eff ω) o h.1
    want_of := fun ω o h => by
      have k := R.L.places_ok (o.1.an 6)
      refine ⟨fun i => ?_, fun p m => h.want (k.2 p (h.ans 6 ▸ m :)) ((if_pos rfl).mpr (h.ans 6 ▸ m :))⟩
      obtain ⟨p, m⟩ := List.exists_mem_of_ne_nil _ k.1
      by_cases e : i = 0
      exacts [⟨p, h.want (k.2 p m) ((if_pos e).mpr m)⟩, ⟨0, h.want (by norm_num) ((if_neg e).mpr rfl)⟩]
    of_want := by
      rintro ω j p ⟨-, n, o, ⟨u, g⟩, x⟩
      obtain ⟨r, r1, m⟩ := (g : P.Γ.Good _ o).1
      obtain ⟨_, _, os, ⟨-, ok, -⟩, e, d, -⟩ := R.glue _ _ _ r1
      obtain ⟨o, mo, rfl⟩ := List.mem_map.1 (e ▸ m)
      obtain ⟨s, h⟩ := steps (Γ := P.Γ) (P := R.toParts) g ok (d o mo)
      rw [h.pts] at x
      rcases x with ⟨x, y⟩ | ⟨x, -⟩
      · exact ⟨(o, s), 0, ⟨h, u⟩, new_uniq ((h.pt 0).trans (Option.some.inj x)) (h.new 0) n, fun _ => (GdL.ans (o := (o, s)) ⟨h, u⟩ 6).symm ▸ y⟩
      · obtain ⟨i, a, b⟩ := (List.mem_map (f := fun i => (o.rd i).pt) (l := (List.range 7).tail)).1 x
        have : 0 < i ∧ i < 7 := by clear b; revert i; decide
        exact ⟨(o, s), ⟨i, this.2⟩, ⟨h, u⟩, new_uniq ((h.pt _).trans b) (h.new _) n, fun e => absurd (congrArg Fin.val e) this.1.ne'⟩
    Sp := fun ω => I.Sp (P.eff ω)
    opened := fun ω o h => I.opened (P.eff ω) o h.1
    Clean := fun ω => I.Clean (P.eff ω)
    Free := fun ω ω' => I.Free (P.eff ω) (P.eff ω')
    back := fun ω ω' o o' i i' c h h' e u => I.back (P.eff ω) (P.eff ω') o o' i i' c h.1 h'.1 e (P.eff_loc _ _ _ u)
    bind := fun ω ω' o o' i c b b' cl fr h h' e u m x x' => (I.bind (P.eff ω) (P.eff ω') o o' i c b b' cl fr h.1 h'.1 e (P.eff_loc _ _ _ u) m x x').imp_right
      fun t z p y y' => t z p ((h.free 6).symm ▸ y :) ((h'.free 6).symm ▸ y' :)
    bad := fun i Q f => Spoils mL (R.L.ok Q.1.xs) (finKeep R Q.1 f) (6 - 1 - i) Q.2.1 Q.2.2
    small := fun _ _ _ => spoils_small mL0 _ _ _ }
/-! Approvals. -/
structure GdA (ω : Tape T) (o : Apx) (s : Fin 3 → Fin T) : Prop where
  good : P.Good ω true o.pub
  der : ∃ x, Wf R.aty x ∧ apx (P.Γ.G ω T) R.aty x = some o
  pt : ∀ i, P.Γ.pt ω (s i) = (o.rd i).pt
  new : ∀ i, P.Γ.G ω (s i) (P.Γ.pt ω (s i)) = none
variable {R} {o o' : Apx} {s s' : Fin 3 → Fin T}
theorem asteps (a : P.Good ω true o.pub) {x} (w : Wf R.aty x) (d : apx (P.Γ.G ω T) R.aty x = some o) : ∃ s, GdA R ω o s := by
  choose s _ u _ y using fun i : Fin 3 => tab_src (G_eq ω T ▸ ((apx_spec d).2.2 i i.2).choose_spec.2.1 : Core.tab P.Γ.A.ask ω T _ = _)
  exact ⟨s, a, ⟨x, w, d⟩, u, fun i => by rw [G_eq]; exact (congrArg _ (u i)).trans (y i)⟩
theorem _root_.ByteValidator.Apx.pt_eq (o : Apx) (i) : o.pub.pts.getD i [] = (o.rd i).pt := List.getD_map (f := Rnd.pt) (d := default) ..
theorem _root_.ByteValidator.Apx.dp_eq (o : Apx) (i) : o.pub.deps.getD i [] = (o.rd i).deps := List.getD_map (f := Rnd.deps) (d := default) ..
theorem ac_cut {g aty x} (d : apx g aty x = some o) : o.ac.take 1232 = acoin 0 (o.rd 0).ans ++ acoin 1 (o.rd 1).ans ∧ o.ac.drop 1232 = acoin 2 (o.rd 2).ans := by
  have e : o.ac = acoin 0 (o.rd 0).ans ++ acoin 1 (o.rd 1).ans ++ acoin 2 (o.rd 2).ans := by rw [Apx.ac, (apx_spec d).2.1]; simp [List.zipIdx]
  have l : (acoin 0 (o.rd 0).ans ++ acoin 1 (o.rd 1).ans).length = 1232 := by simp [acoin, out_len]
  rw [e]; exact ⟨List.take_left' l, List.drop_left' l⟩
namespace GdA
variable (h : GdA R ω o s)
include h
theorem pts : o.pub.pts = [(o.rd 0).pt, (o.rd 1).pt, (o.rd 2).pt] := h.der.elim fun _ d => congrArg (List.map Rnd.pt) (apx_spec d.2).2.1
theorem pl (p) : p ∈ o.pub.places ↔ p ∈ apPlaces (acoin 2 (o.rd 2).ans) := h.der.elim fun _ d => (ac_cut d.2).2 ▸ .rfl
theorem ans (i : Fin 3) : ω (s i) = (o.rd i).ans := by
  obtain ⟨_, -, x⟩ := h.der
  have a := ((apx_spec x).2.2 i i.2).choose_spec.2.1
  have b := h.new i
  rw [G_eq] at a b
  exact Option.some.inj ((tab_mono (s i).2 (tab_new b)).symm.trans ((congrArg _ (h.pt i)).trans a))
theorem dep (i : Fin 3) (p) (m : p ∈ (o.rd i).deps) : P.Γ.G ω (s i) p ≠ none := h.good.2.2.1 i (s i) (by
  have b := h.new i
  rw [G_eq] at b ⊢
  rw [Apx.pt_eq, ← h.pt i]
  exact fun e => nomatch e.symm.trans (tab_new b)) p (by rwa [Apx.dp_eq])
theorem lt (i : Fin 3) (l : 0 < i.1) : s 0 < s i := by
  obtain ⟨_, -, x⟩ := h.der
  have a := h.dep i _ (add_sub (apx_spec x).2.2 (j := 1) l i.2 (.head _))
  have b := h.new 0
  rw [G_eq] at a b
  exact not_le.1 fun c => a ((tab_ne c a).symm.trans ((congrArg _ (h.pt 0).symm).trans b))
theorem back (h' : GdA R ω' o' s') (c : Clean P.Γ.A.ask ω) {i i'} (e : s i = s' i') (u : Same (s i) ω ω') :
    i = i' ∧ (∀ j ≤ i.1, (o.rd j).pt = (o'.rd j).pt) ∧ ∀ j < i.1, (o.rd j).ans = (o'.rd j).ans := by
  obtain ⟨_, w, x⟩ := h.der
  obtain ⟨_, w', x'⟩ := h'.der
  refine (aback (c.inj (s i)) (apx_spec x).2.2 (apx_spec x').2.2 w w' i.2 i'.2 (fun p m => ?_) (fun p m => ?_)
    ((h.pt i).symm.trans (u.pt.trans (e ▸ h'.pt i')))).imp_left Fin.ext
  · rw [G_eq]; exact (tab_ne (s i).2.le (G_eq ω _ ▸ h.dep i p m)).symm
  · rw [G_eq, u.tab, e]; exact (tab_ne (s' i').2.le (G_eq ω' _ ▸ h'.dep i' p m)).symm
theorem want {i : Fin 3} {p} (m : if i = 0 then p ∈ apPlaces (acoin 2 (o.rd 2).ans) else p = 0) : p ∈ P.want ω true (s i) := by
  refine ⟨(?_ : p < 2 ^ 10), h.new i, _, h.good, ?_⟩
  · split_ifs at m; exacts [((R.pl _).2 p).2 m, by omega]
  · rw [h.pts, h.pt, h.pl]
    fin_cases i
    exacts [.inl ⟨rfl, m⟩, .inr ⟨.head _, m⟩, .inr ⟨.tail _ (.head _), m⟩]
end GdA
theorem GdA.raw (h : GdA R (P.eff ω) o s) (i) : ω (s i) = (o.rd i).ans := (P.eff_free (h.good.1 _ (s i).2 (by
  rw [h.pts, h.pt]; fin_cases i; exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]) (h.new i))).symm.trans (h.ans i)
def _root_.ByteValidator.Apx.Sp (o : Apx) (S : Str → Prop) (b : Body) : Prop := Path (Op S) 64 [64] ((o.rd 0).pt.drop 68) b.rt ∧
  (∀ i < 2, Path (Op S) 64 [64] ((o.rd (i + 1)).pt.drop 68) (b.m (i + 1))) ∧
  ∀ p ∈ apPlaces (acoin 2 (o.rd 2).ans), Path (Op S) 64 (64 :: (112 + 64 * (p / 16)) :: (down 4 p).map (64 * ·)) ((o.rd 0).pt.drop 68) (b.col p)
variable (R)
def finA (rt : Str) (f : ℕ → Str) (ms : List Str) (as : List Ans) : Prop := let co := acoin 0 as[0]! ++ acoin 1 as[1]!
  R.ap.chk co rt ms[0]! ms[1]! → mA < (Core.U Ans).P (fun a => ∀ p ∈ apPlaces (acoin 2 a), R.ap.keep co ms[0]! ms[1]! p (f p)) →
  ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ sl rt 0 112 = lk (W.hm P.files) k (vk z)
theorem _root_.ByteValidator.mA0 : 0 ≤ mA := by unfold mA; positivity
noncomputable def ifA (T : ℕ) : Ifn Ans T 2 (P.want' true) mA where
  Oct := Apx × (Fin 3 → Fin T)
  Grp := Unit
  Body := Body
  Col := Str
  Pre := Str × List Str × List Ans
  c0 := []
  good ω o := GdA R (P.eff ω) o.1 o.2
  step _ o := o.2
  gs _ _ := {()}
  pos a := {p | p ∈ apPlaces (acoin 2 a)}
  first _ _ i h := (Nat.eq_zero_or_pos i).elim (fun e => by rw [show i = 0 from Fin.ext e]) fun l => (h.lt i l).le
  eight _ _ _ := le_rfl
  want_of ω o h := by
    refine ⟨fun i => ?_, fun p m => h.want ((if_pos rfl).mpr (h.raw 2 ▸ m :))⟩
    obtain ⟨p, m⟩ := List.exists_mem_of_length_pos ((by decide : 0 < 37).trans_eq (R.pl (acoin 2 (o.1.rd 2).ans)).1.symm)
    by_cases e : i = 0
    exacts [⟨p, h.want ((if_pos e).mpr m)⟩, ⟨0, h.want ((if_neg e).mpr rfl)⟩]
  of_want := by
    rintro ω j p ⟨-, n, o, g, x⟩
    obtain ⟨_, _, ⟨⟨r, r1, -⟩, -⟩, -⟩ := g.2.2.2.1
    obtain ⟨_, o, w, d, rfl⟩ := R.apps _ _ (fun e => nomatch e.symm.trans r1) o g.2.1
    obtain ⟨s, h⟩ := asteps g w d
    rw [h.pts, h.pl] at x
    rcases x with ⟨x, y⟩ | ⟨x, -⟩
    · exact ⟨(o, s), 0, h, new_uniq ((h.pt 0).trans (Option.some.inj x)) (h.new 0) n, fun _ => (h.raw 2).symm ▸ y⟩
    · rcases List.mem_pair.1 x with x | x
      exacts [⟨(o, s), 1, h, new_uniq ((h.pt 1).trans x.symm) (h.new _) n, nofun⟩, ⟨(o, s), 2, h, new_uniq ((h.pt 2).trans x.symm) (h.new _) n, nofun⟩]
  Sp ω o _ b := o.1.Sp (P.Γ.Known (P.eff ω)) b
  opened ω o h _ _ := by
    obtain ⟨-, -, ⟨m1, a1⟩, ⟨m2, a2⟩, a⟩ := h.good.2
    simp only [Sub, h.pl, Apx.pt_eq] at a a1 a2
    choose! col a using a
    obtain ⟨p, m⟩ := List.exists_mem_of_length_pos ((by decide : 0 < 37).trans_eq (R.pl (acoin 2 (o.1.rd 2).ans)).1.symm)
    obtain ⟨rt, y⟩ := path_pre (os := [64]) (a p m)
    exact ⟨⟨[], rt, fun i => if i = 1 then m1 else m2, col⟩, y, fun i l => by interval_cases i; exacts [a1, a2], a⟩
  col := Body.col
  pre _ o _ b i := (b.rt, b.ms i, (List.range i).map fun j => (o.1.rd j).ans)
  Clean ω := Clean P.Γ.A.ask (P.eff ω)
  Free ω ω' := ¬ Pair (·.take 60) fun s => P.Γ.Known (P.eff ω) s ∨ P.Γ.Known (P.eff ω') s
  back ω ω' o o' i i' c h h' e u := by
    replace u := P.eff_loc _ _ _ u
    obtain ⟨rfl, b, -⟩ := h.back h' c e u
    refine ⟨rfl, rfl, (Nat.eq_zero_or_pos i).elim (fun z => by rwa [show i = 0 from Fin.ext z] at e) fun l => ?_⟩
    have v := u.mono ((h'.lt i l).trans_eq e.symm).le
    have w := h'.new 0
    rw [G_eq, ← v.tab, ← G_eq, show P.Γ.pt (P.eff ω') _ = P.Γ.pt (P.eff ω) _ from v.pt.symm] at w
    exact new_uniq ((h.pt 0).trans ((b 0 (Nat.zero_le _)).trans ((h'.pt 0).symm.trans v.pt.symm))) (h.new 0) w
  bind ω ω' o o' i c b b' cl fr h h' e u _ x x' := by
    obtain ⟨-, a2, a3⟩ := h.back h' cl e (P.eff_loc _ _ _ u)
    refine ⟨Prod.ext (path_uniq fr x.1 (a2 0 i.1.zero_le ▸ x'.1 :)) (Prod.ext (List.map_congr_left fun j m => ?_) (List.map_congr_left fun j m => a3 j (List.mem_range.1 m))),
      fun _ p m m' => path_uniq fr (x.2.2 p (h.raw 2 ▸ m :)) (a2 0 i.1.zero_le ▸ x'.2.2 p (h'.raw 2 ▸ m' :) :)⟩
    have := List.mem_range.1 m
    exact path_uniq fr (x.2.1 j (by omega)) (a2 (j + 1) this ▸ x'.2.1 j (by omega) :)
  bad i Q f := Spoils (8 * mA) (fun _ _ => True) (finA R Q.1 f) (2 - 1 - i) Q.2.1 Q.2.2
  small _ _ _ := le_of_mul_le_mul_left (spoils_small (mul_nonneg (by norm_num) mA0) _ _ _) (by norm_num)
  acc Q f a := ∀ p ∈ apPlaces (acoin 2 a), R.ap.keep (acoin 0 Q.2.2[0]! ++ acoin 1 Q.2.2[1]!) Q.2.1[0]! Q.2.1[1]! p (f p)
  loc _ _ _ _ e h := fun p m => e p m ▸ h p m
end Play
end ByteValidator
