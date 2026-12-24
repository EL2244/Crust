import Validator.ValidatorProofs.GOct
import Validator.ValidatorProofs.Clash
/-! The join: Supply from Parts. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems ByteValidator.Core CallFormat
section paths
variable {S S' W : Str → Prop}
abbrev Op (S : Str → Prop) (d s : Str) : Prop := S s ∧ 60 ≤ d.length ∧ d <+: H s
theorem path_mono (h : ∀ s, S s → S' s) : ∀ {os d s}, Path (Op S) 64 os d s → Path (Op S') 64 os d s
  | [], _, _, x => ⟨h _ x.1, x.2⟩
  | _ :: _, _, _, ⟨s', x, y⟩ => ⟨s', ⟨h _ x.1, x.2⟩, path_mono h y⟩
theorem path_pre {os' s} : ∀ {os d}, Path (Op S) 64 (os ++ os') d s → ∃ s', Path (Op S) 64 os d s'
  | [], _, x => by cases os'; exacts [⟨_, x⟩, x.imp fun _ => And.left]
  | _ :: _, _, ⟨s', x, y⟩ => (path_pre y).imp fun _ z => ⟨s', x, z⟩
theorem path_uniq (n : ¬ Pair (·.take 60) fun s => S s ∨ S' s) : ∀ {os d s s'}, Path (Op S) 64 os d s → Path (Op S') 64 os d s' → s = s' := by
  have k : ∀ {d s s'}, Op S d s → Op S' d s' → s = s' := fun ⟨a, l, t, e⟩ ⟨a', _, t', e'⟩ => not_not.1 fun x => n ⟨_, _, .inl a, .inr a', x, by
    dsimp only; rw [← e, ← e', List.take_append_of_le_length l, List.take_append_of_le_length l]⟩
  intro os
  induction os with
  | nil => exact k
  | cons _ _ ih => rintro _ _ _ ⟨_, x, y⟩ ⟨_, x', y'⟩; exact ih y (k x x' ▸ y')
theorem Octet.Sp.mono {o : Octet} {j b} (h : ∀ s, S s → S' s) (x : o.Sp S j b) : o.Sp S' j b :=
  ⟨path_mono h x.1, path_mono h x.2.1, fun i l => path_mono h (x.2.2.1 i l), fun p m => path_mono h (x.2.2.2 p m)⟩
theorem under_eq {o o' : Octet} {i} (e : o.pts.getD i [] = o'.pts.getD i []) : o.Under S i = o'.Under S i := by
  funext g os; rw [Octet.Under, Octet.Under, e]
theorem under_pre {o : Octet} {i g os os' s} (h : o.Under S i g (os ++ os') s) : ∃ s', o.Under S i g os s' := by
  rw [Octet.Under, ← List.append_assoc] at h; exact path_pre h
theorem Pair.mono {g : Str → Str} (h : ∀ s, S s → S' s) : Pair g S → Pair g S' := fun ⟨s, s', a, b, c⟩ => ⟨s, s', h _ a, h _ b, c⟩
end paths
variable {V : Validator} {Γ : Game V} {T N : ℕ} {ω ω' : Tape T}
theorem G_eq (ω : Tape T) : ∀ n, Γ.G ω n = Core.tab Γ.A.ask ω n
  | 0 => rfl
  | n + 1 => funext fun p => by rw [Game.G, Core.tab, G_eq ω n]; congr
theorem new_uniq {j j' : Fin T} (e : Γ.pt ω j = Γ.pt ω j') (a : Γ.G ω j (Γ.pt ω j) = none) (b : Γ.G ω j' (Γ.pt ω j') = none) : j = j' := by
  have k : ∀ {j j' : Fin T}, Γ.pt ω j = Γ.pt ω j' → Γ.G ω j (Γ.pt ω j) = none → Γ.G ω j' (Γ.pt ω j') = none → ¬ j < j' := fun e a b l => by
    rw [G_eq] at a b; rw [← e] at b; exact Option.some_ne_none _ ((tab_mono l (tab_new a)).symm.trans b)
  exact le_antisymm (not_lt.1 (k e.symm b a)) (not_lt.1 (k e a b))
variable (P : Parts V Γ.c Γ.files Γ.r)
/-- A good octet, with the steps of its points. -/
structure Gd (ω : Tape T) (o : Oc) (s : Fin 7 → Fin T) : Prop where
  good : Γ.Good ω (P.L.pub o)
  pid : Γ.c.pid.length = 31
  der : P.L.Der P.so (Γ.G ω T) o
  pt : ∀ i, Γ.pt ω (s i) = (o.rd i).pt
  new : ∀ i, Γ.G ω (s i) (Γ.pt ω (s i)) = none
variable {P} {o o' : Oc} {s s' : Fin 7 → Fin T}
theorem Leaf.Der.is {g} (h : P.L.Der P.so g o) : ∃ x no, Is g o x no := h.1.elim fun _ ⟨_, e⟩ => ⟨_, _, (octet_is e).2⟩
theorem steps (a : Γ.Good ω (P.L.pub o)) (b : Γ.c.Ok) (d : P.L.Der P.so (Γ.G ω T) o) : ∃ s, Gd P ω o s := by
  obtain ⟨_, _, h⟩ := d.is
  choose s _ x _ y using fun i : Fin 7 => tab_src (G_eq ω T ▸ (h.stp i i.2).choose_spec.2.1 : Core.tab Γ.A.ask ω T _ = _)
  exact ⟨s, a, b.pid, d, x, fun i => by rw [G_eq]; exact (congrArg _ (x i)).trans (y i)⟩
namespace Gd
variable (h : Gd P ω o s)
include h
theorem ans (i : Fin 7) : ω (s i) = o.an i := by
  obtain ⟨_, _, x⟩ := h.der.is
  have a := (x.stp i i.2).choose_spec.2.1
  have b := h.new i
  rw [G_eq] at a b
  exact Option.some.inj ((tab_mono (s i).2 (tab_new b)).symm.trans ((congrArg _ (h.pt i)).trans (a.trans (congrArg _ (o.an_eq i).symm))))
theorem dep (i : Fin 7) (p) (m : p ∈ (o.rd i).deps) : Γ.G ω (s i) p ≠ none := h.good.2.1 i (s i) (by
  have b := h.new i
  rw [G_eq] at b ⊢
  rw [Leaf.pub, Oc.pt_eq, ← h.pt i]
  exact fun e => nomatch e.symm.trans (tab_new b)) p (by rwa [Leaf.pub, Oc.dp_eq])
theorem lt (i : Fin 7) (l : 0 < i.1) : s 0 < s i := by
  obtain ⟨_, _, x⟩ := h.der.is
  have a := h.dep i _ (dd_sub x.stp (j := 1) l i.2 (.head _))
  have b := h.new 0
  rw [G_eq] at a b
  exact not_le.1 fun c => a ((tab_ne c a).symm.trans ((congrArg _ (h.pt 0).symm).trans b))
theorem back (h' : Gd P ω' o' s') (c : Clean Γ.A.ask ω) {i i'} (e : s i = s' i') (u : Same (s i) ω ω') :
    i = i' ∧ o.bare = o'.bare ∧ (∀ j ≤ i.1, (o.rd j).pt = (o'.rd j).pt) ∧ ∀ j < i.1, o.an j = o'.an j := by
  obtain ⟨_, _, x⟩ := h.der.is
  obtain ⟨_, _, x'⟩ := h'.der.is
  refine (CallFormat.back h.pid (c.inj (s i)) x x' h.der.2.1 h'.der.2.1 i.2 i'.2 (fun p m => ?_) (fun p m => ?_)
    ((h.pt i).symm.trans (u.pt.trans (e ▸ h'.pt i')))).imp_left Fin.ext
  · rw [G_eq]; exact (tab_ne (s i).2.le (G_eq ω _ ▸ h.dep i p m)).symm
  · rw [G_eq, u.tab, e]; exact (tab_ne (s' i').2.le (G_eq ω' _ ▸ h'.dep i' p m)).symm
theorem pts : (P.L.pub o).pts = (List.range 7).map fun i => (o.rd i).pt := by
  obtain ⟨_, _, x⟩ := h.der.is
  exact List.ext_getElem (by simp [Leaf.pub, Oc.pub, x.len.2]) fun i a b => by
    rw [List.getElem_map, List.getElem_range]; exact (List.getD_eq_getElem _ _ a).symm.trans (o.pt_eq _ _ i)
theorem want {i : Fin 7} {p} (l : p < 2 ^ 16) (m : if i = 0 then p ∈ P.L.places (o.an 6) else p = 0) : p ∈ Γ.want ω (s i) := by
  obtain ⟨_, _, x⟩ := h.der.is
  refine ⟨l, h.new i, ?_, _, h.good, ?_⟩
  · rw [h.pt, h.ans, Oc.an_eq]; exact clear_iff (x.digest i.2).2 i.2 (x.stp i i.2).choose_spec.2.2.1
  · rw [h.pts, h.pt]
    split_ifs at m with e
    · exact .inl ⟨e ▸ rfl, m⟩
    · refine .inr ⟨List.mem_map_of_mem (f := fun i => (o.rd i).pt) (l := (List.range 7).tail) ?_, m⟩
      revert i; decide
end Gd
variable (P)
def Leaf.fin {c fl} (L : Leaf V c fl) (h : Hd) (f : ℕ → Str) (ms : List Str) (as : List Ans) : Prop := ∀ T : Finset ℕ,
  (∀ p ∈ T, p < 2 ^ 16 ∧ L.keep (L.ctx h.xs as) ms[0]! ms[5]! p (f p)) → mL < (U Ans).P (fun a => L.ok h.xs 6 a ∧ ∀ p ∈ L.places a, p ∈ T) → L.chk h ms as →
  ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows V T f) s → Kn s) → ∃ w, Rel c Kn h.xs[h.j]! (L.ports h.c1) w
theorem mL0 : 0 ≤ mL := by unfold mL; positivity
noncomputable def iface (T : ℕ) : Iface Ans T (fun ω j => Γ.want ω j) mL where
  Oct := Oc × (Fin 7 → Fin T)
  Grp := ℕ
  Body := Body
  Col := Str
  Pre := Hd × List Str × List Ans
  c0 := []
  good ω o := Gd P ω o.1 o.2
  step _ o := o.2
  gs _ o := range o.1.xs.length
  pos a := {p | p ∈ P.L.places a}
  first _ _ i h := (Nat.eq_zero_or_pos i).elim (fun e => by rw [show i = 0 from Fin.ext e]) fun l => (h.lt i l).le
  eight _ _ h := h.der.is.elim fun _ ⟨_, x⟩ => (card_range _).trans_le (x.len.1.trans_le (min_le_left _ _))
  want_of ω o h := by
    have k := P.L.places_ok (o.1.an 6)
    refine ⟨fun i => ?_, fun p m => h.want (k.2 p (h.ans 6 ▸ m :)) ((if_pos rfl).mpr (h.ans 6 ▸ m :))⟩
    obtain ⟨p, m⟩ := List.exists_mem_of_ne_nil _ k.1
    by_cases e : i = 0
    exacts [⟨p, h.want (k.2 p m) ((if_pos e).mpr m)⟩, ⟨0, h.want (by norm_num) ((if_neg e).mpr rfl)⟩]
  of_want := by
    rintro ω j p ⟨-, n, -, o, g, x⟩
    obtain ⟨R, r, m⟩ := g.1
    obtain ⟨_, _, os, ⟨-, ok, -⟩, e, d, -⟩ := P.glue _ _ _ r
    obtain ⟨o, mo, rfl⟩ := List.mem_map.1 (e ▸ m)
    obtain ⟨s, h⟩ := steps g ok (d o mo)
    rw [h.pts] at x
    rcases x with ⟨x, y⟩ | ⟨x, -⟩
    · exact ⟨(o, s), 0, h, new_uniq ((h.pt 0).trans (Option.some.inj x)) (h.new 0) n, fun _ => (h.ans 6).symm ▸ y⟩
    · obtain ⟨i, a, b⟩ := (List.mem_map (f := fun i => (o.rd i).pt) (l := (List.range 7).tail)).1 x
      have : 0 < i ∧ i < 7 := by clear b; revert i; decide
      exact ⟨(o, s), ⟨i, this.2⟩, h, new_uniq ((h.pt _).trans b) (h.new _) n, fun e => absurd (congrArg Fin.val e) this.1.ne'⟩
  Sp ω o c b := (P.L.pub o.1).Sp (Γ.Known ω) c b
  opened ω o h c m := by
    obtain ⟨a, b⟩ := h.good.2.2 c (mem_range.1 m)
    choose! col a using a
    choose! ms b using b
    obtain ⟨p, u⟩ := List.exists_mem_of_ne_nil _ (P.L.places_ok (o.1.an 6)).1
    obtain ⟨c1, x⟩ := under_pre (os := []) (a p u)
    obtain ⟨rt, y⟩ := under_pre (os := [1760]) (a p u)
    exact ⟨⟨c1, rt, fun i => ms (i - 1), col⟩, x, y, b, a⟩
  col := Body.col
  pre _ o c b i := (⟨o.1.bare, c, b.c1, b.rt⟩, b.ms i, (List.range i).map o.1.an)
  Clean := Clean Γ.A.ask
  Free ω ω' := ¬ Pair (·.take 60) fun s => Γ.Known ω s ∨ Γ.Known ω' s
  back ω ω' o o' i i' c h h' e u := by
    obtain ⟨rfl, a, b, -⟩ := h.back h' c e u
    refine ⟨rfl, congrArg _ (by simpa [Oc.bare] using congrArg List.length a), (Nat.eq_zero_or_pos i).elim (fun z => by rwa [show i = 0 from Fin.ext z] at e) fun l => ?_⟩
    have v := u.mono ((h'.lt i l).trans_eq e.symm).le
    have w := h'.new 0
    rw [G_eq, ← v.tab, ← G_eq, show Γ.pt ω' _ = Γ.pt ω _ from v.pt.symm] at w
    exact new_uniq ((h.pt 0).trans ((b 0 (Nat.zero_le _)).trans ((h'.pt 0).symm.trans v.pt.symm))) (h.new 0) w
  bind ω ω' o o' i c b b' cl fr h h' e u _ x x' := by
    obtain ⟨-, a1, a2, a3⟩ := h.back h' cl e u
    have k : ∀ j ≤ i.1, ∀ {os s s'}, (P.L.pub o.1).Under (Γ.Known ω) j c os s → (P.L.pub o'.1).Under (Γ.Known ω') j c os s' → s = s' :=
      fun j l _ _ _ y y' => path_uniq fr y (under_eq ((o'.1.pt_eq _ _ j).trans ((a2 j l).symm.trans (o.1.pt_eq _ _ j).symm)) ▸ y' :
        (P.L.pub o.1).Under (Γ.Known ω') j c _ _)
    refine ⟨Prod.ext (by rw [a1, k 0 i.1.zero_le x.1 x'.1, k 0 i.1.zero_le x.2.1 x'.2.1]) (Prod.ext (List.map_congr_left fun j m => ?_)
      (List.map_congr_left fun j m => a3 j (List.mem_range.1 m))), fun _ p m m' => k 0 i.1.zero_le (x.2.2.2 p (h.ans 6 ▸ m :)) (x'.2.2.2 p (h'.ans 6 ▸ m' :))⟩
    have := List.mem_range.1 m
    exact k _ this (x.2.2.1 j (by omega)) (x'.2.2.1 j (by omega))
  bad i Q f := Spoils mL (P.L.ok Q.1.xs) (P.L.fin Q.1 f) (6 - 1 - i) Q.2.1 Q.2.2
  small _ _ _ := spoils_small mL0 _ _ _
  acc Q f a := P.L.ok Q.1.xs 6 a ∧ ∀ p ∈ P.L.places a, P.L.keep (P.L.ctx Q.1.xs Q.2.2) Q.2.1[0]! Q.2.1[5]! p (f p)
  loc _ _ _ _ e h := ⟨h.1, fun p m => e p m ▸ h.2 p m⟩
/-- On one run and tape. -/
theorem point (led : Ledger) {τ : Fin N → Tape T} (b : Γ.Broken ω) (inv : P.I T (Γ.G ω T)) (cl : Clean Γ.A.ask ω)
    (nf : ¬ (iface P T).Fail Γ.A.ask Game.clear ω τ) (ns : ¬ Γ.Short ω) : Γ.Wide ω τ := by
  by_contra nw
  obtain ⟨R, r⟩ := Option.ne_none_iff_exists'.1 b.1
  obtain ⟨ch, ys, os, ⟨pa, ok, va⟩, e, d, cov, sh⟩ := P.glue _ _ _ r
  have kn : ∀ s, Spelled 3 (fun a => ∃ z ∈ R.seals, z.Read V (Γ.G ω T) a) s → Γ.Known ω s := fun s x => ⟨R, r, .inr x⟩
  refine (not_or.2 (led _ ch ys _ (fun s => (∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s) ∨ Spelled 0 (Γ.Row ω τ) s) (Γ.Known ω) ok va (b.2 ch pa).1
    (fun y my x mx => ?_) (fun s x => ⟨.inl ⟨ω, .inl rfl, R, r, .inl ⟨ch, pa, x⟩⟩, R, r, .inl ⟨ch, pa, x⟩⟩) (fun ⟨s, s', x, y, z, u⟩ => nw ⟨s, s', x, y, z, by
      simpa [List.take_take] using congrArg (List.take 60) u⟩) ns)) (b.2 ch pa).2
  obtain ⟨o, mo, mx⟩ := cov y my x mx
  obtain ⟨j, l, rfl⟩ := List.getElem_of_mem mx
  have : Nonempty Body := ⟨⟨[], [], fun _ => [], fun _ => []⟩⟩
  choose! β b1 b2 b3 b4 using sh T inv o mo
  replace b1 := fun j l => (b1 j l).mono kn
  obtain ⟨_, _, is⟩ := (d o mo).is
  have g : Γ.Good ω (P.L.pub o) := ⟨⟨R, r, e ▸ List.mem_map_of_mem mo⟩, fun i n u p m => by
    rw [Leaf.pub, Oc.pt_eq, G_eq] at u
    rw [Leaf.pub, Oc.dp_eq] at m
    rw [G_eq]
    exact early (G_eq ω T ▸ cl.ord :) is (d o mo).2.1 i p m n u, fun j l => ⟨fun p m => ⟨_, (b1 j l).2.2.2 p m⟩, fun i u => ⟨_, (b1 j l).2.2.1 i u⟩⟩⟩
  obtain ⟨s, h⟩ := steps g ok (d o mo)
  have okk := (d o mo).2.2
  obtain ⟨f, nb, big, src⟩ : (iface P T).Known Γ.A.ask Game.clear ω τ (o, s) j (β j) := not_not.1 fun n => nf ⟨cl, fun j k l x => nw (x.mono fun s y =>
    .inl (y.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr ⟨j, k, l, rfl⟩, ·⟩))), (o, s), β, h, fun c m => ⟨b1 c (mem_range.1 m),
      (h.ans 6).symm ▸ ⟨okk 6 (by decide), b3 c (mem_range.1 m)⟩⟩, j, mem_range.2 l, n⟩
  let S := Γ.cover ω τ (s 0) (Γ.reads ω τ (s 0))
  let k := fun p => P.L.keep (P.L.ctx o.bare o.six) ((β j).m 1) ((β j).m 6) p (f p)
  obtain ⟨w, rel⟩ := (P.L.know ⟨o.bare, j, (β j).c1, (β j).rt⟩ f).run (fun i => (β j).m (i + 1)) o.an (fun i u => okk i (by omega))
    (fun i u => h.ans ⟨i, by omega⟩ ▸ nb ⟨i, by omega⟩ fun e => u.ne (congrArg Fin.val e)) {p ∈ range (2 ^ 16) | p ∈ S ∧ k p}
    (fun p m => ⟨mem_range.1 (mem_filter.1 m).1, (mem_filter.1 m).2.2⟩) (big.trans_le (Law.P_mono _ fun a x => ⟨x.2.1, fun p m =>
      mem_filter.2 ⟨mem_range.2 ((P.L.places_ok a).2 p m), x.1 m, x.2.2 p m⟩⟩)) (b2 j l)
    (fun s => (∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s) ∨ Spelled 0 (Γ.Row ω τ) s) fun _ x => .inr fun a m =>
      ⟨_, s 0, j, _, _, f, g, by rw [h.pts, h.pt]; rfl, (b1 j l).2.2.1 0 (by decide), (b1 j l).2.2.1 5 (by decide), fun p u => by
        obtain ⟨k, v, o', b', h', e', x, y, z⟩ := src p u
        refine ⟨_, .inr ⟨s 0, k, v, rfl⟩, ?_⟩
        have := x.2.2.2 p (h'.ans 6 ▸ y :)
        rw [Octet.Col, under_eq (o := P.L.pub o'.1) (o' := P.L.pub o) ((o'.1.pt_eq _ _ 0).trans ((h'.pt 0).symm.trans ((congrArg (fun t : Fin T => Γ.pt _ t) e').trans
          ((same_rerun ω (s 0) (τ k)).pt.symm.trans ((h.pt 0).trans (o.pt_eq _ _ 0).symm)))))] at this
        exact z ▸ this, by
        have := x a m
        rwa [show ((({p ∈ range (2 ^ 16) | p ∈ S ∧ k p} : Finset ℕ)) : Set ℕ) = {p ∈ S | V.keep Γ.files (P.L.pub o) ((β j).m 1) ((β j).m 6) p (f p)} from
          Set.ext fun p => by
            rw [P.L.keep_eq, mem_coe, mem_filter]
            exact and_iff_right_of_imp fun ⟨⟨_, _, u⟩, _⟩ => mem_range.2 u.1] at this⟩
  have t := b4 j l
  rw [getElem!_pos o.xs j l] at t
  rw [show (o.bare)[j]! = o.xs[j].bare by simp [Oc.bare, l]] at rel
  exact ⟨_, w, ⟨fun i u => (t.n0 i u).imp_left (kn _), fun v i u => (t.n1 v i u).imp_left (kn _), t.a.imp_left (kn _), t.a'.imp_left (kn _)⟩, {rel with}⟩
theorem reads_le (Γ : Game V) : (U (Tape T)).E (fun ω => (U (Fin N → Tape T)).E fun τ => ∑ j, (Γ.reads ω τ j : ℝ)) ≤ T / 4 :=
  (cost (ask := Γ.A.ask) (want := fun ω j => Γ.want ω j) (ℓ := fun _ => 2 ^ 16) (c := 1 / 4) clear_law (fun _ => Law.P_nonneg _ _)
    (fun _ _ _ m => ⟨m.2.2.1, m.1⟩) fun p => (mul_le_mul_of_nonneg_right (clear_few p) (Nat.cast_nonneg _)).trans (by norm_num)).trans_eq (by ring)
include P in
theorem one (led : Ledger) (N0 : 0 < N) : let μ := U (Tape T × (Fin N → Tape T)); μ.P (fun z => Γ.Broken z.1) ≤
    T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + T / (4 * N) + μ.P (fun z => Γ.Short z.1) + μ.P fun z => Γ.Wide z.1 z.2 := by
  intro μ
  have fst : ∀ E : Tape T → Prop, μ.P (fun z => E z.1) = (U (Tape T)).P E := fun E => (E_pair _).trans (Law.E_congr _ fun ω => Law.E_const _ (ind (E ω)))
  have a := (fst _).trans_le ((keeps (ask := Γ.A.ask) P.I P.start P.old (fun _ => by positivity) P.new).trans
    (sum_le_card_nsmul _ _ (1 / 2 ^ 133 + (4 * T + 3) / 2 ^ 256 : ℝ) fun j _ => by have : (j.1 : ℝ) ≤ T := Nat.cast_le.2 j.2.le; gcongr))
  have b := (fst _).trans_le (clean_le Γ.A.ask)
  have c := (iface P T).bound (ask := Γ.A.ask) (clear := Game.clear) mL0 N0 (reads_le Γ)
  have := (μ.P_mono (A := fun z => Γ.Broken z.1) fun z x => by_contra fun n => by
    simp only [not_or, not_not] at n
    exact n.2 (point P led x (not_not.1 fun y => n.1.1.1.1 ⟨T, le_rfl, G_eq z.1 T ▸ y⟩) n.1.1.1.2 n.1.1.2 n.1.2)).trans ((μ.P_or _ fun z => Γ.Wide z.1 z.2).trans
    (add_le_add ((μ.P_or _ fun z => Γ.Short z.1).trans (add_le_add ((μ.P_or _ _).trans (add_le_add ((μ.P_or _ _).trans (add_le_add a b)) c)) le_rfl)) le_rfl))
  refine this.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [card_fin, nsmul_eq_mul, div_div, mL]
  have t : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have := mul_nonneg t t
  ring_nf at this ⊢
  nlinarith
theorem mean_eq {Ω : Type} (i j : Fintype Ω) [Nonempty Ω] (f : Ω → ℝ) : @mean Ω i f = @Law.E Ω j (@U Ω j _) f := by
  rw [Subsingleton.elim i j, E_eq]; rfl
/-- The last clause of Supply. -/
def Bounds (V : Validator) : Prop := ∀ c files A (T N : ℕ), 0 < N → reruns V c files A T N ≤ T / 4 ∧ broken V c files A T N ≤
  T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * N) + short V c files A T N + wide V c files A T N
theorem join (led : Ledger) (fine : ∀ c fl, Pr (fun r => IsEmpty (Parts V c fl r)) ≤ 1 / 2 ^ 120) : Bounds V := fun c fl A T N N0 => by
  have m : ∀ (i) (f : Coin × Tape T × (Fin N → Tape T) → ℝ), @mean _ i f = (U Coin).E fun r => (U (Tape T × (Fin N → Tape T))).E fun z => f (r, z) :=
    fun i f => (mean_eq i _ f).trans (E_pair f)
  refine ⟨(m _ _).trans_le (Law.E_le _ fun r => (E_pair _).trans_le (reads_le ⟨c, fl, r, A r⟩)), ?_⟩
  have f := (mean_eq _ inferInstance _).symm.trans_le (fine c fl)
  simp only [broken, short, wide, chance, Pr, m]
  refine (Law.E_mono _ (g := fun r => ind (IsEmpty (Parts V c fl r)) + (T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + T / (4 * N) +
    (U (Tape T × (Fin N → Tape T))).P (fun z => Game.Short ⟨c, fl, r, A r⟩ z.1) + (U (Tape T × (Fin N → Tape T))).P fun z => Game.Wide ⟨c, fl, r, A r⟩ z.1 z.2))
    fun r => ?_).trans ?_
  · rcases isEmpty_or_nonempty (Parts V c fl r) with e | ⟨⟨P⟩⟩
    · refine (Law.P_le_one _ _).trans (le_add_of_le_of_nonneg (ind_pos e).ge (add_nonneg (add_nonneg (by positivity) (Law.P_nonneg _ _)) (Law.P_nonneg _ _)))
    · exact le_add_of_nonneg_of_le (ind_nonneg _) (one (Γ := ⟨c, fl, r, A r⟩) P led N0)
  · simp only [Law.E_add, Law.E_const]
    refine (add_le_add f le_rfl).trans_eq ?_
    simp only [Law.P, ind]
    ring
set_option exponentiation.threshold 2000 in
/-- The reading at 120.2 bits follows. -/
theorem level (h : Bounds V) : Level V := fun c fl A T N hT hN s w => by
  obtain ⟨a, b⟩ := h c fl A T N (by omega)
  have t : (T : ℝ) ≤ 1.1488 * 2 ^ 120 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
    (le_trans (by exact_mod_cast hT : (T : ℝ) ^ 10 ≤ 2 ^ 1202) (by rw [mul_pow, ← pow_mul, show 1202 = 2 + 120 * 10 from rfl, pow_add]; gcongr; norm_num))
  have n : (2 : ℝ) ^ 140 ≤ N := by exact_mod_cast hN
  refine b.trans (le_trans (b := 1.1488 * 2 ^ 120 / 2 ^ 130 + 32 * (1.1488 * 2 ^ 120 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 1.1488 * 2 ^ 120 / (4 * 2 ^ 140) +
    1.1488 * 2 ^ 120 / 2 ^ 127 + 1.1488 * 2 ^ 120 * (1 + 1.1488 * 2 ^ 120 / 4) / (0.7071 * 2 ^ 240)) (add_le_add (add_le_add ?_ (s.trans ?_)) (w.trans ?_)) (by norm_num))
  iterate 2 gcongr
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (add_le_add le_rfl a) T.cast_nonneg).trans ?_) (by positivity)
  gcongr
end ByteValidator
#print axioms ByteValidator.join
#print axioms ByteValidator.level
