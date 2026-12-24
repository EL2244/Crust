import Hiding.Proofs.JoinInterface
import Authority.AuthorityProofs.RerunFamilies
/-! The prover's core on tapes that are set on zero bits. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
theorem cZ_mix (p m a b) : cZ p m (mix b a) ↔ cZ p m a := imp_congr_right fun _ => ⟨clear0 rfl, clear0 rfl⟩
/-- A set point is a round of an approval, or of an octet whose nx opens to n.m; marks 2 name words. -/
def FairZ (g : Log) (p : Pt) (n : Mark) : Prop := (n.put ≠ none → ∃ s ds, gb g 4 rQa s = some (p, ds) ∧ s.length % 64 = 60 ∨
  gb g 4 rQ s = some (p, ds) ∧ n.u = 1 ∧ ∃ d, dig g 1 rNx n.m = some (sl s 32 32, d)) ∧ (n.u = 2 → ∃ d, n.c1 = frame 26 0 d ∧ n.rt = two 12 0 (H n.c1) [])
namespace Play
variable {V : Validator} {T N : ℕ} (P : Play V 0) {ω ω' : Tape T} {τ : Fin N → Tape T}
noncomputable def set (l : List Ans) (a : Ans) : Option Ans := ((P.next l).2.filter fun n => n.u = 1 → clear (P.next l).1 a = a).bind (·.put)
noncomputable def effL' (l : List Ans) : List Ans := l.foldl (fun l a => l ++ [mix (P.set l a) a]) []
noncomputable def fin' (l : List Ans) := l.foldl goZ P.t.init
theorem set_eq (l a) : P.set l a = (P.st l).t.hd.2.bind fun m => if cZ (P.st l).t.hd.1 m a then m.put else none := by
  rw [set, next_eq]
  rcases (P.st l).t.hd with ⟨p, _ | m⟩
  exacts [rfl, by by_cases h : cZ p m a <;> simp only [Option.filter, Option.bind_some, h, show (m.u = 1 → clear p a = a) = cZ p m a from rfl, decide_eq_true_eq] <;> rfl]
theorem set_mix (l a b) : P.set l (mix b a) = P.set l a := by simp only [set_eq, cZ_mix]
theorem effL_snoc' (l a) : P.effL' (l ++ [a]) = P.effL' l ++ [mix (P.set (P.effL' l) a) a] := List.foldl_concat ..
theorem effL_len' (l) : (P.effL' l).length = l.length := by induction l using List.reverseRecOn <;> simp [effL_snoc', *]; rfl
theorem st_eff' (l) : P.st (P.effL' l) = P.fin' l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [effL_snoc', st_snoc, set_eq, ih]; exact (List.foldl_concat goZ ..).symm
theorem effL_take' (l n) : (P.effL' l).take n = P.effL' (l.take n) := by
  induction l using List.reverseRecOn with
  | nil => simp [effL']
  | append_singleton l a ih =>
    rcases le_or_gt n l.length with h | h
    · rw [effL_snoc', List.take_append_of_le_length h, List.take_append_of_le_length (by rwa [effL_len']), ih]
    · rw [List.take_of_length_le (by rw [effL_len']; simpa), List.take_of_length_le (by simpa)]
theorem ofFn_eff' (ω : Tape T) : List.ofFn (P.eff' ω) = P.effL' (.ofFn ω) :=
  List.ext_getElem (by simp [effL_len']) fun _ _ b => (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ b)
theorem eff_eq' (ω : Tape T) (j) : P.eff' ω j = mix (P.set ((List.ofFn (P.eff' ω)).take j) (ω j)) (ω j) := by
  have := take_succ' (P.eff' ω) j
  rw [ofFn_eff', effL_take', take_succ', effL_snoc', ← effL_take'] at this
  rw [ofFn_eff']; exact (List.singleton_injective (List.append_cancel_left this)).symm
theorem eff_0' (ω : Tape T) (j) : P.eff' ω j 0 = ω j 0 := by rw [eff_eq']; rfl
theorem eff_ind' {n} (h : ∀ j : Fin T, Same j (P.eff' ω) (P.eff' ω') → j.1 < n → P.eff' ω j = P.eff' ω' j) : Same n (P.eff' ω) (P.eff' ω') := fun j => by
  induction j using WellFoundedLT.induction with
  | ind j ih => exact fun l => h j (fun i u => ih i u (lt_trans u l)) l
theorem eff_loc' (j) (ω ω' : Tape T) (h : Same j ω ω') : Same j (P.eff' ω) (P.eff' ω') := P.eff_ind' fun i u l => by rw [eff_eq', P.eff_eq' ω', u.take, h i l]
/-- A splice may keep the raw or the effective past. -/
theorem eff_splice' (ω x : Tape T) (j : Fin T) : P.eff' (fun i => if i < j then P.eff' ω i else x i) = P.eff' fun i => if i < j then ω i else x i :=
  funext fun i => P.eff_ind' (n := T) (fun i u _ => by
    rw [eff_eq', u.take, P.eff_eq' fun i => if i < j then ω i else x i]
    split_ifs with l
    · rw [P.eff_eq' ω, (P.eff_loc' i (fun i => if i < j then ω i else x i) ω fun _ v => if_pos (lt_trans v l)).take, set_mix, mix_mix]
    · rfl) i i.2
theorem ends_iff' (ω : Tape T) {o R} : let s := P.fin' (.ofFn ω); P.Ends (P.eff' ω) o R ↔ s.t.out = some o ∧ V.run o.c o.files P.r s.g o.bs = some R := by
  rw [Ends, P.G_st _ T le_rfl, take_all, show P.t.go _ (fun _ => none) = (P.st _).t from go_step _ P.t.init, ofFn_eff', st_eff']
  exact and_congr_left' (by cases (P.fin' _).t <;> simp [Q.out])
noncomputable def ask' (l : List Ans) : Pt := P.ask0 (P.effL' l)
def wantZ (ω : Tape T) (j : Fin T) : Set ℕ := P.want (P.eff' ω) false j
theorem pt_ask' (ω : Tape T) (j) : Core.pt P.ask' ω j = P.pt (P.eff' ω) j := by rw [Play.pt, ofFn_eff', effL_take']; rfl
theorem rerun_eq' (ω : Tape T) (τ : Fin N → Tape T) (j k) : P.rerun' (P.eff' ω) τ j k = P.eff' (Core.rerun P.ask' clear ω j (τ k)) :=
  (P.eff_splice' ω _ j).trans (congrArg _ (funext fun i => by simp [Core.rerun, pt_ask']))
theorem cover_eq' (ω : Tape T) (τ : Fin N → Tape T) (j) : P.cover' (P.eff' ω) τ j = Core.cover P.ask' clear P.wantZ ω τ j := by
  funext n; simp only [cover', rerun_eq']; rfl
theorem reads_eq' (ω : Tape T) (τ : Fin N → Tape T) (j) : P.reads' (P.eff' ω) τ j = Core.reads P.ask' clear P.wantZ ω τ j := by
  simp only [reads', cover_eq']; rfl
theorem reads_le' : (Core.U (Tape T)).E (fun ω => (Core.U (Fin N → Tape T)).E fun τ => ∑ j, (Core.reads P.ask' clear P.wantZ ω τ j : ℝ)) ≤ T * (1 / 4) :=
  cost (ℓ := fun _ => 2 ^ 16) clear_law (fun _ => Law.P_nonneg _ _) (fun ω j _ m => ⟨P.pt_ask' ω j ▸ clear0 (P.eff_0' ω j) m.1.2, m.1.1⟩) fun p =>
    (mul_le_mul_of_nonneg_right (clear_few p) (Nat.cast_nonneg _)).trans (by norm_num)
theorem tab_rel' (ω : Tape T) (p) : ∀ n, Core.tab P.ask' ω n p = none ∧ P.G (P.eff' ω) n p = none ∨
    ∃ j, Core.tab P.ask' ω n p = some (ω j) ∧ P.G (P.eff' ω) n p = some (P.eff' ω j) ∧ P.pt (P.eff' ω) j = p
  | 0 => .inl ⟨rfl, rfl⟩
  | n + 1 => by
    rw [Core.tab, G, pt_ask']
    rcases tab_rel' ω p n with ⟨x, y⟩ | ⟨j, x, y, z⟩ <;> rw [x, y]
    · by_cases u : P.pt (P.eff' ω) n = p
      · by_cases l : n < T
        exacts [.inr ⟨⟨n, l⟩, by simp [u, l], by simp [u, l], u⟩, .inl (by simp [l])]
      · exact .inl (by simp [u])
    · exact .inr ⟨j, rfl, rfl, z⟩
theorem eff_free' {j : Fin T} (h : P.put ((List.ofFn (P.eff' ω)).take j) = none) : P.eff' ω j = ω j := by
  rw [eff_eq', set, Option.bind_eq_none_iff.2 fun m e => Option.bind_eq_none_iff.1 h m (Option.filter_eq_some_iff.1 e).1, mix_none]
def Fair' : Prop := ∀ l, ∀ z ∈ (P.st l).ms, FairZ (P.st l).g z.1 z.2
variable {P}
theorem Fair'.set (F : P.Fair') {j} (l : j < T) (h : P.put ((List.ofFn ω).take j) ≠ none) : ∃ n, P.Marks ω n ∧ ∃ s ds, gb (P.G ω T) 4 rQa s = some (P.pt ω j, ds) ∧
    s.length % 64 = 60 ∨ gb (P.G ω T) 4 rQ s = some (P.pt ω j, ds) ∧ n.u = 1 ∧ ∃ d, dig (P.G ω T) 1 rNx n.m = some (sl s 32 32, d) := by
  obtain ⟨_, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨n, h, u⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨n, ⟨j, l, h⟩, P.G_st ω T le_rfl ▸ (F _ (_, n) ((P.ms_iff ω T le_rfl).2 ⟨j, l, Prod.ext rfl h⟩)).1 fun e => nomatch e.symm.trans u⟩
variable (P) (R : PartsL V)
/-- A good octet, with the steps of its points. -/
structure Gd' (ω : Tape T) (o : Oc0) (s : Fin 7 → Fin T) : Prop where
  good : P.Good ω false (R.L.pub o)
  der : R.L.Der (P.G ω T) o
  pt : ∀ i, P.pt ω (s i) = (o.rd i).pt
  new : ∀ i, P.G ω (s i) (P.pt ω (s i)) = none
section
variable {P R} {o o' : Oc0} {s s' : Fin 7 → Fin T}
theorem steps' (a : P.Good ω false (R.L.pub o)) (d : R.L.Der (P.G ω T) o) : ∃ s, Gd' P R ω o s := by
  obtain ⟨_, _, h⟩ := d.is
  choose s _ x _ y using fun i : Fin 7 => tab_src (P.G_eq ω T ▸ (h.stp i i.2).choose_spec.2.1 : Core.tab P.ask0 ω T _ = _)
  exact ⟨s, a, d, x, fun i => by rw [P.G_eq]; exact (congrArg _ (x i)).trans (y i)⟩
namespace Gd'
variable (h : Gd' P R ω o s)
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
theorem back (h' : Gd' P R ω' o' s') (c : Clean P.ask0 ω) {i i'} (e : s i = s' i') (u : Same (s i) ω ω') :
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
end Gd'
theorem Gd'.raw (h : Gd' P R (P.eff' ω) o s) (i) : ω (s i) = o.an i := (P.eff_free' (h.good.2.1 _ (s i).2 (by
  rw [h.pts, h.pt]; exact List.mem_map_of_mem (f := fun i => (o.rd i).pt) (List.mem_range.2 i.2)) (h.new i))).symm.trans (h.ans i)
end
noncomputable def ifL' (T : ℕ) : Iface Ans T P.wantZ mL where
  Oct := Oc0 × (Fin 7 → Fin T)
  Grp := ℕ
  Body := Body
  Col := Str
  Pre := (Ty × Stmt × Str × Str) × List Str × List Ans
  c0 := []
  good ω o := Gd' P R (P.eff' ω) o.1 o.2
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
    obtain ⟨s, h⟩ := steps' g (d o mo).1
    rw [h.pts] at x
    rcases x with ⟨x, y⟩ | ⟨x, -⟩
    · exact ⟨(o, s), 0, h, P.new_uniq ((h.pt 0).trans (Option.some.inj x)) (h.new 0) n, fun _ => (h.raw 6).symm ▸ y⟩
    · obtain ⟨i, a, b⟩ := (List.mem_map (f := fun i => (o.rd i).pt) (l := (List.range 7).tail)).1 x
      have : 0 < i ∧ i < 7 := by clear b; revert i; decide
      exact ⟨(o, s), ⟨i, this.2⟩, h, P.new_uniq ((h.pt _).trans b) (h.new _) n, fun e => absurd (congrArg Fin.val e) this.1.ne'⟩
  Sp ω o c b := (R.L.pub o.1).Sp (P.Known (P.eff' ω)) c b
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
  Clean ω := Clean P.ask0 (P.eff' ω)
  Free ω ω' := ¬ Pair (·.take 60) fun s => P.Known (P.eff' ω) s ∨ P.Known (P.eff' ω') s
  back ω ω' o o' i i' c h h' e u := by
    replace u := P.eff_loc' _ _ _ u
    obtain ⟨rfl, a, b, -⟩ := h.back h' c e u
    refine ⟨rfl, congrArg _ a.2.1, (Nat.eq_zero_or_pos i).elim (fun z => by rwa [show i = 0 from Fin.ext z] at e) fun l => ?_⟩
    have v := u.mono ((h'.lt i l).trans_eq e.symm).le
    have w := h'.new 0
    rw [P.G_eq, ← v.tab, ← P.G_eq, show P.pt (P.eff' ω') _ = P.pt (P.eff' ω) _ from (v.pt (ask := P.ask0)).symm] at w
    exact P.new_uniq ((h.pt 0).trans ((b 0 (Nat.zero_le _)).trans ((h'.pt 0).symm.trans (v.pt (ask := P.ask0)).symm))) (h.new 0) w
  bind ω ω' o o' i c b b' cl fr h h' e u m x x' := by
    obtain ⟨-, a1, a2, a3⟩ := h.back h' cl e (P.eff_loc' _ _ _ u)
    have k : ∀ j ≤ i.1, ∀ {os s s'}, (R.L.pub o.1).Under (P.Known (P.eff' ω)) j c os s → (R.L.pub o'.1).Under (P.Known (P.eff' ω')) j c os s' → s = s' :=
      fun j l _ _ _ y y' => path_uniq fr y (under_eq ((R.L.pt_eq o'.1 j).trans ((a2 j l).symm.trans (R.L.pt_eq o.1 j).symm)) ▸ y' :
        (R.L.pub o.1).Under (P.Known (P.eff' ω')) j c _ _)
    refine ⟨Prod.ext (by rw [a1.1, a1.2.2 c (mem_range.1 m), k 0 i.1.zero_le x.1 x'.1, k 0 i.1.zero_le x.2.1 x'.2.1]) (Prod.ext (List.map_congr_left fun j m => ?_)
      (List.map_congr_left fun j m => a3 j (List.mem_range.1 m))), fun _ p m m' => k 0 i.1.zero_le (x.2.2.2 p (h.raw 6 ▸ m :)) (x'.2.2.2 p (h'.raw 6 ▸ m' :))⟩
    have := List.mem_range.1 m
    exact k _ this (x.2.2.1 j (by omega)) (x'.2.2.1 j (by omega))
  bad i Q f := Spoils mL (R.L.ok Q.1.1) (R.L.fin Q.1 f) (6 - 1 - i) Q.2.1 Q.2.2
  small _ _ _ := spoils_small mL0 _ _ _
  acc Q f a := R.L.ok Q.1.1 6 a ∧ ∀ p ∈ R.L.places a, R.L.keep Q.1.1 Q.2.2 Q.2.1[0]! Q.2.1[5]! p (f p)
  loc _ _ _ _ e h := ⟨h.1, fun p m => e p m ▸ h.2 p m⟩
variable {P}
/-- On one run and tape. -/
theorem point' (F : P.Fair') (sd : ∀ x r, P.Ends (P.eff' ω) x r → R.Sound x.c x.files) (inv : R.I T (Core.tab P.ask' ω T)) (cl : CleanLinks P.ask0 (P.eff' ω))
    (nf : ¬ (ifL' P R T).Fail P.ask' clear ω τ) (ns : ¬ P.Short (P.eff' ω)) (nw : ¬ P.Wide' (P.eff' ω) τ) : ¬ P.Stray (P.eff' ω) := by
  rintro ⟨x, r, en, st⟩
  replace sd := sd x r en
  obtain ⟨ch, os, ⟨pa, e⟩, d, sh, led⟩ := R.glue _ _ _ _ _ _ en.2
  obtain ⟨-, z, mz, un, n, mk, u2, st⟩ := st ch pa
  obtain ⟨_, m⟩ := (P.marks_iff _ n).1 mk
  obtain ⟨w, w1, w2⟩ := (F _ _ m).2 u2
  let Kn := fun s => P.Seen' (P.eff' ω) τ s ∨ Spelled 0 (P.Row' (P.eff' ω) τ) s
  refine led z mz Kn (P.Known (P.eff' ω)) w (fun o mo j l pre => ?_) (.inl ⟨_, .inl rfl, x, r, en, .inr (.inl ⟨n, mk, .inl w1.symm⟩)⟩)
    ⟨x, r, en, .inr (.inl ⟨n, mk, .inr (w1 ▸ w2.symm)⟩)⟩ (fun ⟨s, s', x, y, z, u⟩ => nw ⟨s, s', x, y, z, by simpa [List.take_take] using congrArg (List.take 60) u⟩) ns (w1 ▸ st)
  have : Nonempty Body := ⟨⟨[], [], fun _ => [], fun _ => []⟩⟩
  choose! β bb using sh T _ inv (fun p => by rcases P.tab_rel' ω p T with ⟨x, y⟩ | ⟨j, x, y, -⟩ <;> rw [x, y]; exact congrArg some (P.eff_0' ω j).symm) (fun p u => by
    rcases P.tab_rel' ω p T with ⟨x, y⟩ | ⟨j, x, y, rfl⟩ <;> rw [x, y]
    refine congrArg some (P.eff_free' (by_contra fun v => u ?_)).symm
    obtain ⟨_, -, _, _, ⟨v, -⟩ | ⟨v, -⟩⟩ := F.set j.2 v <;> obtain ⟨_, _, _, _, v, -⟩ := gb_abs v (by decide +kernel) <;>
      rw [show P.pt _ _ = _ from v] <;> exact (by decide : (4 : Byte) < 32)) sd (P.Known (P.eff' ω)) (fun s y => ⟨x, r, en, .inr (.inr y)⟩) o mo
  have b1 := fun j l => (bb j l).1
  obtain ⟨y, _, is⟩ := (d o mo).1.is
  have g : P.Good (P.eff' ω) false (R.L.pub o) := ⟨⟨x, r, en, (e ▸ List.mem_map_of_mem mo : _ ∈ r.octets)⟩, fun t lt m _ => by_contra fun v => by
    obtain ⟨i, li, z⟩ := List.getElem_of_mem m
    rw [← List.getD_eq_getElem _ [], Leaf0.pt_eq] at z
    replace li : i < 7 := li.trans_eq ((List.length_map _).trans is.len.2)
    have := is.lens
    have ij : Inj (P.G (P.eff' ω) T) := P.G_eq (P.eff' ω) T ▸ cl.one.inj T
    obtain ⟨n, mk, _, _, ⟨v, u⟩ | ⟨v, u, _, w⟩⟩ := F.set lt v
    · rw [← gb_inj' ij roles.2.2.2 rQa_len (is.stp i li).choose_spec.1 v z] at u
      simp only [List.length_append, lk_len, qs_len this.2.1 li] at u
      omega
    · rw [← gb_inj ij roles.2.2.2 (is.stp i li).choose_spec.1 v z, List.append_assoc, List.append_assoc, sl_mid _ this.1.1 this.1.2.1] at w
      obtain ⟨-, _, _, a1, -⟩ := (d o mo).1.2.1 y is.mem
      rw [getElem!_pos o.xs j l, (is.each j l).1.1, dig_inj ij roles.1 a1 w rfl] at pre
      exact un n mk u pre, fun i n u p m => by
    rw [Leaf0.pt_eq, P.G_eq] at u
    rw [(d o mo).1.dp] at m
    rw [P.G_eq]
    split_ifs at m with l
    exacts [(d o mo).1.early (P.G_eq (P.eff' ω) T ▸ cl.one.ord :) i l p m n u, (List.not_mem_nil m).elim],
    fun j l => ⟨fun p m => ⟨_, (b1 j l).2.2.2 p m⟩, fun i u => ⟨_, (b1 j l).2.2.1 i u⟩⟩⟩
  obtain ⟨s, h⟩ := steps' g (d o mo).1
  have okk := (d o mo).1.2.2
  have seen : ∀ j k, k.1 < Core.reads P.ask' clear P.wantZ ω τ j → ∀ s, P.Known (P.eff' (Core.rerun P.ask' clear ω j (τ k))) s → P.Seen' (P.eff' ω) τ s :=
    fun j k l s y => ⟨_, .inr ⟨j, k, P.reads_eq' ω τ j ▸ l, (P.rerun_eq' ..).symm⟩, y⟩
  obtain ⟨f, nb, big, src⟩ : (ifL' P R T).Known P.ask' clear ω τ (o, s) j (β j) := not_not.1 fun n => nf ⟨cl.one, fun j k l x => nw (x.mono fun s y =>
    .inl (y.elim (⟨_, .inl rfl, ·⟩) (seen j k l s))), (o, s), β, h, fun c m => ⟨b1 c (mem_range.1 m),
      (h.raw 6).symm ▸ ⟨okk 6 (by decide), (bb c (mem_range.1 m)).2.2.1⟩⟩, j, mem_range.2 l, n⟩
  let S := Core.cover P.ask' clear P.wantZ ω τ (s 0) (Core.reads P.ask' clear P.wantZ ω τ (s 0))
  let k := fun p => R.L.keep o.κ o.six ((β j).m 1) ((β j).m 6) p (f p)
  exact ⟨_, _, (bb j l).2.2.2, (R.L.know o.κ _ (β j).c1 (β j).rt f).run (fun i => (β j).m (i + 1)) o.an (fun i u => okk i (by omega))
    (fun i u => h.raw ⟨i, by omega⟩ ▸ nb ⟨i, by omega⟩ fun e => u.ne (congrArg Fin.val e)) {p ∈ range (2 ^ 16) | p ∈ S ∧ k p}
    (fun p m => ⟨mem_range.1 (mem_filter.1 m).1, (mem_filter.1 m).2.2⟩) (big.trans_le (Law.P_mono _ fun a x => ⟨x.2.1, fun p m =>
      mem_filter.2 ⟨mem_range.2 ((R.L.places_ok a).2 p m), x.1 m, x.2.2 p m⟩⟩)) (bb j l).2.1 Kn fun _ y => .inr fun a m =>
      ⟨x, r, _, s 0, j, _, _, f, en, g, by rw [h.pts, h.pt]; rfl, (b1 j l).2.2.1 0 (by decide), (b1 j l).2.2.1 5 (by decide), by
        rw [reads_eq', cover_eq']
        refine ⟨fun p u => ?_, ?_⟩
        · obtain ⟨k, v, o', b', h', e', x, y, z⟩ := src p u
          have := x.2.2.2 p (Gd'.raw h' 6 ▸ y :)
          rw [Octet.Col, under_eq (o := R.L.pub o'.1) (o' := R.L.pub o) ((R.L.pt_eq o'.1 0).trans ((h'.pt 0).symm.trans ((congrArg (fun t : Fin T => P.pt _ t) e').trans
            (((P.eff_loc' _ _ _ (same_rerun ω (s 0) (τ k))).pt (ask := P.ask0)).symm.trans ((h.pt 0).trans (R.L.pt_eq o 0).symm)))))] at this
          exact path_mono (seen _ k v) (z ▸ this)
        · have := y a m
          rwa [show ((({p ∈ range (2 ^ 16) | p ∈ S ∧ k p} : Finset ℕ)) : Set ℕ) = {p ∈ S | V.keep x.files (R.L.pub o) ((β j).m 1) ((β j).m 6) p (f p)} from
            Set.ext fun p => by
              rw [(d o mo).2, mem_coe, mem_filter]
              exact and_iff_right_of_imp fun ⟨⟨_, _, u⟩, _⟩ => mem_range.2 u.1.1] at this⟩⟩
theorem one' (F : P.Fair') (N0 : 0 < N) : let μ := Core.U (Tape T × (Fin N → Tape T))
    μ.P (fun z => P.Stray (P.eff' z.1)) ≤ μ.P (fun z => ∃ x r, P.Ends (P.eff' z.1) x r ∧ ¬ R.Sound x.c x.files) +
      (T / 2 ^ 130 + 64 * (T + 1) ^ 2 / 2 ^ 256 + T / (4 * N)) + μ.P (fun z => P.Short (P.eff' z.1)) + μ.P fun z => P.Wide' (P.eff' z.1) z.2 := by
  intro μ
  have fst : ∀ E : Tape T → Prop, μ.P (fun z => E z.1) = (Core.U (Tape T)).P E := fun E => (E_pair _).trans (Law.E_congr _ fun ω => Law.E_const _ (ind (E ω)))
  have a := (fst _).trans_le ((keeps (ask := P.ask') R.I R.start R.old (fun _ => by positivity) R.new).trans
    (sum_le_card_nsmul _ _ (1 / 2 ^ 133 + (4 * T + 3) / 2 ^ 256 : ℝ) fun j _ => by have : (j.1 : ℝ) ≤ T := Nat.cast_le.2 j.2.le; gcongr))
  have c := (fst _).trans_le (cleanLinks_le P.ask0 P.eff_loc' P.eff_0')
  have d := (ifL' P R T).bound (ask := P.ask') mL0 N0 P.reads_le'
  have := (μ.P_mono (A := fun z => P.Stray (P.eff' z.1)) fun z y => by_contra fun n => by
    simp only [not_or, not_not, not_and, not_exists] at n
    exact point' R F n.1.1.1 (n.1.1.2.1.1 T le_rfl) n.1.1.2.1.2 n.1.1.2.2 n.1.2 n.2 y).trans ((μ.P_or _ fun z => P.Wide' (P.eff' z.1) z.2).trans
      (add_le_add ((μ.P_or _ fun z => P.Short (P.eff' z.1)).trans (add_le_add ((μ.P_or (fun z => ∃ x r, P.Ends (P.eff' z.1) x r ∧ ¬ R.Sound x.c x.files) _).trans
        (add_le_add le_rfl ((μ.P_or _ _).trans (add_le_add ((μ.P_or _ _).trans (add_le_add a c)) d)))) le_rfl)) le_rfl))
  refine this.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl)
  rw [card_fin, nsmul_eq_mul, mL]
  have t : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have := mul_nonneg t t
  ring_nf at this ⊢
  nlinarith
end Play
end ByteValidator
#print axioms ByteValidator.Play.one'
