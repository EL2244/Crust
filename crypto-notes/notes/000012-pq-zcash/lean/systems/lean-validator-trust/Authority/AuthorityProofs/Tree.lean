import Validator.ValidatorProofs.Join
/-! A play as a machine on the raw tape: tree, log, marked calls so far. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems ByteValidator.Core
variable {α : Type}
def Q.hd : Q α → Pt × Option Mark
  | .ask p n _ => (p, n)
  | _ => ([], none)
def Q.nx : Q α → Ans → Q α
  | .ask _ _ k, y => k y
  | t, _ => t
def Q.out : Q α → Option α
  | .done a => some a
  | _ => none
/-- Block 0 of a, the others of o. -/
def mix (o : Option Ans) (a : Ans) : Ans := fun i => if i = 0 then a i else o.getD a i
theorem mix_none (a) : mix none a = a := funext fun _ => ite_self _
theorem mix_mix (o a) : mix o (mix o a) = mix o a := funext fun i => by cases o <;> simp only [mix, Option.getD] <;> split <;> rfl
structure Ms (α : Type) where
  t : Q α
  g : Log
  ms : List (Pt × Mark)
/-- One call, on an answer a as G gives it. -/
noncomputable def Ms.step (s : Ms α) (a : Ans) : Ms α := let y := (s.g s.t.hd.1).getD a
  ⟨s.t.nx y, fun x => if x = s.t.hd.1 then some y else s.g x, s.ms ++ (s.t.hd.2.map (s.t.hd.1, ·)).toList⟩
def Ms.put (s : Ms α) : Option Ans := s.t.hd.2.bind (·.put)
/-- One call, on a cell of the raw tape. -/
noncomputable def Ms.raw (s : Ms α) (a : Ans) : Ms α := s.step (mix s.put a)
def Q.init (t : Q α) : Ms α := ⟨t, fun _ => none, []⟩
theorem go_step : ∀ (l : List Ans) (s : Ms α), s.t.go l s.g = (l.foldl Ms.step s).t
  | [], ⟨t, _, _⟩ => by cases t <;> rfl
  | a :: l, ⟨.ask .., _, _⟩ => (go_step l (Ms.step ⟨.ask .., _, _⟩ a) :)
  | a :: l, ⟨.done x, g, m⟩ => Eq.trans (by cases l <;> rfl) (go_step l (Ms.step ⟨.done x, g, m⟩ a))
/-- The first part of a tree: its result, the state then, the cells left. -/
noncomputable def Q.part {β : Type} : Q β → Log → List (Pt × Mark) → List Ans → Option (β × Log × List (Pt × Mark) × List Ans)
  | .done b, g, ms, l => some (b, g, ms, l)
  | .ask _ _ _, _, _, [] => none
  | .ask p n k, g, ms, a :: l => let y := (g p).getD (mix (n.bind (·.put)) a); (k y).part (fun x => if x = p then some y else g x) (ms ++ (n.map (p, ·)).toList) l
theorem Q.part_eq {β : Type} (f : β → Q α) : ∀ (t : Q β) g ms l, let s := l.foldl Ms.raw ⟨t.bind f, g, ms⟩
    (t.part g ms l).elim (s.t.out = none) fun z => s = z.2.2.2.foldl Ms.raw ⟨f z.1, z.2.1, z.2.2.1⟩
  | .done _, _, _, _ | .ask .., _, _, [] => rfl
  | .ask _ _ k, _, _, _ :: l => Q.part_eq f (k _) _ _ l
theorem Pg.play_bind {U : ℕ} {β γ : Type} {P : Req U → (List Str → Q β) → Q β} {P' : Req U → (List Str → Q α) → Q α} {f : β → Q α}
    (h : ∀ q e, (P q e).bind f = P' q fun y => (e y).bind f) (e : γ → Q β) : ∀ B : Pg U γ, (B.play P e).bind f = B.play P' fun y => (e y).bind f
  | .out _ => rfl
  | .ask p k => congrArg (Q.ask p none) (funext fun a => play_bind h e (k a))
  | .press q k => (h q _).trans (congrArg _ (funext fun y => play_bind h e (k y)))
namespace Play
variable {V : Validator} {U T N : ℕ} (P : Play V U) {ω ω' : Tape T}
noncomputable def effL (l : List Ans) : List Ans := l.foldl (fun l a => l ++ [mix (P.put l) a]) []
noncomputable def st (l : List Ans) := l.foldl Ms.step P.t.init
/-- The state after the raw cells l. -/
noncomputable def fin (l : List Ans) := l.foldl Ms.raw P.t.init
theorem next_eq (l) : P.next l = (P.st l).t.hd := by rw [next, show P.t.go l (fun _ => none) = _ from go_step l P.t.init, st]; cases (l.foldl Ms.step P.t.init).t <;> rfl
def ask0 (l : List Ans) : Pt := (P.next l).1
theorem G_eq (ω : Tape T) : ∀ n, P.G ω n = Core.tab P.ask0 ω n
  | 0 => rfl
  | n + 1 => funext fun p => by rw [G, Core.tab, G_eq ω n]; congr
theorem new_uniq {j j' : Fin T} (e : P.pt ω j = P.pt ω j') (a : P.G ω j (P.pt ω j) = none) (b : P.G ω j' (P.pt ω j') = none) : j = j' := by
  have k : ∀ {j j' : Fin T}, P.pt ω j = P.pt ω j' → P.G ω j (P.pt ω j) = none → P.G ω j' (P.pt ω j') = none → ¬ j < j' := fun e a b l => by
    rw [G_eq] at a b; rw [← e] at b; exact Option.some_ne_none _ ((tab_mono l (tab_new a)).symm.trans b)
  exact le_antisymm (not_lt.1 (k e.symm b a)) (not_lt.1 (k e a b))
theorem put_eq (l) : P.put l = (P.st l).put := by rw [put, next_eq]; rfl
theorem effL_snoc (l a) : P.effL (l ++ [a]) = P.effL l ++ [mix (P.put (P.effL l)) a] := List.foldl_concat ..
theorem st_snoc (l a) : P.st (l ++ [a]) = (P.st l).step a := List.foldl_concat ..
theorem effL_len (l) : (P.effL l).length = l.length := by induction l using List.reverseRecOn <;> simp [effL_snoc, *]; rfl
theorem st_eff (l) : P.st (P.effL l) = P.fin l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [effL_snoc, st_snoc, put_eq, ih]; exact (List.foldl_concat Ms.raw ..).symm
theorem effL_take (l n) : (P.effL l).take n = P.effL (l.take n) := by
  induction l using List.reverseRecOn with
  | nil => simp [effL]
  | append_singleton l a ih =>
    rcases le_or_gt n l.length with h | h
    · rw [effL_snoc, List.take_append_of_le_length h, List.take_append_of_le_length (by rwa [effL_len]), ih]
    · rw [List.take_of_length_le (by rw [effL_len]; simpa), List.take_of_length_le (by simpa)]
theorem ofFn_eff (ω : Tape T) : List.ofFn (P.eff ω) = P.effL (.ofFn ω) :=
  List.ext_getElem (by simp [effL_len]) fun _ _ b => (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ b)
theorem take_succ' (ω : Tape T) (j : Fin T) : (List.ofFn ω).take (j + 1) = (List.ofFn ω).take j ++ [ω j] := by simp [List.take_succ]
theorem eff_eq (ω : Tape T) (j) : P.eff ω j = mix (P.put ((List.ofFn (P.eff ω)).take j)) (ω j) := by
  have := take_succ' (P.eff ω) j
  rw [ofFn_eff, effL_take, take_succ', effL_snoc, ← effL_take] at this
  rw [ofFn_eff]; exact (List.singleton_injective (List.append_cancel_left this)).symm
theorem eff_0 (ω : Tape T) (j) : P.eff ω j 0 = ω j 0 := by rw [eff_eq]; rfl
theorem eff_ind {n} (h : ∀ j : Fin T, Same j (P.eff ω) (P.eff ω') → j.1 < n → P.eff ω j = P.eff ω' j) : Same n (P.eff ω) (P.eff ω') := fun j => by
  induction j using WellFoundedLT.induction with
  | ind j ih => exact fun l => h j (fun i u => ih i u (lt_trans u l)) l
theorem eff_loc (j) (ω ω' : Tape T) (h : Same j ω ω') : Same j (P.eff ω) (P.eff ω') := P.eff_ind fun i u l => by rw [eff_eq, P.eff_eq ω', u.take, h i l]
/-- A splice may keep the raw or the effective past. -/
theorem eff_splice (ω x : Tape T) (j : Fin T) : P.eff (fun i => if i < j then P.eff ω i else x i) = P.eff fun i => if i < j then ω i else x i :=
  funext fun i => P.eff_ind (n := T) (fun i u _ => by
    rw [eff_eq, u.take, P.eff_eq fun i => if i < j then ω i else x i]
    split_ifs with l
    · rw [P.eff_eq ω, (P.eff_loc i (fun i => if i < j then ω i else x i) ω fun _ v => if_pos (lt_trans v l)).take, mix_mix]
    · rfl) i i.2
theorem pt_eq (ω : Tape T) (j) : P.pt ω j = (P.st ((List.ofFn ω).take j)).t.hd.1 := congrArg Prod.fst (P.next_eq _)
theorem G_st (ω : Tape T) : ∀ n ≤ T, P.G ω n = (P.st ((List.ofFn ω).take n)).g
  | 0, _ => rfl
  | n + 1, l => funext fun p => by
    rw [G, G_st ω n (by omega), take_succ' ω ⟨n, l⟩, st_snoc, pt_eq, show (List.ofFn ω)[n]? = some (ω ⟨n, l⟩) by simp [show n < T from l]]
    show _ = if _ then _ else _
    by_cases u : p = (P.st ((List.ofFn ω).take n)).t.hd.1
    · rw [if_pos u, if_pos u.symm, ← u]; cases (P.st _).g p <;> rfl
    · rw [if_neg u, if_neg (Ne.symm u)]; exact Option.or_none
theorem ms_iff (ω : Tape T) {z} : ∀ n ≤ T, z ∈ (P.st ((List.ofFn ω).take n)).ms ↔ ∃ j < n, P.next ((List.ofFn ω).take j) = (z.1, some z.2)
  | 0, _ => by simp [st, Q.init]
  | n + 1, l => by
    rw [take_succ' ω ⟨n, l⟩, st_snoc, Nat.exists_lt_succ_right, ← ms_iff ω n (by omega), next_eq]
    refine List.mem_append.trans (or_congr_right ?_)
    rcases (P.st _).t.hd with ⟨p, _ | m⟩ <;> simp [Prod.ext_iff, eq_comm]
theorem take_all (ω : Tape T) : (List.ofFn ω).take T = .ofFn ω := List.take_of_length_le (by simp)
theorem marks_iff (ω : Tape T) (n) : P.Marks ω n ↔ ∃ p, (p, n) ∈ (P.st (.ofFn ω)).ms := by
  conv_rhs => rw [← take_all]
  simp only [P.ms_iff ω T le_rfl, Marks]
  exact ⟨fun ⟨j, a, b⟩ => ⟨_, j, a, Prod.ext rfl b⟩, fun ⟨_, j, a, b⟩ => ⟨j, a, congrArg Prod.snd b⟩⟩
/-- Thf and Shade read the last state only. -/
def ThfS (r : Coin) (Y : Fin U → Str) (o : Option (Out V)) (g : Log) (lg : List (ℕ × Str)) : Prop := ∃ x R, (o = some x ∧ V.run x.c x.files r g x.bs = some R) ∧
  ∀ ch ∈ parse x.c x.bs, x.N.Fits ∧ x.N.Thf x.c ch fun y m => ∃ u, y = Y u ∧ (u.1, m) ∉ lg
theorem ends_iff (ω : Tape T) {o R} : let s := P.fin (.ofFn ω); P.Ends (P.eff ω) o R ↔ s.t.out = some o ∧ V.run o.c o.files P.r s.g o.bs = some R := by
  rw [Ends, P.G_st _ T le_rfl, take_all, show P.t.go _ (fun _ => none) = (P.st _).t from go_step _ P.t.init, ofFn_eff, st_eff]
  exact and_congr_left' (by cases (P.fin _).t <;> simp [Q.out])
theorem thf_iff (ω : Tape T) : let s := P.fin (.ofFn ω); P.Thf (P.eff ω) ↔ ThfS P.r P.Y s.t.out s.g (s.ms.map fun z => (z.2.u, z.2.m)) := by
  have e : ∀ (u : Fin U) m, (∀ n, P.Marks (P.eff ω) n → n.u ≠ u ∨ n.m ≠ m) ↔ (u.1, m) ∉ (P.fin (.ofFn ω)).ms.map fun z => (z.2.u, z.2.m) := fun u m => by
    simp only [marks_iff, ofFn_eff, st_eff, List.mem_map, not_exists, not_and, Prod.forall, Prod.mk.injEq, forall_exists_index, ← imp_iff_not_or]
    exact forall_comm
  simp only [Thf, Lost, ThfS, e, ends_iff]
theorem shade_iff (ω : Tape T) : let s := P.fin (.ofFn ω); P.Shade (P.eff ω) ↔ ∃ z ∈ s.ms, ∃ p, s.g p ≠ none ∧ p.drop 68 = z.2.shade := by
  intro s
  have e : ∀ p, s.g p ≠ none ↔ ∃ j < T, P.pt (P.eff ω) j = p := fun p => by
    rw [show s = P.st ((List.ofFn (P.eff ω)).take T) by rw [take_all, ofFn_eff, st_eff], ← P.G_st _ T le_rfl, G_eq]
    refine ⟨fun h => (Option.ne_none_iff_exists'.1 h).elim fun _ h => (tab_src h).elim fun j h => ⟨j, j.2, h.2.1⟩, fun ⟨j, l, h⟩ n => ?_⟩
    subst h
    by_cases u : Core.tab P.ask0 (P.eff ω) j (P.pt (P.eff ω) j) = none
    exacts [Option.some_ne_none _ ((tab_mono l (tab_new (j := ⟨j, l⟩) u)).symm.trans n), u ((CallFormat.tab_ne l.le u).symm.trans n)]
  simp only [Shade, marks_iff, ofFn_eff, st_eff, e]
  exact ⟨fun ⟨n, j, ⟨p, a⟩, b, c⟩ => ⟨_, a, _, ⟨j, b, rfl⟩, c⟩, fun ⟨z, a, _, ⟨j, b, c⟩, d⟩ => ⟨z.2, j, ⟨_, a⟩, b, c ▸ d⟩⟩
end Play
instance : Nonempty Luck := ⟨⟨default, default, default, default, default, default, default⟩⟩
namespace World
variable {W : Warden} {U : ℕ} (X : World W U) (n : ℕ)
abbrev Keys (U : ℕ) := Fin U → Wd 32 × Wd 32 × Wd 47
def Yn (k : Keys U) (u : Fin U) : Str := if n < 6 then vk (k u).1 else (k u).2.2.1 ++ [0]
abbrev One (W : Warden) (U : ℕ) := Σ h : Str, (Fin U → Str) → Pg U (Cfg × {f : W.Files // W.hm f = h} × (Coin → Pg U (List Str × Claims)))
/-- Parts 2 and 3 on the device D; all parts. -/
def rest (r : Coin) (Y : Fin U → Str) (z : One W U) (D : Req U → (List Str → Q (Out W.1)) → Q (Out W.1)) : Q (Out W.1) :=
  (z.2 Y).play D fun y => (y.2.2 r).play D fun o => .done ⟨y.1, y.2.1, o.1, o.2⟩
def all (f : One W U → Q (Out W.1)) : Q (Out W.1) := .ask [] none fun _ => X.Z.play (·.u.elim0) f
def dv {α : Type} (W : Warden) (k : Keys U) (σ : Req U → Luck) (h : Str) (q : Req U) : (List Str → Q α) → Q α :=
  press (W.dev h) n h (k q.u).1 (k q.u).2.1 (Yn n k q.u) (σ q) q
def play (r : Coin) (k : Keys U) (σ : Req U → Luck) : Play W.1 U := ⟨r, Yn n k, X.all fun z => rest r (Yn n k) z (dv n W k σ z.1)⟩
/-- Part 1 alone. -/
def first : Q (One W U) := .ask [] none fun _ => X.Z.play (·.u.elim0) .done
theorem all_eq (f) : X.all f = X.first.bind f := congrArg (Q.ask [] none) (funext fun _ => (Pg.play_bind (fun q => q.u.elim0) .done X.Z).symm)
theorem avg_eq (f) : X.avg n f = (Core.U Coin).E fun r => (Core.U (Keys U)).E fun k => (Core.U (Req U → Luck)).E fun σ =>
    (Core.U (Tape X.T × (Fin X.N → Tape X.T))).E fun z => f (X.play n r k σ) ((X.play n r k σ).eff z.1) z.2 := by
  rw [avg, mean_pair, E_pair]
  exact Law.E_congr _ fun r => E_pair _
theorem pr_eq (E) : X.pr n E = (Core.U Coin).E fun r => (Core.U (Keys U)).E fun k => (Core.U (Req U → Luck)).E fun σ =>
    (Core.U (Tape X.T)).P fun ω => E (X.play n r k σ) ((X.play n r k σ).eff ω) := by
  rw [pr, avg_eq]
  exact Law.E_congr _ fun r => Law.E_congr _ fun k => Law.E_congr _ fun σ => (E_pair _).trans
    (Law.E_congr _ fun ω => Law.E_const _ (ind (E (X.play n r k σ) ((X.play n r k σ).eff ω))))
end World
end ByteValidator
