import Authority.AuthorityProofs.Swap
import Authority.AuthorityProofs.JoinInterface
/-! Modes 2 and 3 agree until a round point is stale; a stale point is a clash or a hit; the shade is hit as often. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
variable {W : Warden} {U T : ℕ}
theorem at_flag {t : Tri} {g i p} (h : t.At g i = some p) : ¬ p[1]! < 2 := by
  obtain ⟨s, z, a, rfl⟩ : ∃ s z, gb g 4 rQa s = some z ∧ z.1 = p := by
    fin_cases i <;> simp only [Tri.At, Option.bind_eq_some_iff, gpt', Option.map_eq_some_iff] at h
    exacts [⟨_, h⟩, ⟨_, h.choose_spec.2⟩, ⟨_, h.choose_spec.2.choose_spec.2⟩]
  obtain ⟨f, _, _, _, e, u⟩ := gb_abs a rQa_len
  have := u.wf.2.1
  rw [e]
  exact show ¬ Fin.ofNat 256 (f + 2) < 2 by interval_cases f <;> decide
theorem at_bf {t : Tri} {g Bf} (O : Ord g Bf) (O2 : OrdCross g Bf) (s1 : ∀ a, (t.s1 a).length = 252 ∧ ((t.s1 a).drop 64).take 32 = lnk a)
    (s2 : ∀ a b, (t.s2 a b).length = 316 ∧ ((t.s2 a b).drop 64).take 32 = lnk b) {p} : ∀ {i j : Fin 3}, j.1 = i + 1 → t.At g j = some p → ∃ p', t.At g i = some p' ∧ Bf p' p
  | 0, 1, _, h => by
    simp only [Tri.At, Option.bind_eq_some_iff] at h
    obtain ⟨a, ⟨p', x, y⟩, h⟩ := h
    obtain ⟨z, w, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨p', x, gb_str2 O O2 w rQa_len y (.inl (s1 a).1) (s1 a).2⟩
  | 1, 2, _, h => by
    simp only [Tri.At, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, u, b, ⟨p', x, y⟩, h⟩ := h
    obtain ⟨z, w, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨p', ⟨a, u, x⟩, gb_str2 O O2 w rQa_len y (.inr (s2 a b).1) (s2 a b).2⟩
theorem fresh_pts {c : Req U × Fin 3 → ℕ} (inj : Function.Injective c) {τ : Str → Req U → Tri} (tg : ∀ x q i, ((τ x q).mk' i).u = c (q, i))
    (s1 : ∀ x q a, ((τ x q).s1 a).length = 252 ∧ (((τ x q).s1 a).drop 64).take 32 = lnk a)
    (s2 : ∀ x q a b, ((τ x q).s2 a b).length = 316 ∧ (((τ x q).s2 a b).drop 64).take 32 = lnk b) {P : Play W.1 U} {X : World W U} {r Y} (e : P.t = X.tree r Y τ)
    {ω : Tape T} (cl : CleanLinks P.ask0 (P.eff ω)) (nh : ∀ q b, ¬ Fst (fun q => c (q, 0)) q b (.ofFn ω) P.t.init) :
    ∀ z ∈ (P.fin (.ofFn ω)).ms, ∀ y, (P.fin (.ofFn ω)).g z.1 = some y → y = mix z.2.put y := by
  have G : ∀ n ≤ T, Core.tab P.ask0 (P.eff ω) n = (P.fin ((List.ofFn ω).take n)).g := fun n l => by
    rw [← P.G_eq, P.G_st _ n l, Play.ofFn_eff, Play.effL_take, Play.st_eff]
  have J : ∀ n ≤ T, Ph (fun z => World.rest r Y z (triP (τ z.1))) (fun (z : World.One W U) s => let τ := τ z.1; Inv τ s ∧ (∀ q (i j : Fin 3), j.1 = i + 1 → Tg τ s.ms q i → Tg τ s.ms q j ∨ Pend ((τ q).mk' j) s.t) ∧
      ∀ q i p y, Tg τ s.ms q 0 → (τ q).At (Core.tab P.ask0 (P.eff ω) T) i = some p → s.g p = some y → y = mix ((τ q).mk' i).put y ∧ Tg τ s.ms q i) (P.fin ((List.ofFn ω).take n)) := by
    intro n l
    induction n with
    | zero => exact (congrArg (fun t : Q _ => Ph _ _ t.init) e).mpr (X.ph _ _)
    | succ n ih =>
      replace ih := ih (by omega)
      have nh : ∀ q, ¬ Hit (fun q => c (q, 0)) q false (P.fin ((List.ofFn ω).take n)) := fun q h => (Fst.of (s := P.t.init) (a := ω ⟨n, l⟩) (l' := (List.ofFn ω).drop (n + 1)) ((List.ofFn ω).take n) h).elim fun q ⟨b, h⟩ => nh q b (by
        rwa [List.append_cons, ← Play.take_succ' ω ⟨n, l⟩, List.take_append_drop] at h)
      have le : Le _ _ := fun p _ h => tab_mono (by omega : n ≤ T) ((congrFun (G n (by omega)) p).trans h)
      have bf := fun x q (i j : Fin 3) p (u : j.1 = i + 1) (h : _ = some p) => (at_bf cl.one.ord cl.ord (s1 x q) (s2 x q) u h).imp fun _ => And.imp_right (· n)
      rw [G _ l, G n (by omega)] at bf
      rw [Play.take_succ' ω ⟨n, l⟩, show P.fin (_ ++ _) = (P.fin _).raw _ from List.foldl_concat ..] at bf ⊢
      generalize P.fin _ = s, ω ⟨n, l⟩ = a, Core.tab P.ask0 (P.eff ω) T = g at *
      refine ih.step (fun z _ => ⟨.init _ r Y z _, fun _ _ _ _ => nofun, fun _ _ _ _ => nofun⟩) fun z ⟨j1, j2, j3⟩ => ?_
      replace bf := bf z.1
      replace tg := tg z.1
      generalize τ z.1 = τ at *
      replace inj : Function.Injective fun x : Req U × Fin 3 => ((τ x.1).mk' x.2).u := by simpa only [tg] using inj
      simp only [← tg] at nh
      have up : ∀ {q i}, Tg τ s.ms q i → Tg τ (s.raw a).ms q i := .imp fun _ m => s.sub _ m
      have hd : ∀ {q i p}, s.t.hd = (p, some ((τ q).mk' i)) → (τ q).At g i = some p ∧ ∀ j : Fin 3, j.1 = i + 1 → ∀ y, Pend ((τ q).mk' j) (s.t.nx y) := fun {q i p} h => by
        obtain ⟨q', i', x, y⟩ := j1.hd (congrArg Prod.snd h)
        cases inj (a₁ := (q, i)) (a₂ := (q', i')) (congrArg Mark.u x.1)
        exact ⟨le.at (x.2.1.trans (congrArg (some ·.1) h)), y⟩
      have old : ∀ {q i p}, Tg τ s.ms q i → (τ q).At g i = some p → s.g p ≠ none := fun ⟨_, m⟩ x =>
        Option.some.inj ((le.at (j1.tg inj m).2.2.1).symm.trans x) ▸ (j1.tg inj m).1
      refine ⟨j1.step _, fun q i j u ⟨p, m⟩ => (mem_step.1 m).elim (fun m => (j2 q i j u ⟨p, m⟩).elim (.inl ∘ up) fun x => ?_) fun m => .inr ((hd m).2 j u _),
        fun q i p y ⟨p0, m⟩ x z => ?_⟩
      · obtain ⟨_, _, _⟩ := s
        cases x with
        | here => exact .inl ⟨_, mem_step.2 (.inr rfl)⟩
        | later _ x => exact .inr (x _)
      have now : s.t.hd = (p, some ((τ q).mk' i)) → s.g p = none → y = mix ((τ q).mk' i).put y ∧ Tg τ (s.raw a).ms q i := fun h n => by
        simp only [Ms.raw, Ms.step, Ms.put, h, n, if_true, Option.getD_none, Option.bind_some, Option.some.injEq] at z
        exact ⟨z ▸ (mix_mix _ _).symm, p, mem_step.2 (.inr h)⟩
      have z' : (s.raw a).g p ≠ none := fun n => nomatch n.symm.trans z
      by_cases t : Tg τ s.ms q 0
      · cases v : s.g p with
        | some y0 => exact (j3 q i p y t x (v.trans ((s.le _ _ _ v).symm.trans z))).imp_right up
        | none =>
          have pe : p = s.t.hd.1 := by_contra fun n => z' ((if_neg n).trans v)
          have i0 : i.1 ≠ 0 := fun n => old ((Fin.ext n : i = 0) ▸ t) x v
          obtain ⟨p', b1, b2⟩ := bf q ⟨i - 1, by omega⟩ i p (by simp; omega) x
          obtain ⟨y', b2⟩ := Option.ne_none_iff_exists'.1 (b2 z')
          refine now ((j2 q _ i (by simp; omega) (j3 q _ p' y' t b1 b2).2).elim (fun u => (old u x v).elim) fun u => ?_) v
          obtain ⟨_, _, _⟩ := s
          cases u with
          | here => exact pe ▸ rfl
          | later u => exact (at_flag x (pe ▸ u)).elim
      · replace m := (mem_step.1 m).resolve_left fun m => t ⟨_, m⟩
        have v : s.g p0 = none := by_contra fun n => nh q ⟨_, congrArg Prod.snd m, rfl, fun z u w => by
          obtain ⟨-, q', i', b, -⟩ := j1.2 z u
          cases inj (a₁ := (q, 0)) (a₂ := (q', i')) (w.symm.trans (congrArg Mark.u b))
          exact t ⟨z.1, b ▸ u⟩, p0, n, by rw [m]; rfl⟩
        have k : ∀ p, (τ q).At g 1 = some p → (s.raw a).g p = none := fun p x => by_contra fun n => by
          obtain ⟨_, b1, b2⟩ := bf q 0 1 p rfl x
          exact b2 n (Option.some.inj ((hd m).1.symm.trans b1) ▸ v)
        fin_cases i
        · cases (hd m).1.symm.trans x; exact now m v
        · exact (z' (k p x)).elim
        · obtain ⟨_, b1, b2⟩ := bf q 1 2 p rfl x
          exact ((s.le _).ne (b2 z') (k _ b1)).elim
  replace J := J T le_rfl
  rw [G T le_rfl, Play.take_all] at J
  intro z m y h
  obtain ⟨_, _, _, u, -⟩ | ⟨_, j1, -, j3⟩ := J
  · rw [u] at m; cases m
  obtain ⟨-, q, i, a, b, c⟩ := j1.2 z m
  exact a ▸ (j3 q i _ y (by by_cases u : i = 0; exacts [⟨z.1, u ▸ a ▸ m⟩, c u]) b h).1
section
variable (q : Req U) (key key' pc : Str) (d : Dat) (tag : Fin 3 → ℕ) (put : Fin 3 → Option Ans) (use : Fin 3 → Ans → Str)
def triOf : Tri := let rt := rtOf pc d.x; let h1 := H (c1Of q rt key); let h2 := fun a => nxOf q 2 h1 (d.m2 (use 0 a)); let d2 := fun a => h1.take 60 ++ zero 4 ++ (h2 a).take 60
  ⟨inq q (zero 32) 0 (h1.take 60), fun a => inq q (lnk a) 1 (d2 a), fun a b => inq q (lnk b) 2 (d2 a ++ zero 4 ++ (nxOf q 3 (h2 a) (d.m3 (use 0 a) (use 1 b))).take 60),
    fun i => ⟨tag i, q.m, c1Of q rt key, rt, (H (c1Of q rt key')).take 60, put i⟩, fun a b c => key :: d.m2 (use 0 a) :: d.m3 (use 0 a) (use 1 b) :: d.rest (use 2 c)⟩
theorem three_eq {α : Type} (e : List Str → Q α) : three q key key' pc d tag put use e = (triOf q key key' pc d tag put use).q e := rfl
theorem dat_eq (D z tk L) (b : Bool) : dat D (bif b then 3 else 2) z pc tk L q = dat D 2 z pc [] ⟨default, default, default, L.sy, L.salt, default, default⟩ q := by
  cases b <;> simp only [dat, cond, Nat.reduceLT, if_true, if_false, true_or, lt_self_iff_false]
theorem inq_ok {l i ds} (h : l.length = 32) : (inq q l i ds).length = 128 + ds.length ∧ ((inq q l i ds).drop 64).take 32 = l :=
  ⟨by simp [inq, q.ty.2, q.m.2, h]; omega, by simp only [inq, List.append_assoc]; rw [← List.append_assoc]; exact sl_mid _ (by simp [q.ty.2, q.m.2]) h⟩
variable {q key key' pc d tag put use} {α : Type} {e e' : List Str → Q α} {M C Z}
theorem tri_sim {tag' put' use'} (h : ∀ i a b c, M ⟨tag i, q.m, a, b, c, put i⟩ ⟨tag' i, q.m, a, b, c, put' i⟩ ∧ ∀ y, C ⟨tag' i, q.m, a, b, c, put' i⟩ y → use i y = use' i y)
    (t : ∀ y, Sim M C Z (e y) (e' y)) : Sim M C Z ((triOf q key key' pc d tag put use).q e) ((triOf q key key' pc d tag' put' use').q e') := by
  dsimp only [Tri.q, triOf]
  refine .call (h ..).1 fun a x => ?_
  rw [(h ..).2 a x]
  refine .call (h ..).1 fun b x => ?_
  rw [(h ..).2 b x]
  refine .call (h ..).1 fun c x => ?_
  rw [(h ..).2 c x]
  exact t _
theorem call_188 {a d : Str} (la : a.length = 128) (ld : d.length = 60) (n) (e : Ans → Q α) : callQ 4 "q a" (a ++ d) n e = .ask (gpt 4 1 28 0 rQa (a.take 28)) none fun y =>
    .ask (gpt 4 0 0 1 ((y 0).1.take 40) ((a.drop 28).take 80)) none fun y => .ask (gpt 4 2 0 0 ((y 0).1.take 40) (a.drop 108 ++ d)) n e := by
  simp only [callQ, List.length_append, la, ld, chainQ, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, List.drop_drop]
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega), List.take_of_length_le (i := 80) (l := _ ++ _) (by simp; omega)]
  rfl
theorem tri_flip {c} (h : tag 0 = c) : Sim M C (fun p m m' => m.u = c ∧ m'.u = c ∧ p.drop 68 = m'.shade) ((triOf q key key' pc d tag put use).q e)
    ((triOf q key' key pc d tag put use).q e') := by
  have la : (q.ty.1 ++ q.m.1 ++ zero 32 ++ le 4 ((0 : Fin 3) + 1) ++ le 28 q.g).length = 128 := by simp [q.ty.2, q.m.2]
  dsimp only [Tri.q, triOf, inq]
  rw [call_188 la (by simp [H_len]), call_188 la (by simp [H_len])]
  refine .ask _ .none fun _ _ => .ask _ .none fun _ _ => .stop _ _ _ ⟨h, h, ?_⟩
  rw [show 68 = 48 + 20 from rfl, ← List.drop_drop, gpt_48 _ _ _ _ (cv_len _), zf_self (by simp [q.ty.2, q.m.2, H_len]), List.drop_left' (by rw [List.length_drop, la])]
end
theorem rdc_mix (i a y) : rdc i (mix (some a) y) = rdc i a := congrArg (fun l : List Str => l.flatten.take _) (List.map_congr_left fun j m => congrArg _ (if_neg fun e => by
  have : j < 13 := (List.mem_range.1 m).trans_le (by fin_cases i <;> decide)
  have : (1 + j) % 512 = 0 := congrArg Fin.val e
  omega))
noncomputable def enc (q : Req U) (i : Fin 3) : ℕ := Nat.pair q.u (Fintype.equivFin _ (q, i))
theorem enc_inj : Function.Injective fun x : Req U × Fin 3 => enc x.1 x.2 := fun _ _ e => (Fintype.equivFin _).injective (Fin.ext (Nat.pair_eq_pair.1 e).2)
attribute [local irreducible] H dat callQ inq rtOf c1Of nxOf lk rdc vk Tri.q
namespace World
variable (X : World W U) (r : Coin) (k : Keys U) (tag : Req U → Fin 3 → ℕ) (σ : Req U → Luck)
def tri (_ : World W U) (k : Keys U) (tag : Req U → Fin 3 → ℕ) (σ : Req U → Luck) (b : Bool) (h : Str) (q : Req U) : Tri := let pc := lk h q.k (vk (k q.u).1)
  triOf q (σ q).key (σ q).key' pc (dat (W.dev h) 2 (k q.u).1 pc [] ⟨default, default, default, (σ q).sy, (σ q).salt, default, default⟩ q) (tag q)
    (fun i => bif b then some ((σ q).ans i) else none) fun i a => rdc i (bif b then (σ q).ans i else a)
def tre (b : Bool) := X.tree r (Yn 2 k) (X.tri k tag σ b)
theorem t_eq (b : Bool) : (X.play (bif b then 3 else 2) r k σ).t = X.tre r k (fun q _ => q.u) σ b := by
  have : dv (bif b then 3 else 2) W k σ = fun h => triP (α := Out W.1) (X.tri k (fun q _ => q.u) σ b h) := funext₃ fun h q e => by
    simp only [dv, press_eq, three_eq, dat_eq]
    cases b <;> rfl
  rw [play, this]
  cases b <;> rfl
theorem retag (b : Bool) (l) : let s := (X.play (bif b then 3 else 2) r k σ).fin l; let s' := l.foldl (Ms.go fun m => bif b then m.put else none) (X.tre r k enc σ b).init
    s.t.out = s'.t.out ∧ s.g = s'.g ∧ s.ms.map (fun z => ((z.2.u, z.2.m), z.2.shade)) = s'.ms.map fun z => ((z.2.u.unpair.1, z.2.m), z.2.shade) := by
  rw [Play.fin, t_eq]
  exact (Sim.run (M := fun m m' => m.put = (bif b then m'.put else none) ∧ ((m.u, m.m), m.shade) = ((m'.u.unpair.1, m'.m), m'.shade)) (μ := (·.put)) (C := ⊤) (v := fun m => ((m.u, m.m), m.shade)) (v' := fun m => ((m.u.unpair.1, m.m), m.shade)) (fun _ _ => id)
    (Sim.tree (τ := X.tri k (fun q _ => q.u) σ b) (τ' := X.tri k enc σ b) (fun _ q _ _ t => by
      unfold tri; exact tri_sim (fun i _ _ _ => ⟨⟨by cases b <;> rfl, by simp [enc]⟩, fun _ _ => rfl⟩) t) _ _ _) l fun _ _ _ _ => trivial).imp_left Sim.out
def Fz (s : Ms (Out W.1)) : Prop := Play.ThfS r (Yn 2 k) s.t.out s.g (s.ms.map fun z => (z.2.u.unpair.1, z.2.m))
theorem thf_F (b : Bool) (ω : Tape T) : let P := X.play (bif b then 3 else 2) r k σ
    P.Thf (P.eff ω) ↔ World.Fz r k ((List.ofFn ω).foldl (Ms.go fun m => bif b then m.put else none) (X.tre r k enc σ b).init) := by
  obtain ⟨a1, a2, a3⟩ := X.retag r k σ b (.ofFn ω)
  replace a3 := congrArg (List.map Prod.fst) a3
  simp only [List.map_map, Function.comp_def] at a3
  refine (Play.thf_iff _ ω).trans ?_
  rw [a1, a2, a3]; cases b <;> rfl
theorem hits (l : List Ans) : (Core.U (Req U → Luck)).P (fun σ => ∃ q : Req U, Fst (enc · 0) q false l (X.tre r k enc σ true).init) ≤
    (Core.U (Req U → Luck)).P fun σ => ∃ q : Req U, Fst (enc · 0) q true l (X.tre r k enc σ true).init := by
  let sw := fun q (σ : Req U → Luck) => Function.update σ q {σ q with key := (σ q).key', key' := (σ q).key}
  have i : ∀ q, Function.Involutive (sw q) := fun q σ => by simp [sw]
  refine (Law.P_mono _ fun σ => .imp fun q h => ⟨mem_univ q, h⟩).trans ((Law.P_exists _ _ _).trans ((sum_le_sum fun q _ => (Law.P_mono _ fun σ => Fst.flip ?_).trans_eq
    (E_equiv (i q).toPerm fun σ => ind (Fst (enc · 0) q true l (X.tre r k enc σ true).init))).trans ((Law.E_sum ..).symm.trans_le (Law.E_mono _ fun σ => ?_))))
  · refine Sim.tree (fun _ q' _ _ t => ?_) _ _ _
    simp only [tri, Function.Involutive.coe_toPerm, sw]
    by_cases e : q' = q
    · subst e; rw [Function.update_self]; exact tri_flip rfl
    · rw [Function.update_of_ne e]; exact tri_sim (fun i _ _ _ => ⟨⟨rfl, fun u => e (congrArg Prod.fst (enc_inj (a₁ := (q', i)) (a₂ := (q, 0)) u))⟩, fun _ _ => rfl⟩) t
  · by_cases h : ∃ q : Req U, Fst (enc · 0) q true l (X.tre r k enc σ true).init
    · obtain ⟨q, x⟩ := id h
      rw [ind_pos h, sum_eq_single q (fun q' _ n => ind_neg fun y => n (y.one (fun a b u => congrArg Prod.fst (enc_inj (a₁ := (a, 0)) (a₂ := (b, 0)) u)) x)) (by simp)]
      exact ind_le_one _
    · exact (sum_eq_zero fun q _ => ind_neg fun y => h ⟨q, y⟩).trans_le (ind_nonneg _)
end World
theorem hop23 : Hop23 W := fun U X => by
  simp only [World.thf, World.pr_eq]
  rw [← Law.E_const (Core.U Coin) (_ / _), ← Law.E_mul, ← Law.E_add, ← Law.E_add]
  refine Law.E_mono _ fun r => ?_
  rw [← Law.E_const (Core.U (World.Keys U)) (_ / _), ← Law.E_mul, ← Law.E_add, ← Law.E_add]
  refine Law.E_mono _ fun k => ?_
  let P : (Req U → Luck) → Play W.1 U := fun σ => {X.play 3 r k σ with t := X.tre r k enc σ true}
  let A := fun b σ (ω : Tape X.T) => ∃ q : Req U, Fst (enc · 0) q b (.ofFn ω) (X.tre r k enc σ true).init
  let E := fun σ ω => ((X.play 3 r k σ).Thf ((X.play 3 r k σ).eff ω) ∨ A false σ ω ∨ A true σ ω) ∨ ¬ CleanLinks (P σ).ask0 ((P σ).eff ω)
  have j : Fintype (Req U × Fin 3 → Ans) := inferInstance
  refine le_trans (b := (Core.U _).E fun σ => (Core.U _).P (E σ)) ?_ ?_
  · rw [E_inv (s := fun z : (Req U → Luck) × (Req U × Fin 3 → Ans) => (fun q => {z.1 q with ans := fun i => z.2 (q, i)}, fun x => (z.1 x.1).ans x.2)) (fun _ => rfl)
      fun σ => (Core.U _).P (E σ)]
    refine Law.E_mono _ fun σ => ((Law.E_congr _ fun ω => congrArg ind (propext (X.thf_F r k σ false ω))).trans (swap_tree (τ := X.tri k enc σ false) enc_inj (fun _ _ _ => rfl) X r _
      (fun s => ind (World.Fz r k s)) _).symm).trans_le (Law.E_mono _ fun β => Law.P_mono _ fun ω h => by_contra fun n => ?_)
    simp only [E, A, not_or, not_not, not_exists] at n
    obtain ⟨a1, a2, a3⟩ := Sim.run (M := fun m m' => (Function.partialInv (fun x : Req U × Fin 3 => enc x.1 x.2) m.u).map β = m'.put ∧ (m.u.unpair.1, m.m) = (m'.u.unpair.1, m'.m))
      (μ := fun m => (Function.partialInv (fun x : Req U × Fin 3 => enc x.1 x.2) m.u).map β) (μ' := (·.put)) (C := fun m y => y = mix m.put y)
      (v := fun m => (m.u.unpair.1, m.m)) (v' := fun m => (m.u.unpair.1, m.m)) (fun _ _ => id) (Sim.tree (τ := X.tri k enc σ false) (τ' := X.tri k enc (fun q => {σ q with ans := fun i => β (q, i)}) true) (fun _ q _ _ t => by
        unfold World.tri
        exact tri_sim (fun i _ _ _ => ⟨⟨congrArg (Option.map β) (Function.partialInv_left enc_inj (q, i)), rfl⟩, fun y c => (congrArg (rdc i) c).trans (rdc_mix ..)⟩) t) _ _ _) (.ofFn ω)
      (fresh_pts enc_inj (fun _ _ _ => rfl) (fun _ q a => (inq_ok q (lnk_len _)).imp_left (·.trans (by simp [nxOf, H_len]))) (fun _ q a b => (inq_ok q (lnk_len _)).imp_left
        (·.trans (by simp [nxOf, H_len]))) rfl n.2 fun q b => by cases b; exacts [n.1.2.1 q, n.1.2.2 q])
    refine n.1.1 ((X.thf_F r k _ true ω).2 ?_)
    exact (congr (congr (congrArg (Play.ThfS r (World.Yn 2 k)) a1.out) a2) a3).mp h
  · have sh : (Core.U _).E (fun σ => (Core.U _).P (A true σ)) ≤ _ := Law.E_mono _ fun σ => Law.P_mono (B := fun ω => (X.play 3 r k σ).Shade ((X.play 3 r k σ).eff ω)) _
      fun ω ⟨q, h⟩ => (Play.shade_iff _ ω).2 (by
        obtain ⟨-, a2, a3⟩ := X.retag r k σ true (.ofFn ω)
        obtain ⟨z, m, p, u, v⟩ := h.shade
        obtain ⟨z', m', w⟩ := List.mem_map.1 (a3.symm ▸ List.mem_map_of_mem m :)
        exact ⟨z', m', p, (congrFun a2 p).trans_ne u, v.trans (congrArg Prod.snd w).symm⟩)
    have ht : (Core.U _).E (fun σ => (Core.U _).P (A false σ)) ≤ (Core.U _).E fun σ => (Core.U _).P (A true σ) :=
      (Law.E_comm ..).trans_le ((Law.E_mono _ fun ω => X.hits r k (.ofFn ω)).trans_eq (Law.E_comm ..))
    refine (Law.E_mono _ fun σ => (Law.P_or ..).trans (add_le_add ((Law.P_or ..).trans (add_le_add le_rfl (Law.P_or ..))) (cleanLinks_le _ (P σ).eff_loc (P σ).eff_0))).trans ?_
    simp only [Law.E_add, Law.E_const]
    have : 24 * (X.T : ℝ) ^ 2 / 2 ^ 256 ≤ 40 * X.T ^ 2 / 2 ^ 256 := by gcongr; norm_num
    linarith
end ByteValidator
#print axioms ByteValidator.hop23
