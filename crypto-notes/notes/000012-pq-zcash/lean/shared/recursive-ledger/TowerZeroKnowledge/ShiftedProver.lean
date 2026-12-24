import TowerZeroKnowledge.LeafHiding
/-! The prover on any table, with e1 set for the coin b0, gives each view whose coin is b0 the honest probability. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {F K Sd Q Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
local notation "ι" => algebraMap F K
namespace NL
variable (N : NL F K Cell) (o : K) (px : ℕ → K) (w : ℕ) (T1 : List K → List (ℕ × K) → Prop) (T2' : Md K → Prop) (f : ℕ → ℕ → F) (b0 : K) {t : ℕ}
/-- the true value of the claim -/
noncomputable def v0 (m : Md K) (Y : ℕ → ℕ → F) (p : ℕ → K) : K := pdot m.l p + ∑ k ∈ range (2 ^ (N.NI - N.cb)), N.Aw m (N.off + k) *
  dot (2 ^ N.cb) (wt N.R.L m.c) fun u => dot N.RD.prod (wt N.R.L m.b) fun y => ι (Y (u + 2 ^ N.cb * k) y)
theorem v0_eq (m) : N.v0 m (N.sym w f) (N.pdF w f) = dot N.kd (N.Lw m) (fun k => N.cell w N.rp (f · k)) + dot N.kd (N.Aw m) fun k => N.g0 w m (f · k) := by
  rw [v0, Lw, dot_push, Aw, dot_push]
  refine congrArg₂ _ rfl (sum_congr rfl fun k l => congrArg₂ _ (by simp [push, mem_range.mp l]) ?_)
  rw [dot, sum_congr rfl fun u m => by
    have m := mem_range.mp m
    simp only [sym, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt m, zero_add]; rfl]
  simp only [Option.elim_some]; unfold trunc; split_ifs <;> simp [g0, dot]
noncomputable def eS (m : Md K × K) : PT K Cell (Md K × K × K) := check (T2' m.1) <|
  sendK 3 ([N.e2 w f m.1, (m.2 + N.v0 m.1 (N.sym w f) (N.pdF w f)) / b0 + N.e1 w f m.1, N.e3 w f m.1].getD · 0) fun e => chal (N.ch 3) fun x =>
  check (x ≠ 0 ∧ x = b0) <| .ret (m.1, x, e 0 + x * m.2 + x ^ 2 * e 1 + x ^ 3 * e 2)
noncomputable def frontS : PT K Cell (Md K × K × K) := N.mid o px w T1 f (N.eS w T2' f b0)
variable {w} in
noncomputable def uE (B : ℕ → F[X]) (m : Md K) (x : K) (pt : Fin t → F) (M : (ℕ → ℕ → F) → (ℕ → K) → Fin (N.n1 + N.n2) → K) (Er : (ℕ → ℕ → F) → (ℕ → K) → K) (f : ℕ → ℕ → F) : N.Th w t :=
  ((((((((), fun c => N.sF (N.bits w f) m.r m.a c), M (N.sym w f) (N.pdF w f)), N.e2 w f m), N.e3 w f m), Er (N.sym w f) (N.pdF w f) + N.e1 w f m), fun c => N.yF w m x f c.1), fun j i => (cmb B N.kd (f i.1)).eval (pt j))
variable {N o px w T1 T2' f b0} {enc : List K → Msg} {dK : Msg → ℕ → K}
theorem frontS_fol (hd : ∀ m, dK (enc m) = (m.getD · 0)) : Fol enc (fun b a => a = N.outF b) (N.frontS o px w T1 T2' f b0) (N.front dK px) :=
  (layers_fol hd).beq fun _ => (rr_fol hd ..).beq fun _ => .test fun _ => .sendK hd rfl fun _ _ => .chal fun _ => (rr_fol hd ..).beq fun _ => (rr_fol hd ..).beq fun _ =>
    .test fun _ => .sendK hd rfl fun _ _ => .chal fun _ => .test fun _ => .ret rfl
variable {mk J1 J2} {Ω : Type} [Fintype Ω] [AddGroup Ω] {W : ℕ → ℕ → F} (z : N.HZ w t mk J1 J2) [Fintype Cell] {ε : ℝ} (h : N.OK ε)
include z h
theorem uniE {B : ℕ → F[X]} (hB : Mon B) {m : Md K} {x : K} {pt : Fin t → F} (pi : Function.Injective pt) {M} (Er : (ℕ → ℕ → F) → (ℕ → K) → K) (hM : ∀ Y p p', M Y p = M Y p' → ∀ i < N.n1 + N.n2, p i = p' i)
    (lr : m.r.length = N.NI) (g1 : N.G1 J1 m.r m.a) (g2 : N.G2 w J2 m) (x0 : x ≠ 0) : Unif fun ω : N.Om w Ω => N.uE (w := w) B m x pt M Er (N.tab mk W ω) := by
  have o1 := z.off.1; have o2 := z.off.2; have tp := (z.pc 0).1
  have s0 : N.Sup w mk 0 := fun _ _ n => (n rfl).elim
  have n0 : (∀ r c, N.cell w r ((0 : ℕ → ℕ → F) · c) = 0) ∧ ∀ c, N.g0 w m ((0 : ℕ → ℕ → F) · c) = 0 := ⟨fun _ _ => cell_nil fun _ _ => rfl, fun _ => g0_nil fun _ _ _ _ _ => rfl⟩
  have E0 : N.e1 w 0 m = 0 ∧ N.e2 w 0 m = 0 ∧ N.e3 w 0 m = 0 ∧ ∀ c, N.yF w m x 0 c = 0 := by simp only [e1, e2, e3, yF, n0]; simp [dot]
  have on : ∀ {a c} {k : K}, pt1 a k c ≠ 0 → c = a := fun n => by by_contra y; exact n (if_neg y)
  have d0 : ∀ A : ℕ → K, dot N.kd A 0 = 0 := fun A => by simp [dot]
  have sh := fun kp km a b => shift2 z 0 kp km s0 a b (fun _ _ n => (n rfl).elim) (fun _ => n0.1 _ _) m x
  simp only [E0, zero_add, add_zero] at sh
  have u1 := utab (W := W) (Ω := Ω) (ψ := fun _ => ()) Unif.unit (fun f (c : Fin 16) => N.sF (N.bits w f) m.r m.a c) fun d =>
    let ⟨δ, a, b⟩ := ring z h lr g1 (ex0 d); ⟨δ, a, fun f => ⟨rfl, funext fun c => by simp [b f c c.2, ex0]⟩⟩
  choose δ sδ _ eδ using fun d : Fin (N.n1 + N.n2) → K => shift z 0 (fun c => ∑ i, pt1 (N.pc i.1) (d i) c) 0 s0 (fun c n => by
    obtain ⟨i, -, y⟩ := exists_ne_zero_of_sum_ne_zero n; rw [on y]; exact ⟨(z.pad i i.2).1, (z.pad i i.2).2.1⟩) (fun _ n => (n rfl).elim) fun _ _ n => (n rfl).elim
  have u2 := Unif.step u1 (fun ω => M (N.sym w (N.tab mk W ω)) (N.pdF w (N.tab mk W ω))) (fun d => (fun p => δ d p.1 p.2, 0)) (fun ω d => by simp only [tab_add (sδ d), bits_eq (eδ d _).1])
    fun ω d d' e => funext fun i => by
      simp only [tab_add (sδ _), (eδ _ _).1] at e
      have k : ∀ d : Fin (N.n1 + N.n2) → K, ∑ j, pt1 (N.pc j.1) (d j) (N.pc i) = d i := fun d =>
        (sum_eq_single i (fun j _ n => if_neg fun y => n (Fin.ext ((z.pad i i.2).2.2 j j.2 y.symm))) (by simp)).trans (if_pos rfl)
      simpa only [pdF, trunc, if_pos (z.pad i i.2).1, (eδ _ _).2, k, add_right_inj] using hM _ _ _ e i i.2
  have u3 := utab (ψ := fun f => (((), fun c : Fin 16 => N.sF (N.bits w f) m.r m.a c), M (N.sym w f) (N.pdF w f))) u2 (N.e2 w · m) fun d => by
    obtain ⟨e, a, b⟩ := g2.2.2 (d / N.Lw m (N.pc 0))
    have q : ∀ i c, (if c = N.pc 0 then e i else 0) ≠ 0 → c = N.pc 0 ∧ i ∈ J2 := fun i c n => by split_ifs at n with y; exacts [⟨y, a i n⟩, (n rfl).elim]
    obtain ⟨δ, s, -, k⟩ := shift2 z (fun i c => if c = N.pc 0 then e i else 0) 0 0 (fun i c n => (q i c n).1 ▸ ⟨(z.j2 i (q i c n).2).1, by omega, (z.j2 i (q i c n).2).2.1⟩)
      (fun _ n => (n rfl).elim) (fun _ n => (n rfl).elim) (fun i c n => (q i c n).1 ▸ o1) (fun i => cell_nil fun j l => by by_contra n; exact (z.j2 _ (q _ _ n).2).2.2 j l rfl) m x
    refine ⟨δ, s, fun f => ⟨by simp only [k f, bits_eq (k f).1], (k f).2.2.1.trans (congrArg _ ?_)⟩⟩
    rw [e2, show (fun c => N.g0 w m fun i => if c = N.pc 0 then e i else 0) = pt1 (N.pc 0) (N.g0 w m e) from funext fun c => by unfold pt1; split_ifs; exacts [rfl, n0.2 0], dot_one (by omega), b, mul_div_cancel₀ _ g2.1]
  have u4 := utab u3 (N.e3 w · m) fun d => by
    obtain ⟨δ, s, -, k⟩ := sh 0 (pt1 N.off (d / N.Aw m N.off)) (fun _ n => (n rfl).elim) fun c n => on n ▸ o2
    exact ⟨δ, s, fun f => ⟨by simp only [k f, bits_eq (k f).1], by rw [(k f).2.2.2.1, dot_one o2, mul_div_cancel₀ _ g2.2.1]⟩⟩
  have u5 := utab u4 (fun f => Er (N.sym w f) (N.pdF w f) + N.e1 w f m) fun d => by
    obtain ⟨δ, s, -, k⟩ := sh 0 (pt1 (N.pc 0) (d / N.Lw m (N.pc 0))) (fun _ n => (n rfl).elim) fun c n => on n ▸ o1.trans o2
    exact ⟨δ, s, fun f => ⟨by simp only [k f, bits_eq (k f).1, dot_one (o1.trans o2), Aw_nil m o1, zero_mul, add_zero], by rw [(k f).1, (k f).2.1, (k f).2.2.2.2.1, dot_one (o1.trans o2), mul_div_cancel₀ _ g2.1, d0, add_zero, add_assoc]⟩⟩
  have u6 := utab u5 (fun f (c : {c : Fin N.kd // c.1 ≠ N.pc 0}) => N.yF w m x f c.1) fun d => by
    let e : ℕ → K := fun c => if y : c < N.kd ∧ c ≠ N.pc 0 then d ⟨⟨c, y.1⟩, y.2⟩ / x ^ 2 else 0
    let a := dot N.kd (N.Aw m) e / N.Aw m N.off
    let b := (dot N.kd (N.Lw m) e + N.Lw m N.off * a + N.Aw m N.off * (x * a)) / N.Lw m (N.pc 0)
    obtain ⟨δ, s, -, k⟩ := sh (pt1 N.off (x * a)) (fun c => e c + pt1 N.off a c + pt1 (N.pc 0) b c) (fun _ n => on n) fun c n => by
      by_contra y; exact n (by simp [e, pt1, y, show c ≠ N.off by omega, show c ≠ N.pc 0 by omega])
    refine ⟨δ, s, fun f => ⟨?_, funext fun c => ?_⟩⟩
    · simp only [k f, bits_eq (k f).1, dot_add, dot_one (o1.trans o2), dot_one o2, Aw_nil m o1, a, b, mul_div_cancel₀ _ g2.1, mul_div_cancel₀ _ g2.2.1, zero_mul, add_zero, CharTwo.add_self_eq_zero, Prod.mk.injEq, true_and, add_right_inj, add_eq_left]
      rw [← add_assoc _ _ (N.Aw m N.off * _), CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]
    · simp only [k f, Pi.add_apply, add_right_inj, e, pt1, if_neg c.2, dif_pos (And.intro c.1.2 c.2), mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 x0)]
      split_ifs; exacts [by linear_combination x ^ 2 * a * two0 (K := K), by simp]
  refine utab u6 (fun f (j : Fin t) (i : {i : Fin w // ∀ j < 8, N.rm j ≠ i.1}) => (cmb B N.kd (f i.1)).eval (pt j)) fun d => ?_
  choose a ea using fun i => interp hB pi (d · i)
  let D : ℕ → ℕ → F := fun i => if y : i < w ∧ ∀ j < 8, N.rm j ≠ i then trunc t (a ⟨⟨i, y.1⟩, y.2⟩) else 0
  have q : ∀ i c, D i c ≠ 0 → i < w ∧ c < t := fun i c n => by
    simp only [D] at n; split_ifs at n with y; exacts [⟨y.1, by by_contra l; exact n (if_neg l)⟩, (n rfl).elim]
  have q0 : ∀ c, t ≤ c → (D · c) = ((0 : ℕ → ℕ → F) · c) := fun c l => funext fun i => by by_contra n; have := (q i c n).2; omega
  have dz : ∀ g : ℕ → K, (∀ c, t ≤ c → g c = 0) → dot N.kd (N.Lw m) g = 0 ∧ dot N.kd (N.Aw m) g = 0 := fun g y =>
    ⟨dot_nil fun c => (lt_or_ge c t).imp (fun l => Lw_nil m fun i => by have := (z.pc i).1; omega) (y c), dot_nil fun c => (lt_or_ge c t).imp (fun l => Aw_nil m (by omega)) (y c)⟩
  have y0 : ∀ c, t ≤ c → N.yF w m x D c / x ^ 2 = 0 := fun c l => by rw [yF, q0 c l, ← yF, E0.2.2.2, zero_div]
  obtain ⟨δ, s, r, k⟩ := shift2 z D 0 (fun c => N.yF w m x D c / x ^ 2) (fun i c n => ⟨(q i c n).1, by have := q i c n; omega, z.zone i (q i c n).1 c (q i c n).2⟩) (fun _ n => (n rfl).elim)
    (fun c n => by by_contra l; exact n (y0 c (by omega))) (fun i c n => by have := q i c n; omega) (fun i => by rw [q0 _ (z.pc i).1, n0.1]) m x
  refine ⟨δ, s, fun f => ⟨?_, funext₂ fun j i => ?_⟩⟩
  · have c0 := fun r => dz (fun c => N.cell w r (D · c)) fun c l => by rw [q0 c l, n0.1]
    have : N.e1 w D m = 0 ∧ N.e2 w D m = 0 ∧ N.e3 w D m = 0 := by simp only [e1, e2, e3, c0, dz (fun c => N.g0 w m (D · c)) fun c l => by rw [q0 c l, n0.2], add_zero, and_self]
    simp only [k f, bits_eq (k f).1, this, dz _ y0, d0, add_zero, Pi.zero_apply, mul_zero, mul_div_cancel₀ _ (pow_ne_zero 2 x0), CharTwo.add_self_eq_zero]
  · rw [Pi.add_apply, cmb_add, eval_add, r _ i.2 rfl, Pi.add_apply, Pi.add_apply, ← ea i j]
    simp only [D, dif_pos (And.intro i.1.2 i.2), cmb_tr B (show t ≤ N.kd by omega)]
end NL
namespace SP
variable (P : SP F K Sd Q Msg Cell S) (N : NL F K Cell) (o : K) (px : ℕ → K) (J1 : Finset (ℕ × ℕ)) (J2 : Finset ℕ) (tl : P.Tl) (b0 : K) {enc : List K → Msg} {dK : Msg → ℕ → K}
noncomputable def star (f : ℕ → ℕ → F) (u : ℕ → P.kk) : PT K Cell Unit := chal P.seed fun s => .send (vec P.K1 (P.gF N s f u ·)) <| (N.frontS o px P.w (N.G1 J1) (N.G2 P.w J2) f b0).bind fun b =>
  tl s (vec P.K1 (P.gF N s f u ·)) (N.outF b) (vec N.kd (N.yF P.w b.1 b.2.1 f)) fun x => P.colF N f u (P.pt x)
/-- the coins pass the tests and the coin b is b0 -/
def GoodS (cs : ℕ → Cell) : Prop := view (fx cs) (P.star N o px J1 J2 tl b0 0 0) ≠ none
noncomputable def Vw (cs : ℕ → Cell) (Y : ℕ → ℕ → F) (p : ℕ → K) : K := (play (fx cs) (N.midP o px (N.G1 J1) (fun I y c => N.cd (Y I y) c) (fun I y => ι (Y I y)) p .ret) [[], []]).elim 0 (·.2.2)
variable {P N o px J1 J2 tl b0}
theorem runsS (ni : N.NI ≤ N.nc * N.nt) {cs} (ok : P.TlOK tl) (g : P.GoodS N o px J1 J2 tl b0 cs) : ∃ s m x q n, P.seed (cs 1) = some s ∧ (∀ h g a y c c', List.length h = n + 2 → (∀ j, c (P.ps q j) = c' (P.ps q j)) → play (fx cs) (tl s g a y c) h = play (fx cs) (tl s g a y c') h) ∧ m.r.length = N.NI ∧ N.G1 J1 m.r m.a ∧ N.G2 P.w J2 m ∧ (x ≠ 0 ∧ x = b0) ∧ P.Good N o px J1 J2 tl cs ∧
    (∀ Y p p', Mw N o px J1 cs Y p = Mw N o px J1 cs Y p' → ∀ i < N.n1 + N.n2, p i = p' i) ∧ ∀ f pt, ∃ X v, X.length = n ∧ X.flatten = P.tape N (N.uE P.B m x pt (Mw N o px J1 cs) (fun Y p => (Vw N o px J1 cs Y p + N.v0 m Y p) / b0) f) ∧ v = dot N.kd (N.outF (m, x, v)).2.1 (N.yF P.w m x f) ∧
      play (fx cs) (N.frontS o px P.w (N.G1 J1) (N.G2 P.w J2) f b0) [[], []] = some ([[], []] ++ X, m, x, v) := by
  simp only [GoodS, view, star, play_chal, play, play_bind, NL.frontS, NL.mid, NL.mid_bind _ _ _ (N.eS _ _ _ _), ne_eq, Option.map_eq_none_iff, ← Option.ne_none_iff_exists', Option.ne_none_iff_exists', Option.bind_eq_some_iff] at g
  obtain ⟨_, s, e1, ⟨h2, b⟩, ⟨⟨h1, m, v0⟩, e2, e3⟩, e4⟩ := g
  obtain ⟨X0, rfl⟩ := play_pre _ _ _ _ e2
  replace e2 := fx_hist _ _ _ [[], []] _ _ (by rfl) e2
  have g2 : N.G2 P.w J2 m := by by_contra n; simp [NL.eS, check, n, play] at e3
  simp only [NL.eS, check, if_pos g2, sendK, play, play_chal, Option.bind_eq_some_iff] at e3
  obtain ⟨x, e5, e3⟩ := e3
  replace e5 : N.ch 3 (cs (X0.length + 4)) = some x := by rw [← e5]; simp [fx]
  have x0 : x ≠ 0 ∧ x = b0 := by by_contra n; rw [if_neg n] at e3; cases e3
  simp only [if_pos x0, play, Option.some.injEq, Prod.mk.injEq] at e3
  have k : ∀ W Y p, ∃ X v, play (fx cs) (N.midP o px (N.G1 J1) W Y p .ret) [[], []] = some ([[], []] ++ X, m, v) ∧ X.length = X0.length := fun W Y p => by
    rcases NL.mid_sy ni W _ Y _ p _ cs _ _ rfl with y | ⟨X, _, ⟨_, v⟩, _, y1, y2, l, _, y3, _⟩
    · cases e2.symm.trans y.2
    · cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (e2.symm.trans y2))); cases e2.symm.trans y2; cases y3; exact ⟨X, v, y1, l⟩
  have k2 : ∀ Y p p', ∃ X v x1 x2 y1 y2, play (fx cs) (N.midP o px (N.G1 J1) (fun I y c => N.cd (Y I y) c) (fun I y => ι (Y I y)) p .ret) [[], []] = some ([[], []] ++ X, m, v) ∧ X.length = X0.length ∧
      (N.G1 J1 m.r m.a ∧ m.r.length = N.NI) ∧ X.flatten = x1 ++ (vec 16 (N.sF (fun I y c => N.cd (Y I y) c) m.r m.a) ++ x2) ∧ x1.length = N.n1 ∧ y1.length = N.n1 ∧
      List.ofFn (Mw N o px J1 cs Y p) = x1 ++ x2 ∧ List.ofFn (Mw N o px J1 cs Y p') = y1 ++ y2 ∧ (x1 = y1 → x2 = y2 → ∀ i < N.n1 + N.n2, p i = p' i) := fun Y p p' => by
    obtain ⟨X, v, a, l⟩ := k (fun I y c => N.cd (Y I y) c) (fun I y => ι (Y I y)) p
    rcases NL.mid_sy ni _ (fun I y c => N.cd (Y I y) c) _ (fun I y => ι (Y I y)) p p' cs _ _ rfl with y | ⟨_, X', _, _, y1, y2, _, ⟨l', -⟩, _, t1, t2, _, x1, x2, z1, z2, w1, w2, w3, w4, w5, w6⟩
    · cases a.symm.trans y.1
    cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (a.symm.trans y1))); cases a.symm.trans y1
    have w7 : z2.length = N.n2 := by rw [w1, w2] at l'; simp at l'; omega
    have c : ∀ a b s : List K, a.length = N.n1 → s.length = 16 → (a ++ (s ++ b)).take N.n1 ++ (a ++ (s ++ b)).drop (N.n1 + 16) = a ++ b := fun a b s u v => by
      rw [List.take_left' u, ← List.append_assoc a, List.drop_left' (by simp [u, v])]
    refine ⟨X, v, x1, x2, z1, z2, a, l, ⟨t1, t2⟩, w1, w3, w4, ?_, ?_, w6 rfl rfl⟩ <;> unfold Mw
    · simp only [a, Option.elim_some, show ([[], []] ++ X).drop 2 = X from rfl, w1, c _ _ _ w3 (vec_len _ _)]; exact ofFn_getD (by simp [w3, w5])
    · simp only [y2, Option.elim_some, show ([[], []] ++ X').drop 2 = X' from rfl, w2, c _ _ _ w4 (vec_len _ _)]; exact ofFn_getD (by simp [w4, w7])
  obtain ⟨_, _, _, _, _, _, _, _, t, _⟩ := k2 0 0 0
  obtain ⟨q, kq⟩ := (ok cs (X0.length + 2 + 2) s).resolve_left fun y => by rw [y _ _ _ _ _ (by simp [← e3.1])] at e4; cases e4
  refine ⟨s, m, x, q, X0.length + 2, e1, fun h g a y c c' l => (kq h g a y c l).2 c', t.2, t.1, g2, x0, ?_, fun Y p p' e => ?_, fun f pt => ?_⟩
  · simp only [Good, view, prover, play_chal, play, play_bind, NL.frontP, NL.mid, NL.mid_bind _ _ _ (N.eP _ _ _), ne_eq, Option.map_eq_none_iff, e1, Option.bind_some]
    rw [fx_hist _ _ _ _ _ _ (by rfl) e2]
    simp only [Option.bind_some, NL.eP, check, if_pos g2, sendK, play, play_chal]
    rw [show fx cs _ = cs (X0.length + 4) from congrArg cs (by simp), e5]; simp only [Option.bind_some, if_pos x0.1, play]
    exact (kq _ _ _ _ _ (by simp)).1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, a, b, c, d, y⟩ := k2 Y p p'
    have := List.append_inj (c.symm.trans (e ▸ d)) (a.trans b.symm); exact y this.1 this.2
  obtain ⟨X, v, x1, x2, _, _, a, l, _, b, c, _, d, _⟩ := k2 (N.sym P.w f) (N.pdF P.w f) 0
  refine ⟨X ++ [vec 3 ([N.e2 P.w f m, (v + N.v0 m (N.sym P.w f) (N.pdF P.w f)) / b0 + N.e1 P.w f m, N.e3 P.w f m].getD · 0), []], N.e2 P.w f m + x * v + x ^ 2 * ((v + N.v0 m (N.sym P.w f) (N.pdF P.w f)) / b0 + N.e1 P.w f m) + x ^ 3 * N.e3 P.w f m, by simp [l], ?_, ?_, ?_⟩
  · simp only [tape, NL.uE, Vw, a, d, List.take_left' c, List.drop_left' c, List.flatten_append, b]; congr 2
  · obtain ⟨x0, rfl⟩ := x0
    rw [NL.v0_eq, mul_add, sq, mul_assoc x x (_ / x), mul_div_cancel₀ _ x0]
    simp only [NL.outF, NL.yF, NL.e1, NL.e2, NL.e3, dot, mul_add, add_mul, sum_add_distrib, mul_assoc, mul_left_comm _ x, sq, pow_succ, pow_zero, one_mul, ← mul_sum]
    linear_combination x * v * two0 (K := K)
  · rw [NL.frontS, NL.mid, NL.mid_bind, play_bind]; erw [a]
    simp only [Option.bind_some, NL.eS, check, if_pos g2, sendK, play, play_chal]
    rw [show fx cs _ = cs (X0.length + 4) from congrArg cs (by simp [l]), e5]; simp only [Option.bind_some, if_pos x0, play, List.append_assoc]; rfl
variable [Fintype Cell] {ε : ℝ} (hP : P.OK ε) (kd : N.kd = 16 * P.H) (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m, dK (enc m) = (m.getD · 0)) {mk} (z : N.HZ P.w P.t mk J1 J2)
include hP kd h ho hd z
theorem sameS {cs s m x q n M f X v st Er} (ps : ∀ j, st (P.ps q j) = j) (u) (e1 : P.seed (cs 1) = some s)
    (e2 : ∀ h g a y c c', List.length h = n + 2 → (∀ j, c (P.ps q j) = c' (P.ps q j)) → play (fx cs) (tl s g a y c) h = play (fx cs) (tl s g a y c') h) (g2 : N.G2 P.w J2 m) (x0 : x ≠ 0) (l : X.length = n)
    (t : X.flatten = P.tape N (N.uE P.B m x (fun j => P.pt (P.ps q j)) M Er f)) (p : play (fx cs) (N.frontS o px P.w (N.G1 J1) (N.G2 P.w J2) f b0) [[], []] = some ([[], []] ++ X, m, x, v))
    (ev : v = dot N.kd (N.outF (m, x, v)).2.1 (N.yF P.w m x f)) : view (fx cs) (P.star N o px J1 J2 tl b0 f u) = view (fx cs) (P.simul N px enc dK tl st (N.uE P.B m x (fun j => P.pt (P.ps q j)) M Er f, fun c => P.gF N s f u c)) := by
  have gg : ∀ c < P.K1, ((ex0 (fun c : Fin P.K1 => P.gF N s f u c) c : P.kk) : K) = P.gF N s f u c := fun c l => by rw [ex0, dif_pos l]
  replace p := fx_hist _ _ _ [[], vec P.K1 fun c => (P.gF N s f u c : K)] _ _ (by rfl) p
  obtain ⟨_, rfl, p'⟩ := (NL.frontS_fol hd).sim _ _ _ _ p
  have o1 := z.off.1.trans z.off.2
  have yy : ∀ c < N.kd, yS N (N.outF (m, x, v)).2.1 v (fun c => N.yF P.w m x f c.1) c = N.yF P.w m x f c := by
    have a0 : (N.outF (m, x, v)).2.1 (N.pc 0) ≠ 0 := by simpa only [NL.outF, NL.Aw_nil m z.off.1, mul_zero, add_zero] using g2.1
    generalize (N.outF (m, x, v)).2.1 = A, N.yF P.w m x f = y at *
    have k : ∀ c < N.kd, y c = yE N (fun c => y c.1) c + pt1 (N.pc 0) (y (N.pc 0)) c := fun c l => by by_cases e : c = N.pc 0 <;> simp [yE, pt1, e, l]
    intro c l
    rw [yS, ev, show dot N.kd A y = _ from sum_congr rfl fun c m => congrArg _ (k c (mem_range.mp m)), ← dot, dot_add, dot_one o1, add_sub_cancel_left, mul_div_cancel_left₀ _ a0, ← k c l]
  simp only [view, star, simul, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e1, Option.bind_some, vec_congr gg, ← t]
  erw [p, p']
  simp only [Option.bind_some, NL.uE]
  rw [← vec_congr yy]
  refine congrArg _ (e2 _ _ _ _ _ _ (by simp [l]) fun j => ?_)
  rw [ps j]
  generalize P.pt (P.ps q j) = a
  have c0 : P.Cs N (N.co m.b m.c x) (yS N (N.outF (m, x, v)).2.1 v fun c => N.yF P.w m x f c.1) (fun i => (cmb P.B N.kd (f i.1)).eval a) a fun i => (cmb P.B N.kd (f i)).eval a := ⟨fun _ => rfl, by
    rw [cmb_congr _ yy]
    simp only [NL.yF, NL.g0, fun k => (NL.co_sum N P.w m.b m.c x (f · k)).symm, cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_hom, map_sum, map_mul, mul_sum, sum_mul, mul_assoc]
    exact sum_comm⟩
  have c1 := epsilon_spec ⟨_, c0⟩
  change colF _ _ _ _ _ = P.colS s _ (epsilon (P.Cs N (N.co m.b m.c x) (yS N (N.outF (m, x, v)).2.1 v _) _ a)) a
  generalize epsilon (α := ℕ → F) _ = e at c1 ⊢
  have ee : ∀ i < P.w, e i = (cmb P.B N.kd (f i)).eval a := by
    generalize hb : (fun i => (cmb P.B N.kd (f i)).eval a) = b at c0
    have k : ∀ i, (∀ j < 8, N.rm j ≠ i) → trunc P.w (fun i => e i - b i) i = 0 := fun i n => by
      unfold trunc; split_ifs with l; exacts [sub_eq_zero.mpr ((c1.1 ⟨⟨i, l⟩, n⟩).trans (c0.1 ⟨⟨i, l⟩, n⟩).symm), rfl]
    have := NL.co_sum N P.w m.b m.c x (trunc P.w fun i => e i - b i)
    rw [← NL.g0, NL.g0_nil fun u q y i w => k i fun j l r => ((z.pm j l).2.2.2.2.1 u q y).2 (r ▸ w), NL.cell_nil fun j l => k _ fun i r => ((z.pm i r).2.2.2.2.2 j l).1.symm] at this
    simp only [trunc, Fin.is_lt, if_true, map_sub, mul_sub, sum_sub_distrib, c0.2, c1.2, sub_self, mul_zero, zero_add] at this
    have := h.xj _ ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 x0))
    intro i l
    rw [congrFun hb i, ← sub_eq_zero]
    by_cases n : ∀ j < 8, N.rm j ≠ i
    · simpa [trunc, l] using k i n
    · push Not at n; obtain ⟨j, r, rfl⟩ := n; simpa [trunc, l] using this j r
  rw [colF, colS, vec_congr fun i l => congrArg ι (ee i l), cmb_congr _ gg, sum_congr rfl fun i _ => by rw [ee i i.2], ← epsilon_spec (gz_ex hP kd s f) a]
  congr 2
  simp only [gF, Subfield.coe_add, cmb, map_add, add_mul, sum_add_distrib, eval_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
/-- W valid, W' arbitrary. -/
theorem view_indep_witness (ok : P.TlOK tl) {st : Fin P.n → Fin P.t} (ps : ∀ q j, st (P.ps q j) = j) (W U W' U') (R : ∀ ω : N.Om P.w (Fin P.K1 → P.kk), N.Rel (N.bits P.w (N.tab mk W ω)) px) (S v)
    (g : P.GoodS N o px J1 J2 tl b0 fun n => S (List.take n v)) :
    (pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => view S (P.prover N o px J1 J2 tl (N.tab mk W ω) (U + ex0 ω.2)) = some v) =
      pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => view S (P.star N o px J1 J2 tl b0 (N.tab mk W' ω) (U' + ex0 ω.2)) = some v := by
  rw [hide hP kd h ho hd z ok ps W U R]
  simp only [view_fx S]
  generalize (fun n => S (v.take n)) = cs at *
  obtain ⟨s, m, x, q, n, e1, e2, lr, g1, g2, x0, g0, hM, k⟩ := runsS h.ni.2.1 ok g
  have u := (NL.uniE (W := W') (Ω := Fin P.K1 → P.kk) z h hP.mon (hP.pt.comp (Function.LeftInverse.injective (ps q))) (fun Y p => (Vw N o px J1 cs Y p + N.v0 m Y p) / b0) hM lr g1 g2 x0.1).add
    (fun ω (c : Fin P.K1) => P.gF N s (N.tab mk W' ω) (U' + ex0 ω.2) c) fun d => ⟨(0, d), fun ω => by
    rw [show N.tab mk W' (ω + (0, d)) = N.tab mk W' ω from funext₂ fun i c => by simp [NL.tab]]
    exact ⟨rfl, funext fun c => by simp [gF, ex0]; ring⟩⟩
  rw [← u.pr]
  refine congrArg pr (funext fun ω => ?_)
  obtain ⟨X, v', l, t, ev, p⟩ := k (N.tab mk W' ω) fun j => P.pt (P.ps q j)
  rw [sameS hP kd h ho hd z (ps q) _ e1 e2 g2 x0.1 l t p ev, and_iff_left g0]; rfl
end SP
#print axioms SP.view_indep_witness
end TowerProofs
