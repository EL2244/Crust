import TowerProofs.MaskedLaneFolds
import TowerProofs.MaskedVerifier
/-! Masked reference: the whole run follows VMX. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
namespace Mk
variable (k : Mk)
def secA : GM (List (Cl × M) × List M × (LV × List LV × LV × M) × M) := do
  let L ← k.plain 4 (← k.f.coins 5 (22 + lg k.f.neu)) z; let a ← k.secK; let CL ← L.mapM fun x => k.rpd 2 x.2; let v ← k.res a.2.2.2; pure (L, CL, a, v)
def tl2 (a b : LV → List (Tm × Tm)) (z : LV × Tm × LV × (LV → List (Tm × Tm))) : G (LV × LV × LV) := do
  let f := k.f; let j := f.LN + 16 - z.1.length; let r ← f.rounds j z.2.1; let GV := z.1 ++ r.1; let lo := min j 5; let e := eql (r.1.take lo); let es := eql (r.1.drop lo) ((f.mf + 31) / 2 ^ lo)
  ck [(dot (a GV ++ z.2.2.2 GV ++ b GV), ip es ((R es.length).map fun i => ip (sl z.2.2.1 (i * 2 ^ lo) (2 ^ lo)) e))] r.2; pure (GV, z.1, z.2.2.1)
def secQ (q : Lv) (KY : LV) (P : List LV) (cj : LV → Tm) (x : LV × M × LV × Tm × LV) : G (LV × LV × LV) := k.f.pins 1 x.1.length (k.f.lv.getD 1 q) >>= fun P' => raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o =>
  new (38 * q.t) (.opn 0 38 ((qsT q o).map bitM)) >>= fun w => k.f.levels k.f.lv.tail 1 P' x.1 (ip ((R q.t).map fun i => k.f.xM KY x.1 x.2.2.2.1 (sl w (38 * i) 38)) o (ip (o.drop (q.t + (q.t + 3) / 4)) x.2.2.2.2 (Fmt.quad x.2.1.p x.2.2.1 x.2.2.2.1))) >>=
  k.tl2 (k.f.wts q x.1.length P o) fun GV => [(x.2.2.2.1 + 1, cj GV), (x.2.2.2.1 * k.f.emT (GV.drop 6), x.2.1.b)]
def run2 (q : Lv) (s : MS) : G (((LV × LV) × MS) × LV × Tm × LV × LV) := rcv 37 >>= fun KY => say (.lag 3) >>= fun _ => { k.f with LN := k.f.LN + 1 }.pins 0 0 q >>= fun P => new k.f.ns (.stm 1 · k.f.ns) >>= fun S => say (.lag 14) >>= fun _ =>
  k.secA s >>= fun a => k.secT a.1.2.2.1.1 (fun rho => dot [(k.f.e1T k.po rho, a.1.2.2.2.a)] (k.f.kapT a.1.2.2.1.2.1 a.1.2.2.1.2.2.1 rho)) a.1.2.2.2 a.2 >>= fun t => k.secB S a.1.1 a.1.2.1 t.1 t.2 >>= fun b =>
  k.secF q P (k.f.v0 b.1.2.2.1 b.1.2.2.2) b.2 >>= fun x => k.secQ q KY P.1 (k.f.cjM (a.1.1.map (·.1)) b.1.2.1 b.1.2.2.2 b.1.1 t.1.2.2.1) x.1 >>= fun u => pure (((t.1.1, u.1), x.2), KY, x.1.2.2.2.1, u.2)
end Mk
namespace Cx
open Mk
variable {Msg Cell α β γ σ τ : Type} [Fintype Cell] {C : Cx Msg Cell} {k : Mk} {R : α → β → Prop}
local notation "S0" => C.c.src k.f.X
theorem Run.le {p : IOP Msg Cell Msg γ} {l a} (h : C.Run p l a) : ∀ {l'}, List.Forall₂ (fun i j => i = j ∨ ∃ t u, i = .chk t ∧ j = .chk u ∧ C.D u = C.D t) l l' → C.Run p l' a := by
  induction h with
  | ret => intro _ x; cases x; exact .ret
  | nonce _ i => exact fun x => .nonce (i x)
  | snd2 _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, _ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩⟩); exact .snd2 (i (.cons (.inl rfl) x))
  | opn _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .opn (i (.cons (.inl rfl) x))
  | chk _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, rfl, e⟩, x⟩); exacts [.chk fun z => i z x, .chk fun z => i (e ▸ z) x]
  | snd _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .snd (i x)
  | coin _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .coin fun y a b => i y a b x
  | com _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .com (i x)
  | stm _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .stm fun a => i a x
  | lag _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .lag fun a => i a x
  | opn0 _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .opn0 (i x)
  | nz _ i => rintro _ (_ | ⟨rfl | ⟨_, _, ⟨⟩, _⟩, x⟩); exact .nz fun a => i a x
variable (C γ) in
/-- as TK, for runs whose result satisfies Cn -/
def TC (Cn : α → Prop) (m : G α) (P : (β → IOP Msg Cell Msg γ) → IOP Msg Cell Msg γ) (R : α → β → Prop) : Prop :=
  ∀ n k l a, Cn (m n).1 → (∀ b, R (m n).1 b → C.Run (k b) l a) → C.Run (P k) ((m n).2.2 ++ l) a
theorem TC.bind {Cn} {R' : σ → τ → Prop} {m P} {f : α → G σ} {Q : β → (τ → _) → _} (h : C.TK γ m P R) (g : ∀ a b, R a b → C.TC γ Cn (f a) (Q b) R') : C.TC γ Cn (m >>= f) (fun k => P fun b => Q b k) R' :=
  fun n k l a c x => List.append_assoc .. ▸ h n _ _ a fun b r => g _ b r _ k l a c x
theorem tc_use {Cn : α → Prop} {m P} {H : Prop} (u : ∀ n, Cn (m n).1 → H) (h : H → C.TC γ Cn m P R) : C.TC γ Cn m P R := fun n k l a c => h (u n c) n k l a c
theorem tl2_tc {X : G _} {a b b' P} {R : LV × LV → β → Prop} {φ : LV × LV × LV → σ} {ψ : β → τ} {Cn} {R' : σ → τ → Prop} (h : C.TK γ (X >>= k.f.tl a b') P R) (e : ∀ z, Cn (φ z) → C.SS (b z.1) = C.SS (b' z.1))
    (r : ∀ z o, R z.2 o → R' (φ z) (ψ o)) : C.TC γ Cn (X >>= k.tl2 a b >>= fun z => pure (φ z)) (fun k => P fun o => k (ψ o)) R' := fun n kk l o c x => by
  have fr : ∀ l : List Ins, List.Forall₂ (fun i j => i = j ∨ ∃ t u, i = .chk t ∧ j = .chk u ∧ C.D u = C.D t) l l := fun _ => List.forall₂_same.mpr fun _ _ => .inl rfl
  refine (h n _ l o fun y w => x _ (r ((X >>= k.tl2 a b) n).1 y w)).le (List.rel_append ?_ (fr _))
  refine List.append_nil ((X >>= k.f.tl a b') n).2.2 ▸ List.rel_append (List.rel_append (fr _) (List.rel_append (fr _) (.cons (.inr ⟨_, _, rfl, rfl, ?_⟩) .nil))) .nil
  have := e _ c
  simp only [SS] at this
  simp only [D_prs, D_dot, List.map_append, List.sum_append, List.map_cons]; congr 5; exact congrArg (_ + ·) this
theorem qryRead {L : LvX Q Cell Msg} {q : Lv} {nw t r0} {P : List LV} {d A zs} {al : LV} {bl v} {xT : LV → Tm} {π : (ℕ → Q) → L.Q} (n2 : L.np = q.np) (n3 : L.t = q.t)
    (e : L.qch = C.c.rd q.gq (fun w => (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np))))
    (s : ∀ (o : LV) (w : ℕ → Q), o.length = q.t + (q.t + 3) / 4 + q.np → (∀ i < o.length, w i = C.D (g o i)) → (qsT q o).length = q.t ∧
      List.Forall₂ (fun x (u : Fin L.c.n) => C.pos (bitM x) = u ∧ ∀ GV : LV, GV.length = k.f.LN + 16 → L.ge u (C.dl (GV.drop r0)) = C.D (k.f.geT r0 GV x)) (qsT q o) (L.ps (π w)))
    (hx : ∀ c : LV, c.length = nw → mle zs (L.dec (C.enc (C.dl c))) = C.D (xT c)) (p : P.length = q.np ∧ ∀ j < q.np, ∀ GV : LV, GV.length = k.f.LN + 16 →
      tenE 0 (eqP ((d.eta j).drop L.R)) (C.dl (GV.drop r0)) = C.D (prod 1 ((List.range' r0 (k.f.LN + 16 - r0)).map fun i => g GV i + g (P.getD j []) i + 1))) (b : ∀ j < q.np, bl j = C.D (g al j))
    {F : LV → LV → G α} {K : Ev Q → Q → (β → _) → _} (c : ∀ o w A', (∀ GV : LV, GV.length = k.f.LN + 16 → A' (C.dl (GV.drop r0)) = A (zs ++ C.dl (GV.drop r0)) + C.SS (k.f.wts q r0 P o GV)) →
      C.TK γ (F o w) (K A' (C.D (ip ((ReferenceVerifier.R q.t).map fun i => xT (sl w (nw * i) nw)) o (ip (o.drop (q.t + (q.t + 3) / 4)) al v)))) R) :
    C.TK γ (raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o => new (nw * q.t) (.opn t nw ((qsT q o).map bitM)) >>= F o) (fun k => L.qryX t d zs A (C.D v) bl fun A' u => K A' u k) R := by
  simp only [LvX.qryX, e]
  refine TK.bind (C := C) (γ := γ) (R' := R) (tr_raw (b := q.gq) (n := q.t + (q.t + 3) / 4 + q.np) (lab := L.lq) (f := pure) (k := .ret)
    (π := fun w => (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np)))
    (R := fun o z => ∃ w, o.length = q.t + (q.t + 3) / 4 + q.np ∧ (∀ i < o.length, w i = C.D (g o i)) ∧ z = (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np))) fun o lo w hw => tr_ret ⟨w, lo, lo ▸ hw, rfl⟩)
    (f := fun o => new (nw * q.t) (.opn t (nw) ((qsT q o).map bitM)) >>= F o) ?_
  rintro o _ ⟨w, lo, hw, rfl⟩ n k' is a x
  obtain ⟨lq, s⟩ := s o w lo hw
  refine reads_run (List.forall₂_map_left_iff.mpr (s.imp fun _ _ y => y.1)) _ _ ?_
  have sp : ∀ F : ℕ → Q, ∑ j : Fin (L.np + L.t), w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np) * F j =
      ∑ j ∈ range q.np, C.D (g (o.drop (q.t + (q.t + 3) / 4)) j) * F j + ∑ i ∈ range q.t, C.D (g o i) * F (L.np + i) := fun F => by
    rw [Fin.sum_univ_eq_sum_range fun j => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np) * F j, sum_range_add, n2, n3]
    exact congrArg₂ _ (sum_congr rfl fun j t => by have := mem_range.mp t; rw [if_pos this, hw _ (by omega)]; simp [g])
      (sum_congr rfl fun j t => by have := mem_range.mp t; rw [if_neg (by omega), Nat.add_sub_cancel_left, hw _ (by omega)])
  refine (congrArg (fun u => C.Run (K _ u k') _ a) ?_).mp (c o (vars n (nw * q.t)) _ (fun GV lg => ?_) _ k' is a x)
  · rw [sp (L.vl _ _ _), D_ip _ _ _ _ q.t (by simp [ReferenceVerifier.R]), D_ip _ _ _ _ q.np (by simp; omega), add_comm, add_comm _ (C.D v), add_assoc]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun j t => by rw [TowerProofs.Lv.vl, if_pos (n2 ▸ mem_range.mp t), b j (mem_range.mp t)]; simp) (sum_congr rfl fun i t => ?_))
    have t := mem_range.mp t
    have u := Nat.mul_le_mul_left (nw) (Nat.succ_le_of_lt t)
    rw [Nat.mul_succ] at u
    have e : C.vals (n + nw * i) (nw) = C.dl (sl (vars n (nw * q.t)) (nw * i) (nw)) := by
      rw [← dl_vars]; congr; exact List.ext_getElem (by simp [sl, vars]; omega) fun j _ _ => by simp [sl, vars, add_assoc]
    rw [TowerProofs.Lv.vl, if_neg (by omega), Nat.add_sub_cancel_left, ReferenceVerifier.R, g_map _ t, mul_comm]
    simp only [List.length_map, lq, List.getElem?_map, List.getElem?_range t, Option.map_some, Option.getD_some, e, pow_zero, pow_one]
    rw [hx _ (by simp [sl, vars]; omega)]
  · simp only
    rw [sp fun j => if j < L.np then tenE 0 (eqP ((d.eta j).drop L.R)) (C.dl (GV.drop r0)) else ((L.ps (π w))[j - L.np]?.map fun x : Fin L.c.n => L.ge x (C.dl (GV.drop r0))).getD 0, SS, wts, List.map_append, List.sum_append, List.map_map, List.map_map, add_comm (∑ j ∈ range q.np, _)]
    refine congrArg _ (congrArg₂ _ (Eq.trans ?_ (sum_zq (fun x => C.D (k.f.geT r0 GV x)) _ _).symm)
      (Eq.trans ?_ (sum_zq (fun x => C.D (prod 1 ((List.range' r0 (k.f.LN + 16 - r0)).map fun j => g GV j + g x j + 1))) _ _).symm))
    · rw [lq]; refine sum_congr rfl fun i t => ?_
      have t := mem_range.mp t
      have t1 : i < (qsT q o).length := by omega
      have t2 := s.length_eq ▸ t1
      rw [if_neg (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem t1, List.getElem?_eq_getElem t2]
      exact congrArg _ ((s.get t1 t2).2 GV lg)
    · rw [p.1]; refine sum_congr rfl fun j t => ?_
      have t := mem_range.mp t
      have t1 : j < P.length := p.1 ▸ t
      have := p.2 j t GV lg
      rw [List.getD_eq_getElem _ _ t1] at this
      rw [if_pos (n2 ▸ t), List.getElem?_eq_getElem t1, this]; rfl
theorem tr_snd4 {F : LV → LV → LV → LV → G α} {K} (h : ∀ a b c d, C.Tr γ (F [a] [b] [c] [d]) (K (C.enc (C.dl [a, b, c, d]))) R) :
    C.Tr γ (rcv 1 >>= fun a => rcv 1 >>= fun b => rcv 1 >>= fun c => rcv 1 >>= F a b c) (.send 8 K) R :=
  fun v k l a x => .snd2 (.snd2 (.snd2 (.snd (n := 4) (h (.var v) (.var (v + 1)) (.var (v + 2)) (.var (v + 3)) _ k l a x))))
theorem gm_rr {n S nw} {Fs : List (AV Q n)} (h : List.Forall₂ (C.Rr S) nw Fs) : ∀ i, C.Rr S (gm nw i) (Fs.getD i (AV.c 0)) := by
  induction h with
  | nil => exact fun _ => ⟨Z_pub _, fun s _ => (ev_z s).symm⟩
  | cons a _ i => intro j; cases j; exacts [a, i _]
variable {D : Pads} {St e y w1 A zc fl q L} (h : C.HM k.f D k.po St e y w1 A zc fl q L)
include h
theorem mpins (ky) : C.TK γ ({ k.f with LN := k.f.LN + 1 }.pins 0 0 q) ((L ky).comX C.dK) fun P d => P.1.length = q.np ∧ ∀ i < q.np, C.Eta k.f (d.eta i) (P.1.getD i []) ∧ d.al i = C.D (g P.2.1 i) ∧ d.de i = C.D (g P.2.2 i) :=
  fun n kk is a x => .com (by
  obtain ⟨π, e, p⟩ := h.pin ky
  obtain ⟨-, n2, -, -, z, -⟩ := h.lv ky
  simp only [pins, n2, e, if_neg z] at x ⊢
  rw [show 4 * q.np = 2 * (q.np + q.np) by omega]
  refine tr_raw (C := C) (γ := γ) (R := fun (P : List LV × LV × LV) (d : Pd Q) => P.1.length = q.np ∧ ∀ i < q.np, C.Eta k.f (d.eta i) (P.1.getD i []) ∧ d.al i = C.D (g P.2.1 i) ∧ d.de i = C.D (g P.2.2 i))
    (π := π) (b := q.gf + k.f.X) (n := q.np * (k.f.LN + 1 + 16 - 0)) (fun o lo w hw => ?_) n kk is a x
  refine tr_snd2 fun a d la _ => tr_ret ⟨by simp [ReferenceVerifier.R], fun j t => ?_⟩
  have : (((ReferenceVerifier.R q.np).map ({ k.f with LN := k.f.LN + 1 }.ptT 0 0 o)).getD j []) = { k.f with LN := k.f.LN + 1 }.ptT 0 0 o j := by simp [ReferenceVerifier.R, List.getD, t]
  exact ⟨(congrArg (C.Eta k.f _) this).mpr (p o w lo (lo ▸ hw) j t), (dK_enc _ _).trans (by rw [g_left _ (by omega)]), (dK_enc _ _).trans (by rw [← la, g_app])⟩)
local notation "sw" => fun i => IndexMaps.brev k.f.sp (D.lw i)
local notation "spp" => fun i j => IndexMaps.brev k.f.sp (D.lp i j)
local notation "NI" => 9 + lg k.f.neu
/-- decidable: the slots of all pads of the lane, as the reference takes them -/
structure PG (k : Mk) (D : Pads) (A : Clms Q) (N : ℕ) (kl sb : ℕ → ℕ) (k1 : ℕ) : Prop where
  pl : PL D k.po (2 * (9 + lg k.f.neu + 13)) N kl sb ∧ sb 3 = 0 ∧ k.f.gg = 0 ∧ D.gb = lg (D.rl.length + 12)
  p1 : ∀ i < 1 + 2 * A.off 8 + (A.nf + 2), D.lw (k1 + i) = k.po + (sb 0 + 2 * (9 + lg k.f.neu + 13) + 8 + i)
  p2 : sb 0 + 2 * (9 + lg k.f.neu + 13) + 8 + (1 + 2 * A.off 8 + (A.nf + 2)) ≤ N
  p3 : ∃ sn ce, simG D k.po (k1 + 1 + 2 * A.off 8) A.nf N (A.nf + 2 + D.rl.length) (k.f.GS.map ksT) ([], sb 0 + 2 * (9 + lg k.f.neu + 13) + 8 + (1 + 2 * A.off 8 + (A.nf + 2)), A.nf + 2, D.rl) = some (sn, ce, A.nf + 2 + D.rl.length, [])
attribute [local irreducible] Mk.plain secK preY mlayersX dvM Fmt.ch pw in
theorem secA_tr {S S' : (ℕ → Q) × Q × Q → Prop} {N N' nv sq kl sb k1 ln lab lb d1 E1} (H : ∀ c < N, ∀ s, S s → trunc (2 ^ k.f.sp) s.1 (IndexMaps.brev k.f.sp (k.po + c)) = C.wt k s 1 c) (G : PG k D A N kl sb k1)
    (H' : C.PadOK nv S' k sq 0 2 0 N') (n4 : 4 ≤ N') (s1 : ∀ s, S' s → s.2.1 = 0 ∧ S (0, s.2)) (s2 : S (0, 0, 0) ∧ S (d1, E1, 0)) :
    C.Tr γ (k.secA (#[], 0, [])) (chalL lab (C.c.rd (5 + k.f.X) fun w (i : Fin (NI + 13)) => w i) fun t => (mlayersX C.dK S0 k.f.X sw spp (NI) IndexMaps.ns e kl 3 (List.ofFn t) (AV.c 0)).bind fun l =>
      (C.preY k D y A zc fl k1 ln).bind fun a => send 8 fun u => check ((l.2 ++ a.2).length + 4 ≤ 2 ^ D.gb) <| chalL lb (C.c.rd (D.gb + k.f.X) (· 0)) fun b =>
      let r := (l.2 ++ a.2).length; let F := (AV.sum (r + 4) fun i => b ^ (i + 1) • if i < r then (l.2 ++ a.2).getD i (AV.c 0) else (l.1 (i - r)).2) + a.1.2.2
      .ret (l.1, a.1.1, fun p => a.1.2.1 p + (F.1 (eqT p) + F.1 0), (AV.c (F.1 0) + AV.sum (r + 4) fun i => b ^ (i + 1) • if i < r then AV.c 0 else AV.M sq 0 (C.dK u) (i - r) : AV Q nv), u))
      fun a b => (∃ x0 x1 x2 x3 u0 u1 u2 u3, a.1.1 = [x0, x1, x2, x3] ∧ a.1.2.1 = [u0, u1, u2, u3]) ∧ (∀ j x, a.1.1[j]? = some x → C.RLM k.f j x.1 (b.1 j).1) ∧ (∀ i < 4, C.Rr S' (gm a.1.2.1 i) (AV.M (n := nv) sq 0 (C.dK b.2.2.2.2) i)) ∧
        k.f.sp ≤ a.1.2.2.1.1.length ∧ b.2.1 = (C.dl a.1.2.2.1.1).take k.f.sp ∧ C.Rr S' a.1.2.2.2 b.2.2.2.1 ∧ a.2.2 = (4, []) ∧
        ∀ rho : LV, rho.length = k.f.sp → eqT (C.dl rho) = d1 → b.2.2.1 (C.dl rho) = E1 * C.D a.1.2.2.2.a + C.D (k.f.kapT a.1.2.2.1.2.1 a.1.2.2.1.2.2.1 rho) := by
  obtain ⟨⟨g1, g2, g3, g4⟩, g5, g6, sn, ce, g7⟩ := G
  simp only [secA, gm_bind, gm_liftM, gm_pure, G.assoc, G.pure_bind, coins]
  refine tr_raw fun c l w hw => ?_
  rw [ofFn_0 _ l hw (by omega), List.take_of_length_le (by rw [dl_len]; omega)]
  refine Tr.bind (mplain_tr H h g1 3 (by omega) c _ _ _ g2.symm ⟨Z_pub _, fun s _ => (ev_z s).symm⟩) ?_
  rintro ⟨X, t1, _⟩ l ⟨o1, o2, o3, n1, rfl, o5, o6⟩
  refine Tr.bind (mpre_tr h H g3 (o3 ▸ g5) (o3 ▸ g6) (o3 ▸ g7)) ?_
  rintro ⟨⟨c, pt, bp, v⟩, t2, _⟩ a ⟨a1, a2, a3, a4, n2, rfl, a6, a7⟩
  dsimp only at o1 o2 a1 a2 a3 a4
  iterate 4 (obtain _ | ⟨_, X⟩ := X; · cases o1)
  cases List.length_eq_zero_iff.mp (by simpa using o1 : X.length = 0)
  rename_i x0 x1 x2 x3
  simp only [List.mapM_cons, List.mapM_nil, gm_bind, gm_pure, rpd_eq, G.assoc, G.pure_bind, res_eq, List.nil_append]
  refine tr_snd4 fun y0 y1 y2 y3 => ?_
  have fa : List.Forall₂ (C.Rr S) (n1 ++ n2) (l.2 ++ a.2) := List.rel_append o5 a6
  have lr : (l.2 ++ a.2).length = D.rl.length + 8 := by rw [List.length_append, ← o5.length_eq]; omega
  generalize n1 ++ n2 = nw at fa ⊢
  generalize l.2 ++ a.2 = Fs at fa lr ⊢
  have hl : nw.length = Fs.length := fa.length_eq
  have b := fun i (u : i < 4) => (H'.sub 0 (c := cnt 2 (t2, 0, nw)) (b := 4) ⟨by omega, rfl, rfl⟩).rr (m := [y0, y1, y2, y3]) u u (dK_enc _ i)
  have ua : ∀ i < 4, ∀ (d : ℕ → Q) E, C.ev (d, E, 0) (gm (k.mkM 2 (t2, 0, nw) [y0, y1, y2, y3]) i) = C.D (g [y0, y1, y2, y3] i) := fun i u d E => by rw [gm_mkM _ _ _ _ _ u, ev_one]; simp [wt]
  show C.Tr γ ((fun U => (fun rs : List M => k.f.ch (lg rs.length) >>= fun b => pure (([x0, x1, x2, x3], U, (c, pt, bp, v), dvM (((pw b (rs.length + 1)).tail.map pb).zip rs) v []), t2, 4, []))
    (nw ++ [dvM [] (gm U 0 + x0.2) []] ++ [dvM [] (gm U 1 + x1.2) []] ++ [dvM [] (gm U 2 + x2.2) []] ++ [dvM [] (gm U 3 + x3.2) []])) (k.mkM 2 (t2, 0, nw) [y0, y1, y2, y3])) _ _
  have ex : ∃ u0 u1 u2 u3, k.mkM 2 (t2, 0, nw) [y0, y1, y2, y3] = [u0, u1, u2, u3] := ⟨_, _, _, _, rfl⟩
  generalize k.mkM 2 (t2, 0, nw) [y0, y1, y2, y3] = U at b ua ex ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, hl]
  rw [check, if_pos (by rw [g4, lr]; exact le_lg _), g4, show D.rl.length + 12 = Fs.length + 4 by omega]
  refine tr_ch (C := C) fun be => ?_
  have z := fun j x e => (o2 j x e).2
  have key : ∀ s, S s → C.ev s (dvM (((pw be (Fs.length + 4 + 1)).tail.map pb).zip (nw ++ [dvM [] (gm U 0 + x0.2) [], dvM [] (gm U 1 + x1.2) [], dvM [] (gm U 2 + x2.2) [], dvM [] (gm U 3 + x3.2) []])) v []) =
      ((AV.sum (Fs.length + 4) fun i => C.D be ^ (i + 1) • if i < Fs.length then Fs.getD i (AV.c 0) else (l.1 (i - Fs.length)).2) + a.1.2.2).1 s.1 +
      ∑ i ∈ range (Fs.length + 4), C.D be ^ (i + 1) * if i < Fs.length then 0 else C.ev s (gm U (i - Fs.length)) := fun s x => by
    rw [ev_ipm s _ _ _ (Fs.length + 4) (List.forall_mem_append.mpr ⟨fun x m => by obtain ⟨i, a, rfl⟩ := List.getElem_of_mem m; exact List.getD_eq_getElem _ Mk.z a ▸ (gm_rr fa i).1, by
      simp [((b 0 (by omega)).1.add (z 0 _ rfl).1).lin, ((b 1 (by omega)).1.add (z 1 _ rfl).1).lin, ((b 2 (by omega)).1.add (z 2 _ rfl).1).lin, ((b 3 (by omega)).1.add (z 3 _ rfl).1).lin]⟩) (by simp [hl]),
      AV.add_v, AV.sum_v, a4.2 s x, add_right_comm _ (C.ev s v), ← sum_add_distrib]
    refine congrArg (· + _) (sum_congr rfl fun i m => ?_)
    have m := mem_range.mp m
    rw [pw_tail _ _ m, AV.smul_v, ← mul_add]; congr 1; split_ifs with u
    · rw [(gm_rr fa i).2 s x, add_zero, gm, gm, List.getD_append _ _ _ _ (by omega)]; rfl
    · rw [gm, List.getD_append_right _ _ _ _ (by omega), hl]
      obtain e | e | e | e : i - Fs.length = 0 ∨ i - Fs.length = 1 ∨ i - Fs.length = 2 ∨ i - Fs.length = 3 := by omega
      all_goals rw [e, (z _ _ rfl).2 s x, add_comm]; exact (ev_lin s (fun _ m => by cases m) _).trans (by simp)
  obtain ⟨u0, u1, u2, u3, eu⟩ := ex
  refine tr_ret ⟨⟨_, _, _, _, _, _, _, _, rfl, eu⟩, fun j x e => (o2 j x e).1, b, a1, a2, ⟨a4.1.lin _, fun s x => ?_⟩, rfl, fun rho u e => ?_⟩
  · rw [AV.add_v, AV.c_v, AV.sum_v]
    refine Eq.trans (congrArg _ (sum_congr rfl fun i m => ?_)) (key _ (s1 s x).2).symm
    rw [AV.smul_v]; congr 1; split_ifs; exacts [rfl, (b _ (by have := mem_range.mp m; omega)).2 s x]
  · have k1 := key _ s2.1; have k2 := key _ s2.2
    rw [sum_congr rfl fun i m => show _ = C.D be ^ (i + 1) * if i < Fs.length then 0 else C.D (g [y0, y1, y2, y3] (i - Fs.length)) by
      split_ifs; rfl; rw [ua _ (by have := mem_range.mp m; omega)]] at k1 k2
    simp only [ev, zero_mul, add_zero] at k1 k2
    dsimp only; rw [a3 rho u, e]
    linear_combination k1 - k2 + Subtype.val ((AV.sum (Fs.length + 4) fun i => C.D be ^ (i + 1) • if i < Fs.length then Fs.getD i (AV.c 0) else (l.1 (i - Fs.length)).2) + a.1.2.2) 0 * tw
end Cx
end TowerProofs.ReferenceVerifier
