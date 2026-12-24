import TowerProofs.MaskedSections
import TowerProofs.MaskedVerifierEvaluators
/-! Masked reference: layers and the products of the lane. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
namespace Mk
variable (k : Mk)
abbrev pb (t : Tm) : M := ⟨t, 0, 0, false, 0⟩
theorem gm_get (s) : (get : GM MS) s = pure (s, s) := rfl
theorem gm_mod (φ : MS → MS) (s) : (modify φ : GM PUnit) s = pure (⟨⟩, φ s) := rfl
theorem dt0 (c s) : k.dt [] c s = pure (dvM [] c [], s) := rfl
theorem dt1 (a x c s) : k.dt [(pb a, x)] c s = pure (dvM [(pb a, x)] c [], s) := rfl
theorem dt2 (a x b y c s) : k.dt [(pb a, x), (pb b, y)] c s = pure (dvM [(pb a, x), (pb b, y)] c [], s) := rfl
theorem ipm_eq (a b c s) : k.ipm a b c s = pure (dvM ((a.map pb).zip b) c [], s) := k.dt_lin (zip_pub a b) c s
theorem res_eq (v) (s : MS) : k.res v s = k.f.ch (lg s.2.2.length) >>= fun b => pure (dvM (((pw b (s.2.2.length + 1)).tail.map pb).zip s.2.2) v [], s.1, s.2.1, []) := by
  simp only [res, gm_bind, gm_liftM, G.assoc, G.pure_bind, gm_get, gm_mod, ipm_eq]
theorem rpd_eq (pl x s) : k.rpd pl x s = rcv 1 >>= fun m => pure (gm (k.mkM pl s m) 0, push (adv pl s m.length) (dvM [] (gm (k.mkM pl s m) 0 + x) [])) := by
  simp only [rpd, gm_bind, rv_eq, G.assoc, G.pure_bind, az_eq, dt0, gm_pure]
def stp (fm : List M) (ks : List ℕ) (y : M × List (List ℕ × M)) (i : ℕ) : GM (M × List (List ℕ × M)) := match y.2.lookup (ks.take i) with
  | some x => pure (x, y.2)
  | none => do let x ← k.dt [(y.1, gm fm (ks.getD (i - 1) 0))]; let x ← (if i < ks.length then k.rpd 1 x else pure x); pure (x, (ks.take i, x) :: y.2)
def grp (fm : List M) (cf : List (Option ℕ) → Tm) (s : List (M × M) × List (List ℕ × M)) (t : List (Option ℕ)) : GM (List (M × M) × List (List ℕ × M)) := do
  let y ← (List.range' 2 ((ksT t).length - 1)).foldlM (k.stp fm (ksT t)) (gm fm ((ksT t).headD 0), s.2); pure (s.1 ++ [(pb (cf t), y.1)], y.2)
end Mk
/-- prefixes seen (re-padded or not), next slot, next word, triples left -/
abbrev PS := List (List ℕ × Bool) × ℕ × ℕ × List (ℕ × ℕ × ℕ)
section
variable (D : Pads) (po k2 nf N tot : ℕ)
def simI (pre : List ℕ) : List ℕ → ℕ → PS → Option PS
  | [], _, s => some s
  | x :: l, u, s => match s.1.lookup (pre ++ [x]) with
    | some b => if b ∧ l ≠ [] then simI (pre ++ [x]) l (D.ui (pre ++ [x])) s else none
    | none => if D.lp (k2 + u) (k2 + x) = po + s.2.1 ∧ x < nf ∧ s.2.1 < N then (if l = [] then some ((pre ++ [x], false) :: s.1, s.2.1 + 1, s.2.2) else
      if D.ui (pre ++ [x]) = s.2.2.1 ∧ D.lw (k2 + s.2.2.1) = po + (s.2.1 + 1) ∧ s.2.1 + 1 < N ∧ s.2.2.1 < tot ∧ s.2.2.2.head? = some (s.2.2.1, u, x) then
        simI (pre ++ [x]) l s.2.2.1 ((pre ++ [x], true) :: s.1, s.2.1 + 2, s.2.2.1 + 1, s.2.2.2.tail) else none) else none
def simG : List (List ℕ) → PS → Option PS
  | [], s => some s
  | (x :: l) :: r, s => if x < nf then (simI D po k2 nf N tot [x] l x s).bind (simG r) else none
  | _, _ => none
end
inductive Only : ℕ → List Ins → ℕ → Prop
  | nil {n} : Only n [] n
  | cons {n l m} : Only (n + 1) l m → Only n (.snd n 1 :: l) m
theorem Only.app {a b c l l'} (h : Only a l b) (g : Only b l' c) : Only a (l ++ l') c := by induction h with
  | nil => exact g
  | cons _ i => exact .cons (i g)
namespace Cx
open Mk
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell} {k : Mk} {S : (ℕ → Q) × Q × Q → Prop}
local notation "S0" => C.c.src k.f.X
theorem Only.run {n l m} (h : Only n l m) {p : IOP Msg Cell Msg γ} {r o v} : ∀ {a t}, n = v + a → m = v + t → C.Run p (.snd v t :: r) o → C.Run p (.snd v a :: (l ++ r)) o := by
  induction h with
  | nil => rintro a t rfl e x; rwa [Nat.add_left_cancel e]
  | cons _ i => rintro a t rfl e x; exact .snd2 (i rfl e x)
theorem mkM_h {pl t i} {m : LV} (l : i < m.length) : (gm (k.mkM pl t m) i).h = true ∧ (gm (k.mkM pl t m) i).p = g m i := k.gm_mkM pl m t i l ▸ ⟨one_h .., one_p ..⟩
theorem Rr.mul {n sw sp j μ a b x y d c} {F : AV Q n} (u : x.h = true ∧ C.D x.p = μ a) (v : y.h = true ∧ C.D y.p = μ b) (p : C.Rr S x (AV.M (n := n) sw j μ a)) (q : C.Rr S y (AV.M (n := n) sw j μ b))
    (e : ∀ s, S s → trunc (2 ^ n) s.1 (sp (j + a) (j + b)) = s.2.1 * C.D d) (w : ∀ s, S s → F.1 s.1 = (AV.mul (n := n) sw sp j μ a b).1 s.1 + C.ev s c) : C.Rr S (dvM [(x, y)] c [d]) F :=
  ⟨Z_h (by simp [dvM, u.1, v.1]), fun s z => by
    rw [w s z, ev_mul s u.1 v.1, ← p.2 s z, ← q.2 s z, u.2, v.2, ← e s z]; simp only [AV.mul, AV.add_v, AV.smul_v, AV.c_v, AV.pad_v, AV.M_v, pm]; linear_combination (-2 * (μ a * μ b)) * tw⟩
theorem Rr.lin {n p c} {F : AV Q n} (h : ∀ x ∈ p, x.1.h = false ∧ C.Z x.2) (z : C.Z c) (w : ∀ s, S s → F.1 s.1 = (p.map fun x => C.D x.1.p * C.ev s x.2).sum + C.ev s c) : C.Rr S (dvM p c []) F :=
  ⟨z.lin _, fun s x => (w s x).trans (ev_lin s h c).symm⟩
variable {D : Pads} {N : ℕ} (H : ∀ c < N, ∀ s, S s → trunc (2 ^ k.f.sp) s.1 (IndexMaps.brev k.f.sp (k.po + c)) = C.wt k s 1 c)
local notation "sw" => fun i => IndexMaps.brev k.f.sp (D.lw i)
local notation "spp" => fun i j => IndexMaps.brev k.f.sp (D.lp i j)
local notation "NI" => 9 + lg k.f.neu
include H
theorem padRun {j c m} (h : ∀ i < m, D.lw (j + i) = k.po + (c + i)) (l : c + m ≤ N) : C.PadOK k.f.sp S k sw j 1 c m := fun i u s x => by simp only [h i u]; exact H _ (by omega) s x
def Bl (l : ℕ) : ℕ := (if l = 0 then 0 else 28) + 2 * IndexMaps.ns l
/-- slots of the layers' pads: kl l = first pad, sb l = first slot -/
def PL (D : Pads) (po a N : ℕ) (kl sb : ℕ → ℕ) : Prop := ∀ l < 4, (∀ i < a + 3, D.lw (kl l + i) = po + (sb l + i)) ∧ D.lp (kl l + a + 0) (kl l + a + 1) = po + (sb l + a + 3) ∧
  (∀ i < Bl l, D.lw (kl l + a + 3 + i) = po + (sb l + a + 4 + i)) ∧ sb l + a + 4 + Bl l ≤ N ∧ (l ≠ 0 → sb (l - 1) = sb l + a + 4 + Bl l)
variable {St e y w1 A zc fl q L} (h : C.HM k.f D k.po St e y w1 A zc fl q L) {kl sb} (P : PL D k.po (2 * (9 + lg k.f.neu + 13)) N kl sb)
include h P
theorem mfront_tr {α β} {R : α → β → Prop} {l} (hl : l < 4) {c : LV} {v V} {t : MS} (z : t.1.size = sb l) (x : C.Rr S v V) {K : LV → Tm → M → MS → G α} {Y}
    (n : ∀ (rho : LV) al v V r F (u : MS), rho.length = NI + 13 → C.Rr S v V → C.Rr S r F → u.1.size = sb l + 2 * (NI + 13) + 4 → u.2 = (t.2.1, t.2.2 ++ [r]) →
      C.Tr γ (K rho al v u) (Y ((((C.dl rho).take (NI), (C.dl rho).drop (NI), C.D al), V), [F])) R) :
    C.Tr γ ((ReferenceVerifier.R (NI + 13)).foldlM (m := GM) (fun s i => do let m ← k.rv 1 2; let x ← k.f.ch 1; pure (s.1 ++ [x], ← k.dt [(g c i, gm m 0 + gm m 1), (x, gm m 0), (fr x 1, gm m 1)] s.2)) ([], v) t >>= fun s =>
      k.rv 1 3 s.2 >>= fun m => k.az [(gm m.1 0, gm m.1 1)] (gm m.1 2 + s.1.2) m.2 >>= fun u => k.f.ch 2 >>= fun al => K s.1.1 al (dvM [(pb al, gm m.1 0), (pb (fr al 1), gm m.1 1)] (gm m.1 2) [] +
        pb (tabT (7 + l) (FP (NI) s.1.1 al [1] (k.f.cfv l (eqt (sl s.1.1 3 (lg k.f.neu)) k.f.neu) (eqt (sl s.1.1 (3 + lg k.f.neu) 6)))))) u.2)
      ((mfrontX (n := k.f.sp) C.dK S0 k.f.X sw spp (NI) e (kl l) l (C.dl c) V).bind Y) R := by
  obtain ⟨p1, p2, -, p4, -⟩ := P l hl
  have p := padRun H p1 (by omega)
  simp only [mfrontX, resid, PrePcsSections.assoc, IP.bind, chal_bind, rv_eq, az_eq, G.assoc, G.pure_bind]
  refine Tr.bind (mrep (d := 2) (pl := 1) (j := kl l) (F := fun i v m x => dvM [(pb (g c i), gm m 0 + gm m 1), (pb x, gm m 0), (pb (fr x 1), gm m 1)] v []) (p.sub 0 ⟨by omega, rfl, z⟩) []
    (fun x i s => by simp only [gm_bind, gm_liftM, G.assoc, G.pure_bind, gm_pure, rv_eq]; rfl) (fun i rs v V ms m r l a b => ?_) x) ?_
  · have b0 := b 0 (by omega); have b1 := b 1 (by omega)
    simp only [List.length_nil, zero_add] at l; rw [l, ← D_g]
    exact .lin (by simp [b0.1.add b1.1, b0.1, b1.1]) a.1 fun s x => by simp only [AV.add_v, AV.smul_v, a.2 s x, b0.2 s x, b1.2 s x]; simp; ring
  rintro ⟨⟨rho, v⟩, _⟩ ⟨_, V⟩ ⟨rfl, l1, a, rfl⟩
  dsimp only at a l1
  refine tr_snd (n := 3) fun m l3 => ?_
  have b := fun i (u : i < 3) => (p.sub (2 * (NI + 13)) (c := cnt 1 (adv 1 t (2 * (NI + 13)))) ⟨le_rfl, rfl, by rw [cnt_adv, ← z]; rfl⟩).rr (l3 ▸ u) u (dK_enc m i)
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
  have sz : (adv 1 (adv 1 t (2 * (NI + 13))) m.length).1.size = sb l + 2 * (NI + 13) + 3 := by simp [adv, z, l3]; omega
  rw [dt_mul _ (mkM_h (by omega)).1 (mkM_h (by omega)).1, G.pure_bind]
  refine tr_ch fun al => ?_
  refine n rho al _ _ _ _ _ l1 ⟨(b2.1.lin _).add (Z_pub _), fun s x => ?_⟩ ?_ ?_ rfl
  on_goal 2 => exact .mul (sp := spp) ⟨(mkM_h (by omega)).1, by rw [(mkM_h (by omega)).2, dK_enc]⟩ ⟨(mkM_h (by omega)).1, by rw [(mkM_h (by omega)).2, dK_enc]⟩ b0 b1 (fun s x => by simp only [p2, sz]; exact H _ (by omega) s x) fun s x => by simp only [AV.add_v, a.2 s x, b2.2 s x, ev_add]; ring
  on_goal 2 => simp only [Mk.push, Array.size_push, sz]
  rw [ev_add, ev_lin s (by simp [b0.1, b1.1])]
  simp only [AV.add_v, AV.smul_v, AV.c_v, b0.2 s x, b1.2 s x, b2.2 s x, List.nil_append, h.c l hl al rho l1, ev_pub]; simp; ring
def PO (C : Cx Msg Cell) (k : Mk) (S : (ℕ → Q) × Q × Q → Prop) (l z : ℕ) (t : MS) (a : List (Cl × M) × MS) (b : (ℕ → ClX Q × AV Q k.f.sp) × List (AV Q k.f.sp)) : Prop := a.1.length = l + 1 ∧
  (∀ j x, a.1[j]? = some x → C.RLM k.f j x.1 (b.1 j).1 ∧ C.Rr S x.2 (b.1 j).2) ∧ a.2.1.size = z ∧ ∃ nw, a.2.2 = (t.2.1, t.2.2 ++ nw) ∧ List.Forall₂ (C.Rr S) nw b.2 ∧ nw.length = 2 * l + 1
attribute [local irreducible] Mk.rv Mk.az Mk.rounds Mk.plain mlayersX Fmt.ch List.foldlM eqt pw tabT Fmt.cfv dvM mfrontX in
theorem mplain_tr : ∀ l < 4, ∀ (c : LV) v V (t : MS), t.1.size = sb l → C.Rr S v V →
    C.Tr γ (k.plain (l + 1) c v t) (mlayersX C.dK S0 k.f.X sw spp (NI) IndexMaps.ns e kl l (C.dl c) V) (C.PO k S l (sb 0 + 2 * (NI + 13) + 8) t) := by
  intro l
  induction l with
  | zero =>
    intro hl c v V t z x
    obtain ⟨-, -, p3, p4, -⟩ := P 0 hl
    rw [Mk.plain, mlayersX, bindR]
    simp only [gm_bind, gm_liftM, gm_map, gm_pure, G.assoc, G.pure_bind, dt2, if_true]
    refine mfront_tr H h P hl z x (K := fun rho al v u => k.rounds 1 (IndexMaps.ns 0) v u >>= fun s => pure ([(k.f.clM rho al s.1.1, s.1.2)], s.2)) fun rho al v V r F u l1 a b s1 s2 => ?_
    simp only [bindR, mslotX, mqX, PrePcsSections.assoc, IP.bind]
    refine Tr.bind (mrounds (j := kl 0 + 2 * (NI) + 29) ((padRun H p3 p4).sub 0 ⟨le_rfl, by omega, s1⟩) [] rfl a) ?_
    rintro ⟨⟨s, v⟩, _⟩ ⟨_, V⟩ ⟨rfl, l2, a, rfl⟩
    exact tr_ret ⟨rfl, fun j x e => by cases j <;> simp at e; subst e; exact ⟨h.fin 0 hl al rho s l1 l2, a⟩, by simp [adv, s1, IndexMaps.ns], [r], s2, .cons b .nil, rfl⟩
  | succ l ih =>
    intro hl c v V t z x
    obtain ⟨-, -, p3, p4, p5⟩ := P _ hl
    have p := padRun H p3 p4
    simp only [Bl, Nat.succ_ne_zero, if_false, ne_eq, not_false_eq_true, Nat.add_sub_cancel, true_implies] at p p5
    rw [Mk.plain, mlayersX, bindR]
    simp only [gm_bind, gm_liftM, gm_map, gm_pure, G.assoc, G.pure_bind, dt2, Nat.succ_ne_zero, if_false]
    refine mfront_tr H h P hl z x (K := fun rho al v u => k.rv 1 1 u >>= fun vw => k.rounds 1 13 (gm vw.1 0) vw.2 >>= fun q => k.rv 1 1 q.2 >>= fun wv =>
      k.az [(pb (tabT (3 + (l + 1)) (FP (NI) rho al (eqt (q.1.1.drop 7)) (eqt (q.1.1.take 7)))), gm wv.1 0)] q.1.2 wv.2 >>= fun u => k.rounds 1 (IndexMaps.ns (l + 1)) (v + gm vw.1 0) u.2 >>= fun s =>
      k.plain (l + 1) (rho.take (NI) ++ q.1.1) (gm wv.1 0) s.2 >>= fun o => pure (o.1 ++ [(k.f.clM rho al s.1.1, s.1.2)], o.2)) fun rho al v V r F u l1 a b s1 s2 => ?_
    simp only [bindR, resid, mslotX, mqX, PrePcsSections.assoc, IP.bind, rv_eq, az_eq, dt1, G.assoc, G.pure_bind]
    refine tr_snd (n := 1) fun vw l2 => ?_
    have b0 := (p.sub 0 (j' := kl (l + 1) + 2 * (NI) + 29) (c := cnt 1 u) (b := 1) ⟨by omega, by omega, s1⟩).rr (l2 ▸ one_pos) one_pos (dK_enc vw 0)
    refine Tr.bind (mrounds (j := kl (l + 1) + 2 * (NI) + 29 + 1) (p.sub 1 ⟨by omega, by omega, by rw [cnt_adv, l2, ← s1]; rfl⟩) [] rfl b0) ?_
    rintro ⟨⟨q, v2⟩, _⟩ ⟨_, V2⟩ ⟨rfl, l3, a2, rfl⟩
    dsimp only at a2 l3
    refine tr_snd (n := 1) fun wv l4 => ?_
    have b1 := (p.sub 27 (j' := kl (l + 1) + 2 * (NI) + 29 + 27) (c := cnt 1 (adv 1 (adv 1 u vw.length) (2 * 13))) (b := 1) ⟨by omega, by omega, by rw [cnt_adv, cnt_adv, l2, ← s1]; rfl⟩).rr (l4 ▸ one_pos) one_pos (dK_enc wv 0)
    refine Tr.bind (mrounds (j := kl (l + 1) + 2 * (NI) + 29 + 28) (V := V + _) (p.sub 28 ⟨le_rfl, by omega, by simp [cnt, Mk.push, adv, l2, l4, s1]⟩) [] rfl ⟨a.1.add b0.1, fun s x => by rw [AV.add_v, a.2 s x, b0.2 s x, ev_add]⟩) ?_
    rintro ⟨⟨s, v3⟩, _⟩ ⟨_, V3⟩ ⟨rfl, l5, a3, rfl⟩
    dsimp only
    rw [show (C.dl rho).take (NI) ++ C.dl ([] ++ q) = C.dl (rho.take (NI) ++ q) by simp [dl]]
    refine Tr.bind (ih (by omega) _ _ _ _ (by simp [Mk.push, adv, l2, l4, s1, p5]; omega) b1) ?_
    rintro o O ⟨o1, o2, o3, nw, o4, o5, o6⟩
    refine tr_ret ⟨by simp [o1], fun j x e => ?_, o3, r :: _ :: nw, o4.trans (by show (u.2.1, u.2.2 ++ [_] ++ nw) = _; rw [congrArg Prod.fst s2, congrArg Prod.snd s2, List.append_assoc, List.append_assoc]; rfl), .cons b (.cons (.lin (by simp [b1.1]) a2.1 fun s x => ?_) (by simpa using o5)), by simp [o6]; omega⟩
    · by_cases a : j < o.1.length
      · rw [List.getElem?_append_left a] at e; simp only [show j ≠ l + 1 by omega, if_false]; exact o2 j x e
      · have := (List.getElem?_eq_some_iff.mp e).1
        obtain rfl : j = l + 1 := by simp at this; omega
        rw [← o1] at e; simp at e; simp only [if_true]; subst e; exact ⟨h.fin _ hl al rho s l1 l5, a3⟩
    · simp only [AV.add_v, AV.smul_v, a2.2 s x, b1.2 s x, List.nil_append, h.W _ hl l.succ_pos al rho q l1 l3]; simp; ring
omit h P
variable {k2 nf tot n0 : ℕ} {μ : ℕ → Q} {fm : List M} {t0 : ℕ × List M}
def Wd (C : Cx Msg Cell) (k : Mk) (S : (ℕ → Q) × Q × Q → Prop) (D : Pads) (k2 : ℕ) (μ : ℕ → Q) (x : M) (i : ℕ) : Prop := (x.h = true ∧ C.D x.p = μ i) ∧ C.Rr S x (AV.M (n := k.f.sp) (fun i => IndexMaps.brev k.f.sp (D.lw i)) k2 μ i)
def Inv (C : Cx Msg Cell) (k : Mk) (S : (ℕ → Q) × Q × Q → Prop) (D : Pads) (k2 n0 : ℕ) (μ : ℕ → Q) (t0 : ℕ × List M) (s : PS) (tab : List (List ℕ × M)) (t : MS) (n : ℕ) : Prop := n = n0 + s.2.2.1 ∧ t.1.size = s.2.1 ∧
  List.Forall₂ (fun a b => a.1 = b.1 ∧ (b.2 = true → C.Wd k S D k2 μ a.2 (D.ui a.1))) tab s.1 ∧ ∃ dn nw, D.rl = dn ++ s.2.2.2 ∧ t.2 = (t0.1, t0.2 ++ nw) ∧
  List.Forall₂ (fun x u => C.Rr S x (AV.M (n := k.f.sp) (fun i => IndexMaps.brev k.f.sp (D.lw i)) k2 μ u.1 + AV.mul (fun i => IndexMaps.brev k.f.sp (D.lw i)) (fun i j => IndexMaps.brev k.f.sp (D.lp i j)) k2 μ u.2.1 u.2.2)) nw dn
omit H in
theorem look {Φ : List ℕ → M → Prop} {tab : List (List ℕ × M)} {s : List (List ℕ × Bool)} (h : List.Forall₂ (fun a b => a.1 = b.1 ∧ (b.2 = true → Φ a.1 a.2)) tab s) (x) :
    (s.lookup x = none ∧ tab.lookup x = none) ∨ ∃ b y, s.lookup x = some b ∧ tab.lookup x = some y ∧ (b = true → Φ x y) := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ u _ ih =>
    obtain ⟨a, y⟩ := a; obtain ⟨_, b⟩ := b; obtain ⟨rfl, u⟩ := u
    by_cases e : x = a
    · subst e; exact .inr ⟨b, y, by simp, by simp, u⟩
    · simpa only [List.lookup_cons, beq_false_of_ne e] using ih
variable (W : ∀ i < nf, C.Wd k S D k2 μ (gm fm i) i) (hμ : ∀ i < tot, μ i = C.ρ (n0 + i))
include W hμ
theorem inner : ∀ l pre u s s' y tab t n, simI D k.po k2 nf N tot pre l u s = some s' → C.Wd k S D k2 μ y u → C.Inv k S D k2 n0 μ t0 s tab t n →
    let o := (List.range' (pre.length + 1) l.length).foldlM (k.stp fm (pre ++ l)) (y, tab) t n
    Only n o.2.2 o.2.1 ∧ C.Inv k S D k2 n0 μ t0 s' o.1.1.2 o.1.2 o.2.1 ∧ C.Rr S o.1.1.1 (pv (n := k.f.sp) sw spp k2 μ u (chain D pre l)).1
  | [], _, _, _, _, _, _, _, _, e, a, i => by cases e; exact ⟨.nil, i, a.2⟩
  | x :: l, pre, u, s, s', y, tab, t, n, e, a, ⟨i1, i2, i3, dn, nw, i4, i5, i6⟩ => by
    have ih := inner l (pre ++ [x])
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at ih
    have tk : (pre ++ x :: l).take (pre.length + 1) = pre ++ [x] := by simp [List.take_append]
    have pvc : l ≠ [] → ∀ u, (pv (n := k.f.sp) sw spp k2 μ u (chain D pre (x :: l))).1 = (pv sw spp k2 μ (D.ui (pre ++ [x])) (chain D (pre ++ [x]) l)).1 := fun z u => by cases l; exact (z rfl).elim; rfl
    rw [List.length_cons, List.range'_succ, List.foldlM_cons, gm_bind, stp, tk]
    rw [simI] at e
    rcases look (Φ := fun a y => C.Wd k S D k2 μ y (D.ui a)) i3 (pre ++ [x]) with ⟨a1, a2⟩ | ⟨b, z, a1, a2, a3⟩ <;> simp only [a1, a2] at e ⊢
    · split_ifs at e with c1 c2 c3
      all_goals
        have w := W x c1.2.1
        have m := fun {F} => Rr.mul (F := F) (c := Mk.z) (d := k.u1.getD t.1.size 0) (sp := spp) a.1 w.1 a.2 w.2 fun s z => by simp only [c1.1, i2]; exact H _ c1.2.2 s z
        rw [gm_bind, show (pre ++ x :: l).getD (pre.length + 1 - 1) 0 = x by simp, dt_mul _ a.1.1 w.1.1, G.pure_bind]
      · subst c2; cases e
        rw [if_neg (by simp)]
        exact ⟨.nil, ⟨i1, by simp [← i2]; exact Array.size_push _, .cons ⟨rfl, nofun⟩ i3, dn, nw, i4, i5, i6⟩, m fun _ _ => by simp [chain, pv]⟩
      · obtain ⟨d1, d2, d3, d4, d5⟩ := c3
        rw [if_pos (by cases l; exact (c2 rfl).elim; simp), gm_bind, rpd_eq, G.assoc, G.assoc, pvc c2, d1]
        have wd : C.Wd k S D k2 μ (k.one 1 (t.1.push (some (y.s, (gm fm x).s)), t.2) (.var n)) s.2.2.1 := ⟨⟨rfl, by rw [hμ _ d4, i1]; rfl⟩, Z_h rfl, fun z c => by
          rw [ev_one, AV.M_v, pm, d2, H _ d3 z c, hμ _ d4, i1]; simp [cnt, i2]; rfl⟩
        have := ih _ _ s' _ ((pre ++ [x], _) :: tab) (Mk.push (adv 1 (t.1.push (some (y.s, (gm fm x).s)), t.2) 1) (dvM [] (k.one 1 (t.1.push (some (y.s, (gm fm x).s)), t.2) (.var n) + dvM [(y, gm fm x)] Mk.z [k.u1.getD t.1.size 0]) [])) (n + 1) e wd
          ⟨by rw [i1]; rfl, by simp [Mk.push, adv, i2], .cons ⟨rfl, fun _ => d1 ▸ wd⟩ i3, dn ++ [(s.2.2.1, u, x)], nw ++ [_], by
            rw [i4, List.append_assoc]; congr 1; exact List.eq_cons_of_mem_head? d5, by show (t.2.1, t.2.2 ++ [_]) = _; rw [congrArg Prod.fst i5, congrArg Prod.snd i5, List.append_assoc], List.rel_append i6 (.cons (.lin (fun _ m => by cases m) (Z_h rfl) fun z c => by
              rw [AV.add_v, wd.2.2 z c, (m fun _ _ => by rw [ev_z, add_zero]).2 z c]; simp) .nil)⟩
        exact ⟨.cons this.1, this.2⟩
    · split_ifs at e with c
      rw [pvc c.2]
      exact ih _ _ s' z tab t n e (a3 c.1) ⟨i1, i2, i3, dn, nw, i4, i5, i6⟩
theorem outer (cf) : ∀ (l : List (List (Option ℕ))) s s' acc tab t n, simG D k.po k2 nf N tot (l.map ksT) s = some s' → C.Inv k S D k2 n0 μ t0 s tab t n →
    let o := l.foldlM (k.grp fm cf) (acc, tab) t n
    Only n o.2.2 o.2.1 ∧ C.Inv k S D k2 n0 μ t0 s' o.1.1.2 o.1.2 o.2.1 ∧ ∃ ys, o.1.1.1 = acc ++ ys ∧
      List.Forall₂ (fun y t => y.1 = pb (cf t) ∧ C.Rr S y.2 (pv (n := k.f.sp) sw spp k2 μ ((ksT t).headD 0) (chain D ((ksT t).take 1) (ksT t).tail)).1) ys l
  | [], _, _, _, _, _, _, e, i => by cases e; exact ⟨.nil, i, [], (List.append_nil _).symm, .nil⟩
  | x :: l, s, s', acc, tab, t, n, e, i => by
    rw [List.foldlM_cons, gm_bind, grp, gm_bind, G.assoc]
    rw [List.map_cons] at e
    cases q : ksT x <;> rw [q] at e
    · cases e
    rw [simG] at e; split_ifs at e with c
    obtain ⟨s1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨a, b, d⟩ := inner H W hμ _ _ _ _ _ _ _ _ _ e1 (W _ c) i
    obtain ⟨a', b', ys, u, v⟩ := outer cf l s1 s' (acc ++ [(pb (cf x), _)]) _ _ _ e2 b
    exact ⟨a.app a', b', _ :: ys, u.trans (List.append_assoc ..), .cons ⟨rfl, by rw [q]; exact d⟩ v⟩
end Cx
end TowerProofs.ReferenceVerifier
