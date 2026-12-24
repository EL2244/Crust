import Proof.ReadLevels
import Proof.TextCheck
import Proof.GameShares
import Validator.HistoryProof
import LedgerRules.UniqueRun
/-! The history proof: its steps, roots and columns on single calls. -/
set_option linter.deprecated false
set_option maxRecDepth 8000
open Classical
namespace ReadStatement.HistoryProof
open ReadStatement.InnerProofs CompiledCircuits CompiledCircuits.MaskedVerifierText TowerField TowerProofs TowerProofs.ChildLayoutSteps List
open Rows (In Out)
open CompiledCircuits.HiddenVerifierText (dd)
variable {t : MaskedVerifierText.Text} {σ : ℕ → K} {P : ℕ → Prop}
def Wk (t : MaskedVerifierText.Text) (σ : ℕ → K) (P : ℕ → Prop) (l : List MaskedVerifierText.Sp) (H : List ℕ) (R : List (List ℕ)) : Prop := (∀ q ∈ (walk t l H R).1, Holds σ q) ∧ (∀ b ∈ (walk t l H R).2.1, P b) ∧ (walk t l H R).2.2 = true
variable (one : σ 168 = 1#64)
include one
theorem Wk.cons {s l H R} (w : Wk t σ P (s :: l) H R) : (dd σ (256 * s.b + 176) = H.head?.elim (hf t).fd fun v => dd σ (256 * v + 184)) ∧ ((∀ q ∈ HiddenVerifierText.call s.b (tg 1 0 0 H.length) s.hi, Holds σ q) ∧ P s.b ∧ H.length < 65536) ∧
    (t.sp.map (·.cm)).getD H.length 0 = s.cm ∧ Wk t σ P l (s.b :: H) (R ++ nr s H) := by
  obtain ⟨h, k, c⟩ := w
  simp only [walk, forall_mem_append, forall_mem_cons, Bool.and_eq_true, decide_eq_true_eq] at h k c
  refine ⟨?_, ⟨h.1.1.1.1.2, k.1.1.1, c.1.1.1⟩, c.1.1.2.2.2.2.2.2.2.2, h.2, k.2, c.2⟩
  have := h.1.1.1.1.1; cases H; swap; exact HiddenVerifierText.dd_eq (HiddenVerifierText.eqs_ok.1 this)
  simp only [forall_mem_map, mem_range, HiddenVerifierText.cst_ok one] at this
  exact congr (congr (congr (congrArg _ (this 0 (by omega))) (this 1 (by omega))) (this 2 (by omega))) (this 3 (by omega))
theorem Wk.at : ∀ {n l H R s}, Wk t σ P l H R → l[n]? = some s → ((∀ q ∈ HiddenVerifierText.call s.b (tg 1 0 0 (H.length + n)) s.hi, Holds σ q) ∧ P s.b ∧ H.length + n < 65536) ∧ ∀ y, l[n + 1]? = some y → dd σ (256 * y.b + 176) = dd σ (256 * s.b + 184)
  | 0, _ :: l, _, _, _, w, rfl => ⟨(w.cons one).2.1, fun y e => by cases l; cases e; cases e; exact ((w.cons one).2.2.2.cons one).1⟩
  | n + 1, _ :: l, _, _, _, w, e => by have := (w.cons one).2.2.2.at e; rwa [length_cons, Nat.add_right_comm] at this
/-- the roots of an accepted run on the words σ are σ's steps -/
theorem pin {D : Log In Cell} {Lg A} (fn : ∀ z c c', D (z, c) → D (z, c') → c = c') (hL : Sub Lg (prim D)) : ∀ {l H R μ a v L suf o}, Wk t σ (fun b => Leaf.BK Lg (RowChecker.blk σ b)) l H R →
    (hf t).fmt.Acc D () (TowerProofs.ChildLayoutSteps.norm (go t A l μ a) v) ((hf t).past L) suf o → HiddenVerifierText.On σ o → L.map (·.1) = H.map (zin σ) → L.head?.map (BlakeCipher.low <| ·.2 0) = H.head?.map (dd σ <| 256 * · + 184) → roots suf = (rb l H).map (·.map (zin σ))
  | [], _, _, _, _, _, _, _, _, _, h, _, _, _ => by rw [(nil_acc h).1]; rfl
  | s :: l, H, R, μ, a, v, L, suf, o, w, h, n, e, g => by
    obtain ⟨z, r, y, c, _, _, _, _, rfl, ⟨K, x, q⟩, m, u, h⟩ := step_acc h
    obtain ⟨rfl, rfl, j⟩ := spl' q; cases past_inj j
    obtain ⟨w1, w2, w3, w4⟩ := w.cons one; obtain ⟨i, y, b, -⟩ := call_ok hL one w2.2.1 w2.1 (by omega)
    have le : L.length = H.length := by simpa using congrArg length e
    have st : HF.St (zin σ s.b) L.length := le ▸ ⟨i, by omega⟩
    obtain rfl : z = zin σ s.b := tx_one x (by
      cases x with
      | start => cases length_eq_zero_iff.1 le.symm; exact .start st w1
      | more p k => cases H; cases g; exact .more p k st (w1.trans (Option.some.inj g).symm)) (w8_on fun e k => n e (go_sub h (u (mem_append_right _ k))))
    obtain ⟨c', m', b⟩ := ent _ _ (by simp [st.eq.2]) b; cases fn _ _ _ m m'
    have := pin fn hL (L := (_, c) :: L) w4 h n (congrArg _ e) (congrArg (fun y : Out => some y.lo) b)
    simp only [roots, roots_append, HF.rroot, this, rb, map_append, e, HF.rs, nr, length_map, w3]; split <;> simp
omit one
def Kd (c : K) : Prop := c.toNat / 281474976710656 = 0x335 ∧ (TowerProofs.ChildLayoutSteps.kd c = 4 ∨ TowerProofs.ChildLayoutSteps.kd c = 5)
/-- tags of a path whose lowest n calls hold data -/
def Gd : List (K × Bool) → ℕ → Prop
  | [], _ => False
  | [c], n => Kd c.1 ∧ n = 1
  | c :: d :: r, n => (Kd c.1 ∧ d.1 ≠ c.1) ∧ if c.2 then n = r.length + 2 ∧ Gd (d :: r) (n - 1) else Gd (d :: r) n
theorem gd_ct {l i} (h : l < 16 ∧ i < 4294967296) : ∀ a < 255, (ct l i a).length = a ∧ Gd (ct l i (a + 1)) (a + 1)
  | 0, _ => have := ix_tg (k := 4) (a := l) (b := 0) (i := i) (by omega); ⟨rfl, ⟨this.2.2.2, .inl this.2.2.1⟩, rfl⟩
  | a + 1, u => have x := fun b (v : b < 256) => ix_tg (k := 4) (a := l) (b := b) (i := i) (by omega); have y := gd_ct h a (by omega)
    ⟨congrArg (· + 1) y.1, ⟨⟨(x _ (by omega)).2.2.2, .inl (x _ (by omega)).2.2.1⟩, fun e => by have := congrArg jx e; rw [(x _ (by omega)).2.1, (x _ (by omega)).2.1] at this; omega⟩, by rw [y.1], y.2⟩
theorem gd_up {l b i n c r} (h : l < 16 ∧ b < 256 ∧ i < 4294967296) (g : Gd (c :: r) n) (o : TowerProofs.ChildLayoutSteps.kd c.1 = 4 ∨ jx c.1 < b) : Gd ((tg 5 l b i, false) :: c :: r) n ∧ jx (tg 5 l b i) = b := by
  have y := ix_tg (k := 5) ⟨by omega, h⟩; generalize tg 5 l b i = u at *
  exact ⟨⟨⟨⟨y.2.2.2, .inr y.2.2.1⟩, fun e => by rw [e, y.2.1, y.2.2.1] at o; omega⟩, g⟩, y.2.1⟩
theorem gd_rt {l J x n} (h : l < 16) : ∀ s G c r, Gd (c :: r) n → TowerProofs.ChildLayoutSteps.kd c.1 = 4 ∨ jx c.1 < 2 * G → G + s.length < 99 → J + 2 ^ MaskedVerifierText.hb s ≤ 2 ^ 32 → Gd (route l J x s G (c :: r)) n := fun s => by
  induction s with | nil => exact fun _ _ _ g _ _ _ => g | cons b s ih => ?_
  intro G c r g o u v; obtain _ | b := b; exact g
  have m := Nat.mod_lt x (Nat.two_pow_pos (MaskedVerifierText.hb s)); rw [length_cons] at u
  cases b <;> rw [MaskedVerifierText.hb, pow_add] at v <;> rw [route]
  · have := gd_up (i := J + x % 2 ^ MaskedVerifierText.hb s) ⟨h, by omega, by omega⟩ g o; exact ih _ _ _ this.1 (.inr (this.2.trans_lt (by omega))) (by omega) (by omega)
  · have d : 2 ^ MaskedVerifierText.hb s * MaskedVerifierText.dg (x / 2 ^ MaskedVerifierText.hb s % 8) ≤ 2 ^ MaskedVerifierText.hb s * 5 := Nat.mul_le_mul_left _ (by unfold MaskedVerifierText.dg; split <;> omega)
    have a := gd_up (i := J + (2 ^ MaskedVerifierText.hb s * MaskedVerifierText.dg (x / 2 ^ MaskedVerifierText.hb s % 8) + x % 2 ^ MaskedVerifierText.hb s)) ⟨h, by omega, by omega⟩ g o
    have := gd_up (b := 2 * G + 1) (i := J + x % 2 ^ MaskedVerifierText.hb s) ⟨h, by omega, by omega⟩ a.1 (.inr (a.2.trans_lt (by omega))); exact ih _ _ _ this.1 (.inr (this.2.trans_lt (by omega))) (by omega) (by omega)
theorem part_zc (u : Call) (s) : ChildLayoutSteps.part (zc u) s = eW [u.k, u.p, u.q][pt3 s] := by unfold ChildLayoutSteps.part pt3; split; rfl; split <;> rfl
variable {f : ReadStatement.Cf} {C : Set Call} {B : In × Out → Prop} {N : HF} {L : InnerProofs.Lv} (sl : L.sl = N.sl) (br : ∀ z y c, Is z c → Kd c → (B (z, y) ↔ ∃ u ∈ C, z = zc u ∧ y = eO (f u)))
local notation "A" => fun u e => u ∈ C ∧ Prod.fst (f u) = e
theorem is_tg {u c} (k : Kd c.1) : Is (zc u) c.1 ↔ Tg u c := ⟨fun h => ⟨congrArg (UInt64.ofBitVec ·.c) h.1, congrArg (UInt64.ofBitVec ·.d) h.1⟩, fun h => ⟨by obtain ⟨_, _, _, _, _⟩ := u; obtain ⟨rfl, rfl⟩ := h; rfl, k.1⟩⟩
include sl br
theorem pa_pth : ∀ {r c n w d}, Gd (c :: r) n → N.Pa B (c :: r) w (eW d) → ∃ a, Pth A (L.way c.1 r) d a ∧ Forall₂ Tg a (c :: r).reverse
  | [], c, n, w, d, g, p => by
    generalize e : eW d = x at p; cases p with | first i _ m => obtain ⟨u, a, rfl, rfl⟩ := (br _ _ _ i g.1).1 m; exact ⟨_, .nil ⟨a, eW.injective e.symm⟩, .cons ((is_tg g.1).1 i) .nil⟩
  | b :: r, c, n, w, d, g, p => by
    generalize e : eW d = x at p; cases p with | next i _ _ m p => ?_
    obtain ⟨u, a, rfl, rfl⟩ := (br _ _ _ i g.1.1).1 m; rw [part_zc, ← sl] at p
    obtain ⟨_, h⟩ : ∃ n, Gd (b :: r) n := by have := g.2; split at this; exacts [⟨_, this.2⟩, ⟨_, this⟩]
    obtain ⟨y, p, q⟩ := pa_pth h p; exact ⟨_, .cons ⟨a, eW.injective e.symm⟩ p, reverse_cons ▸ rel_append q (.cons ((is_tg g.1.1).1 i) .nil)⟩
theorem pth_pa : ∀ {r c n d a}, Gd (c :: r) n → Pth A (L.way c.1 r) d a → Forall₂ Tg a (c :: r).reverse → n ≤ a.length ∧ ∃ w, N.Pa B (c :: r) w (eW d) ∧ w.length = 4 + 8 * n ∧ ∀ j < 4 + 8 * n, w.getD j 0 = ((raw a).getD (wix j - 14) 0).toBitVec
  | [], c, n, d, _, g, .nil ⟨m, e⟩, .cons q .nil => by
    have i := (is_tg g.1).2 q; cases g.2; subst e
    exact ⟨le_rfl, _, .first (y := eO _) i (by have := g.1.2; omega) ((br _ _ _ i g.1).2 ⟨_, m, rfl, rfl⟩), rfl, fun j u => by interval_cases j <;> rfl⟩
  | b :: r, c, n, d, _, g, .cons (v := v) (l := a) ⟨m, e⟩ p, q => by
    rw [← forall₂_reverse_iff, reverse_concat, reverse_reverse, forall₂_cons, ← forall₂_reverse_iff, reverse_reverse] at q
    have i := (is_tg g.1.1).2 q.1; have n' := fun w => HF.Pa.next (N := N) (r := r) (w := w) i (by have := g.1.1.2; omega) g.1.2 ((br _ _ _ i g.1.1).2 ⟨_, m, rfl, rfl⟩)
    have ln : a.length = r.length + 1 := by simpa using q.2.length_eq
    have lo : ∀ n ≤ a.length, ∀ j < 4 + 8 * n, (raw (a ++ [v])).getD (wix j - 14) 0 = (raw a).getD (wix j - 14) 0 := fun n x j y => by rw [raw_app, getD_append _ _ _ _ (by rw [raw_len]; unfold wix at8; split <;> omega)]
    rw [part_zc, ← sl] at n'; subst e; have h := g.2; rw [length_append]; split at h
    · obtain ⟨x, w, y, z, k⟩ := pth_pa h.2 p q.2; have := n' w y; rw [if_pos ‹_›] at this
      refine ⟨by simp; omega, _, this, by rw [length_append, z, h.1]; rfl, fun j u => ?_⟩
      by_cases o : j < 4 + 8 * (n - 1); rw [getD_append _ _ _ _ (by omega), lo _ x j o, k j o]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 o)
      rw [getD_append_right _ _ _ _ (by omega), z, Nat.add_sub_cancel_left, show wix _ - 14 = 14 * a.length + (6 + j) by unfold wix at8; split <;> omega, raw_at (by omega) _ _ v (by simp)]
      have : j < 8 := by omega
      interval_cases j <;> rfl
    · obtain ⟨x, w, y, z, k⟩ := pth_pa h p q.2; have := n' w y; rw [if_neg ‹_›] at this
      exact ⟨by omega, w, this, z, fun j u => by rw [lo _ x j u, k j u]⟩
/-- U: the steps, each keyed by the one before; p: the places of N that hold the tops; T: their openings -/
theorem opens (inj : C.InjOn (f · |>.1)) {U : ℕ → Call} {e l} {p : ℕ → ℕ} {T : ℕ → Option (List K)} (st : ∀ n < e + L.cm, U n ∈ C ∧ (U (n + 1)).k = (f (U n)).1) (tg : ∀ i < L.cm, (zc (U (e + i))).ct.c = L.st i ∧ TowerProofs.ChildLayoutSteps.kd (L.st i) = 1)
    (sh : ∀ q < L.n, L.top q = N.top l (p q) ∧ L.rt q = N.rt l (p q) ∧ L.top q < L.cm ∧ L.w = N.nw l ∧ ∃ n, Gd (L.rt q) n ∧ L.w ≤ 4 + 8 * n) (tb : ∀ q c, T q = some c ↔ N.Opn B l ((range L.cm).map fun i => zc (U (e + i))) (p q) c) :
    Opens L f C (f (U (e + L.cm - 1))).1 (raw [U (e + L.cm - 1)]) T := fun q x => by
  obtain ⟨s1, s2, s3, s4, n, g, s5⟩ := sh q x
  have up : ∀ j m, m + j < e + L.cm → ∃ y, Pth A (replicate j 0) (f (U (m + j))).1 (U m :: y) := fun j m => by
    induction j with | zero => exact fun h => ⟨_, .nil ⟨(st _ h).1, rfl⟩⟩ | succ j i => exact fun h => have ⟨_, p⟩ := i (by omega); ⟨_, Pth.cons (i := 0) (And.intro (st _ h).1 rfl) (by rw [← (st (m + j) (by omega)).2] at p; exact p)⟩
  obtain ⟨y, up⟩ := up (L.cm - 1 - L.top q) (e + L.top q) (by omega); rw [show e + L.top q + _ = e + L.cm - 1 by omega] at up
  have tq := fun a b => tags_iff (L := L) (q := q) (a := a) (raw_len [U (e + L.cm - 1)]) b
  simp only [tb, HF.Opn, ← s1, ← s2, ← s4, getElem?_map, getElem?_range s3, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', (tg _ s3).1, part_zc, ← sl, show L.rs.route q = pre _ from congrArg pre (if_pos x), col_pth inj]
  generalize L.rt q = r at *; obtain _ | ⟨c, r⟩ := r; exact g.elim
  have wl : ∀ r c, (L.way c r).length = r.length := fun r => by induction r <;> simp_all [Lv.way]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, p, rfl⟩ k; obtain ⟨u, _, a, p', z, rfl⟩ := p.cut; cases p'.one (fun _ _ _ a b => inj a.1 b.1 (a.2.trans b.2.symm)) up
    obtain ⟨v, w, o, i, j⟩ := pth_pa sl br g z ((tq _ _ (z.len.trans (by rw [wl]; rfl))).1 k)
    refine ⟨_, ⟨c, rfl, fun e => ?_, w, o, rfl⟩, fun m h => ?_⟩
    · have : Kd c.1 := by cases r; exacts [g.1, g.1.1]
      have := this.2; rw [e, (tg _ s3).2] at this; omega
    · rw [getD_append_right _ _ _ _ (by rw [raw_len]; unfold wix; split <;> simp <;> omega), raw_len, raw_app, getD_append _ _ _ _ (by have := z.len; rw [raw_len]; unfold wix at8; split <;> simp <;> omega)]
      exact Eq.trans (by simp [h]) (j m (by omega))
  · rintro _ ⟨_, ⟨⟩, -, w, o, -⟩; obtain ⟨a, z, k⟩ := pa_pth sl br g o
    exact ⟨_, ⟨_, up.app z, rfl⟩, (tq _ _ (by simpa using k.length_eq)).2 k⟩
end ReadStatement.HistoryProof
