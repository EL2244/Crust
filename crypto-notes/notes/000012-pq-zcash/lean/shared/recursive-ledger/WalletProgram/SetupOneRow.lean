import WalletProgram.SetupClosedTerms
import WalletProgram.StandardAnchorDepth
/-! Setup.Ok and Setup.Real at xOf, on one row. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] enc dec
/-- met by rfl / decide on cfB, given 1024 rows of history -/
structure OneRow (cf : Conf) (B : Branch W) (h : Nat × Nat × Nat) (L : Nat := 0) (sp : Nat := 0) : Prop where
  d : ∃ T, cf.d = { dialQuad (fun _ => .stdL L) (fun _ => h) 0 sp T with up := none, lim := { two := true, ev := 2 ^ 21 } }
  (rows : cf.tb.rows = [B]) (ok : cf.tb.ok = true) (live : cf.tb.live = true) (cap : cf.tb.cap = 8) (par : B.par = .stdL L) (dq : B.d ≤ 6) (m : 0 < cf.m ∧ cf.m ≤ 10 ^ 4) (fin : cf.fin = 100)
  h : h.1 ≠ 0 ∧ 0 < h.2.1 ∧ 1024 ≤ h.2.2
  lt : L < 4096
/-- the header codec -/
structure CodH : Prop where
  rt : ∀ h : Hdr, h.miner = "" → h.height < 2 ^ 32 → dec (enc h) = some h
  ins : ∀ h : Hdr, ∀ w ∈ [h.parent, h.anc, h.wtx, h.laneH], Codec.toLE 32 w.toNat <:+: (enc h).data.toList
theorem reads_le (b x) : (ChainCircuits.reads false b x).length ≤ x - b := by
  simp only [ChainCircuits.reads, Bool.toNat_false, Nat.sub_zero, Bool.not_false, true_or, and_true]
  induction x with | zero => simp | succ x i => rw [range_succ, filter_append, length_append, filter_singleton]; cases e : decide (b ≤ x) <;> simp at e ⊢ <;> omega
theorem sum_le2 {f : Nat → Nat} : ∀ {l : List Nat}, (∀ b ∈ l, f b ≤ 2) → (l.map f).sum ≤ 2 * l.length
  | [], _ => Nat.le_refl _ | _ :: _, h => by have := h _ (.head _); have := sum_le2 fun b m => h b (.tail _ m); simp only [map_cons, sum_cons, length_cons]; omega
theorem legal_of {cf b ch} {g : WalletNet.Hdr} (e : dec (enc g) = some g) (z : (hxK g).time ≠ 0) (v : (take 11 ch).countP (fun x : OnceLinks.Hdr => (hxK g).time ≤ x.time) ≤ 5) : (setup cf (xOf cf b)).legal ch (hxK g) = true := by
  have : unhxK (hxK g) = g := by unfold unhxK hxK; generalize enc g = x at e; exact congrArg (·.getD default) e
  simp only [xOf, this, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨z, v⟩
/-- the lane's twins: equal to the definitions on tags of 64 bits; keygen and sign are opaque -/
def Twin (n : Prim) : Prop := let i : Prim := { id := n.id, v0 := n.v0 }; (∀ t < 2 ^ 64, n.H t = i.H t) ∧ n.sha = i.sha ∧ n.verify = i.verify ∧ n.wait = i.wait
/-- Real with Twin for its first lane clause -/
def RealT (S : Setup) (nt : UInt64) (hb : Bytes → W) (hh : String → List W → W) (KG : W → W) (ask : W → W × W) (RX : Branch W → Hist → Fact W → Wit W → Option (HushGames.Sigs W)) : Prop := Twin S.net ∧ (S.o = opsQuad nt (S.b0.par.chid nt) (S.b0.par.chid nt) ∧ S.net.id < 2 ^ 32 ∧ ∃ a m, let c := cfNet S.net a m
    S.c.P = c.P ∧ S.c.word = c.word ∧ S.c.dec = decB S.net.H S.c.branch) ∧
  (∃ two cv d m, let F (P : Par) (R : Nat) := if d = 0 then hGap P two R else hQuad P two cv d m R; (d = 0 ∨ 0 < m) ∧ (∃ R, S.Hs = F S.b0.par R) ∧ ∀ n, ∃ R, (S.ev (row S n)).1 = F (OnceLinks.br S n).par R) ∧
  (S.T.live ∧ ∀ n, 2 ^ 20 ≤ S.b0.par.E * (hs S n).cap) ∧ (S.hid = fun h => hb h.rest) ∧ S.hh = hh ∧ S.KG = KG ∧ S.ask = ask ∧ S.RX = RX
theorem RealT.real {S nt hb hh KG ask RX} (r : RealT S nt hb hh KG ask RX) (p : S.net = { id := S.net.id, v0 := S.net.v0 }) : S.Real nt hb hh KG ask RX := ⟨.inl r.2.1.1, ⟨p, r.2.1.2⟩, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩
variable {cf : Conf} {B b h L sp} (r : OneRow cf B h L sp) (br1 : ∀ y, FixedLane.br y = 1)
include r
theorem OneRow.b0 : (xOf cf b).b0 = B := by simp only [xOf, r.rows]; rfl
theorem OneRow.br (n) : OnceLinks.row (setup cf (xOf cf b)) n = 0 ∧ OnceLinks.br (setup cf (xOf cf b)) n = B := by
  have : OnceLinks.row (setup cf (xOf cf b)) n = 0 := by obtain ⟨_, e⟩ := r.d; simp only [OnceLinks.row, e]; rfl
  exact ⟨this, by rw [OnceLinks.br, this]; show getD cf.tb.rows 0 _ = _; rw [r.rows]; rfl⟩
theorem OneRow.fits (bs l) : (netK cf.d).fitsH bs l = decide ((bs.map fun b => (ChainCircuits.reads false ((b - 1) / 4096) ((l - 1 - 511) / 4096 + 1)).length).sum ≤ h.2.2) := by obtain ⟨_, e⟩ := r.d; rw [e]; rfl
theorem OneRow.cap' (n) : (OnceLinks.hs (setup cf (xOf cf b)) n).cap = h.2.2 / 4 := by obtain ⟨_, e⟩ := r.d; simp only [e]; rfl
include br1
theorem setup_ok (c : CodH) : (setup cf (xOf cf b)).Ok := by
  have b0 := r.b0 (b := b); have R := r.h.2.2; obtain ⟨_, e⟩ := r.d
  refine ⟨⟨r.ok, (congrArg head? r.rows).trans (congrArg some b0.symm), by simp only [e, r.rows]; rfl, by simp only [e]; exact .nil, r.cap⟩, fun x m => ?_, ⟨rfl, rfl, rfl, rfl, fun n => ?_⟩, fun x l u => ?_, fun _ bs l n u => ?_,
    fun ch a x y t n u v => ?_, ⟨fun _ _ u => (Bool.and_eq_true_iff.1 u).1, fun x y u => ⟨fun v w => ?_, fun w m => ?_⟩⟩, ⟨by simp only [e]; rfl, by simp only [e]; rfl, r.m.1, (by decide : 16 ≤ 22)⟩,
    rfl, by simp only [b0]; exact r.dq, r.m.2, (by decide : 8192 ≤ 2 ^ 13), by simp only [r.fin]; decide, by simp only [r.fin]; decide, by simp only [e]; decide, by simp only [e]; decide⟩
  · cases mem_singleton.1 (r.rows ▸ m :); simp only [b0, r.par]; exact ⟨stdL_ok r.lt, trivial, rfl, rfl⟩
  · rw [(r.br n).2, r.par]; exact br1 _
  · rw [r.cap'] at u; simp only [b0, r.par] at u; replace u : (l + 64 - 1 - 511) / 4096 ≤ _ := u; have := reads_le ((x - 1) / 4096) ((l - 1 - 511) / 4096 + 1)
    exact (r.fits _ _).trans (decide_eq_true (by simp only [map_cons, map_nil, sum_cons, sum_nil]; omega))
  · simp only [b0, r.par] at u; exact (r.fits _ _).trans (decide_eq_true (Nat.le_trans (sum_le2 fun z m => Nat.le_trans (reads_le ..) (by have : l ≤ z + 4096 := u z m; omega)) (by omega)))
  · let k := max 1 ((2 * t + 14) / 15); let g : Hdr := ⟨(ch.head?.map (setup cf (xOf cf b)).hid).getD initId, ch.length, "", ⟨.ofNat k, 0, 0, 0⟩, x, a, y⟩
    have z : (hxK g).time = t + (k * 15 / 2 - t) := by show (UInt64.ofNat k).toNat * 15 / 2 = _; rw [UInt64.toNat_ofNat_of_lt' (by show k < 2 ^ 64; omega)]; omega
    refine ⟨k * 15 / 2 - t, by omega, (hxK g).rest, ?_⟩; rw [← z]
    exact legal_of (g := g) (c.rt g rfl n) (by omega) (Nat.le_trans (countP_mono_left fun _ _ q => decide_eq_true (by have := of_decide_eq_true q; omega)) v)
  · rw [← beq_iff_eq.1 u, ← beq_iff_eq.1 v, unhxK, unhxK, w]
  · have e := beq_iff_eq.1 u; generalize unhxK x = g at e; subst e; exact c.ins g w m
theorem setup_real : let X := xOf cf b; RealT (setup cf X) 1 (fun r => b3 ⟨r.toArray⟩) hh X.KG X.ask X.RX := by
  intro X; have b0 := r.b0 (b := b); obtain ⟨d0, m0, R⟩ := r.h; obtain ⟨_, e⟩ := r.d
  refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, ⟨by simp only [X, b0, r.par, e]; rfl, (by decide : 1 < 2 ^ 32), _, _, rfl, rfl, ?_⟩,
    ⟨false, true, h.1, h.2.1, .inr m0, ⟨h.2.2, by simp only [X, b0, r.par, e, if_neg d0]; rfl⟩, fun n => ⟨h.2.2, by simp only [X, (r.br n).2, r.par, e, if_neg d0]; rfl⟩⟩, ⟨r.live, fun n => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · show FixedLane.decM = decB _ FixedLane.br; rw [show FixedLane.br = fun _ => 1 from funext br1]; rfl
  · rw [r.cap']; simp only [X, b0, r.par]; show _ ≤ 4096 * _; omega
theorem setup_real' : let X := xOf cf b; (setup cf X).Real 1 (fun r => b3 ⟨r.toArray⟩) hh X.KG X.ask X.RX := (setup_real r br1).real rfl
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.setup_ok
#print axioms WalletNet.PlanLaws.setup_real
