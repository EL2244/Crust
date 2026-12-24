import WrittenTop.TopProtocolDefs
import MaskedHiding.LeafChainTheorems
/-! The main theorems for the written-out early top on the compiled chain. -/
open Finset Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
variable {K Msg Cell S X P0 Val Nn Sn St Wd Dg Rc Sp B Rq' NS NF Wd' Dg' D₁ Ws Sl : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] [Nonempty Cell]
  [LinearOrder Nn] [Finite Dg] [Fintype B] [Finite Val] [Nonempty Val] (t : X → TowerProofs.TopB K Msg Cell S Nn) (c : (P0 → Val) → X → Chunk Val Cell Nn Sn St Sp)
  (Hs : (P0 → Val) → ∀ x, Hsh ((t x).M × Sp) Val Nn St Wd (t x).J (t x).A (Fin 5 → K) Dg Rc)

instance (t : TowerProofs.TopB K Msg Cell S Nn) : Finite {D // t.R D} :=
  Finite.of_injective (fun D α (i : Fin (128 * t.N.L0.c.k)) => D.1 α i) fun D D' e => Subtype.ext (funext₂ fun α i => by
    by_cases l : i < 128 * t.N.L0.c.k
    · exact congrFun (congrFun e α) ⟨i, l⟩
    · rw [(D.2.mem α i).2 (by omega), (D'.2.mem α i).2 (by omega)])

def topC (H0 : P0 → Val) (x : X) : Iop (t x).W (Sp × (t x).Ω) ((t x).M × Sp) Val Nn Sn St (t x).J (t x).A (Fin 5 → K) :=
  (c H0 x).iop ((t x).iop (Hs H0 x).init)

/-- the call before the step absorbs d'₁₁, ..., d'₁₄ alone; the step absorbs no word; a state has 256 bits -/
structure TopC (n : ℕ) (Emp : Wd → Prop) : Prop where
  hK : Nat.card K = 2 ^ 128
  hD : Nat.card Dg = 2 ^ 256
  hn : ∀ x, (t x).N.L0.c.n ≤ n
  ok : ∀ x, (t x).OK
  fits : ∀ H0 x, (c H0 x).Fits ((t x).iop (Hs H0 x).init)
  four : ∀ H0 x, ∃ j, ∃ wd : List K → Wd, (c H0 x).s = j + 1 ∧ (c H0 x).last j ∧
    (Function.Injective fun v : Fin 4 → K => wd (List.ofFn v)) ∧ (c H0 x).Alone (Hs H0 x) j fun m => wd m.1
  sep : ∀ H0 x, Sep (topC t c Hs H0 x) (Hs H0 x) Emp
  state : ∀ H0 x s, ((unif Val).Pr fun y => (c H0 x).nxt y = s) ≤ 1 / 2 ^ 256

variable {t c Hs} {n N d T' C' Tq C : ℕ} {Emp} (h : TopC t c Hs n Emp)
include h
theorem top_chain_premises (H0 x) : (topC t c Hs H0 x).Hyp (1 / 2 ^ 640) ∧ (topC t c Hs H0 x).HypWI (1 / 2 ^ 640) ∧
    MassTop (topC t c Hs H0 x) (Hs H0 x) ((1 / 2 ^ 256) ^ 2) (1 / 2 ^ 256) := by
  obtain ⟨⟨z, ⟨ε, a⟩, hd, al, m0, g0, n4⟩, b0, z1, ln, fr, go⟩ := h.ok x
  obtain ⟨j, wd, e, l, inj, ab⟩ := h.four H0 x
  have := TowerProofs.MkG.premises z a hd al m0 g0 n4 b0 z1 (I := (t x).iop (Hs H0 x).init) ⟨fun _ r => r, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, go⟩
    (m' := 1 / 2 ^ 640) (fun s hs => by
      have := Top.unif_equiv (t x).pack.toEquiv (hankel_univ s hs)
      rw [← this]
      exact ext_E fun f => by simp only [TowerProofs.TopB.iop, E_map]; rfl) fun s => by
      show (unif (Fin 5 → K)).w s ≤ _
      rw [w_unif, Nat.card_fun, h.hK, Nat.card_fin, ← pow_mul, Nat.cast_pow, one_div]; rfl
  obtain ⟨wi, k⟩ := this
  obtain ⟨hy, ms⟩ := k ln.2 (fun _ _ _ _ e => e) fun cs e => congrArg (t x).grd e
  have q := ms ((Hs H0 x).via Cell fun m => wd m.1) wd 1 inj ln.1 (fun _ _ _ _ _ _ => rfl)
    (fun cs y e => by have := fr y; rwa [← e] at this) fun _ => Pr_le_one _ _
  rw [h.hK, show (((2 ^ 128 : ℕ) : ℝ) ^ 4)⁻¹ = (1 / 2 ^ 256) ^ 2 by
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← pow_mul, ← pow_mul]] at q
  exact ⟨Chunk.hyp _ (h.fits H0 x) hy, Chunk.hypWI _ (h.fits H0 x) wi, Chunk.massTop _ (h.fits H0 x) e l ab q (h.state H0 x)⟩

theorem top_delta (x) : (Fintype.card (t x).J : ℝ) * (Nat.card Dg * (1 / 2 ^ 640)) ≤ n * (1 / 2 ^ 384) :=
  n_delta h.hD (by simpa using h.hn x)

theorem wi_top_chain {Out : Type} (H : Pts P0 St Wd Sn Nn → Val) :
    let I := topC t c Hs fun p => H (.inl p)
    ∀ 𝒜 : Adv _ Val _ Rc Out, 𝒜.Reqs N →
      SD (WI I Hs H false 𝒜) (WI I Hs H true 𝒜) ≤ √(2 * (N * (n * (1 / 2 ^ 384)))) :=
  fun 𝒜 hN => wi_true_coins (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) _ Hs
    (fun x => (top_chain_premises h _ x).2.1) (by positivity) (top_delta h) H 𝒜 hN

variable [Finite NS] [Finite NF] [Finite Wd'] [Nonempty Wd'] [Finite Dg'] [Finite X] [Finite D₁] [Nonempty D₁]
  [Finite Ws] [Nonempty Ws] [Finite Sl] [Nonempty Sl]
omit h in
instance (H0) : Finite (Rq (topC t c Hs H0)) := inferInstanceAs (Finite (Σ x, {D // (t x).R D}))
theorem seeded_pattern_top_chain {Pt Val' : Type} (H : Pts P0 St Wd Sn Nn → Val) :
    let I := topC t c Hs fun p => H (.inl p)
    ∀ cut, Cut I cut → ∀ (𝒜 ψ) (u : Pt → Val') (name o dg) (two : Rq' → Σ x, Bool → {w // (I x).R w})
      (G : Wd' → Wd' → Dg' → D₁ × Ws) (sl : Ws → Sl),
    let g : Bool → QSeeded B Unit Pt Val' Rq' Rc NS NF Wd' (Rq I) Dg' (D₁ × Sl) := fun b =>
      ⟨ret (), 𝒜, ψ, fun _ => u, name, o, fun q => ⟨(two q).1, (two q).2 b⟩, fun _ => dg, fun _ => seedAtt I Hs cut H⟩
    ‖ψ‖ = 1 → 𝒜.Total d T' C' N →
    𝒜.Always (fun q' q => (g false).tri q' = (g false).tri q ↔ (g true).tri q' = (g true).tri q) [] →
    |(g false).real G sl - (g true).real G sl| ≤ √(2 * (N * (n * (1 / 2 ^ 384))))
      + ((g false).prfs G sl + (g false).col) + ((g true).prfs G sl + (g true).col) :=
  fun _ hc 𝒜 ψ u name o dg two G sl => seeded_pattern_whole (m := fun _ => 1 / 2 ^ 640)
    (e := n * (1 / 2 ^ 384)) _ Hs hc (fun x => (top_chain_premises h _ x).2.1)
    (by positivity) (top_delta h) H 𝒜 ψ u name o dg two G sl

variable [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn]
/-- The seeded quantum bound for the early top, with T̂ = T + C + 7N -/
theorem seeded_quantum_top_chain {Pb : Type} :
    let R := fun x => (t x).R
    let I := topC t c Hs
    ∀ cut, (∀ H0, Cut (I H0) cut) →
    ∀ (𝒜 : QAdv B (Pb ⊕ Pts P0 St Wd Sn Nn) Val Rq' Rc Bool) (ψ : Vec B) (hb : Pb → Val) (name o inp dg)
      (G : Wd' → Wd' → Dg' → D₁ × Ws) (sl : Ws → Sl), ‖ψ‖ = 1 → 𝒜.Total d T' C' N → 𝒜.Early Tq C 0 0 →
    let g : QSeeded B _ _ Val Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg' (D₁ × Sl) :=
      ⟨unif _, 𝒜, ψ, fun H => Sum.elim hb H, name, o, inp, dg, attH R I Hs cut⟩
    let p : ℝ := 1 / 2 ^ 256
    |g.real G sl - (unif _).E fun H => 𝒜.win (fun s => Sum.elim hb (rdH H s.1))
        (replay g.tri inp (simH R I Hs H)) (fun _ => none, []) ψ|
      ≤ g.prfs G sl + g.col + √(2 * N * (n * (1 / 2 ^ 384)))
        + (2 * √(2 * N * (Tq + C + 7 * N) * p) + 2 * √(2 * N * (Tq + C + 7 * N) * p ^ 2)) := by
  intro R I cut hc 𝒜 ψ hb name o inp dg G sl a b e g p
  have u : ∀ H0, under R I H0 = I H0 := fun _ => rfl
  have := seeded_wi_top_long (m := fun _ => 1 / 2 ^ 640) (e := n * (1 / 2 ^ 384)) (δ := p ^ 2) (p := p) R I Hs
    (fun H0 => by rw [u]; exact hc H0) (fun H0 x => by rw [u]; exact (top_chain_premises h H0 x).1) (by positivity)
    (top_delta h) (by positivity) (by positivity) (fun H0 x => by rw [u]; exact (top_chain_premises h H0 x).2.2) Emp
    (fun H0 x => by rw [u]; exact h.sep H0 x) 𝒜 ψ hb name o inp dg G sl a b e
  have k : ∀ q : ℝ, 0 ≤ q → √(2 * (N * ((Tq + C + N) * q))) ≤ √(2 * N * (Tq + C + 7 * N) * q) := fun q l =>
    Real.sqrt_le_sqrt (by have : (0 : ℝ) ≤ N * N * q := by positivity
                          nlinarith)
  have k1 := k p (by positivity); have k2 := k (p ^ 2) (by positivity)
  refine this.trans ?_
  rw [mul_assoc 2 (N : ℝ) (n * _), add_assoc (g.prfs G sl + g.col)]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  rw [mul_add, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left k1 two_pos.le) (mul_le_mul_of_nonneg_left k2 two_pos.le)
end MaskedHiding.HidingStatements

namespace TowerProofs.ReferenceVerifier
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] [Nonempty Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- the built format meets TopA.OK -/
theorem top_format (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) (dp : q.lk + lg q.nco ≤ 32) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    TopA.OK ⟨_, Z, N, dX, pre, Rel, Y, x, enc, fix Q 32, (· < 1024), (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192), (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256), (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))), p0⟩ :=
  ⟨sz dK un h m k rfl, ⟨_, ⟨mkS_ok dK h y m _ L T, fun _ ρ z R => Slot.preS_fr hd (by show f.sp = _; omega) y.2.1 y.2.2.2
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 (j + 4) (Nat.add_lt_add_right l 4) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl))
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 j (l.trans_le (Nat.le_add_left 4 (f.gg + lb))) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl)) R,
    IP.safe_chal0 le_rfl fun _ => RL.bind (j := 4 + 0 + 1) (mptree_rl _ _ _) fun _ _ => RL.any _ fun _ _ => RL.resid (k := 4 + 0) (RL.bind (mptree_rl _ _ _) fun _ => by exact rfl), Slot.preS_tg, Slot.preS_sy⟩⟩, hd, fun _ _ => preS_al _, show 0 < 1024 by omega,
    fun a => (if_pos (a.2.trans_le (Nat.pow_le_pow_right two_pos dp))).trans (by simp), show 4 ≤ 14 by omega⟩
end TowerProofs.ReferenceVerifier
