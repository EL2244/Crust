import MaskedHiding.SeededQuantumResults
import MaskedHiding.QuantumExtractionTools
import MaskedHiding.SeededDraws
import MaskedHiding.ZeroKnowledgeStatements
/-! Quantum statements on the compiled prover, and quantum hops.  u = Nat.card (NS ⊕ NF), p = 1 / Nat.card Wd'. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

/-- ω draws all tables.  The state s names the step; at states that are not live the runs
read the same tables, and budgets count live steps only.  P' prices halting at a request. -/
theorem hidden_sets {B Ω Pt Val Rq Rc σ : Type} [Fintype B] (μ : Law Ω) (h h' : Ω → σ → Pt → Val)
    (a a' : Ω → σ → Rq → Rc) (tick : σ → Option ℕ → σ) (nx : σ → Rq → Rc → σ) (R : σ → Ω → Ω → Prop)
    (live : σ → Prop) (hR : Filt R h a tick nx)
    (hl : ∀ ω s, ¬ live s → h' ω s = h ω s ∧ a' ω s = a ω s) {P P' : ℝ} (P0 : 0 ≤ P) (P0' : 0 ≤ P')
    (hP : ∀ s x, live s → CondLe μ (R s) (fun ω => h' ω s x ≠ h ω s x) P)
    (hP' : ∀ s q, live s → CondLe μ (R s) (fun ω => a' ω s q ≠ a ω s q) P')
    (A : QAdv B Pt Val Rq Rc Bool) (s : σ) (ψ : Vec B) (h1 : ‖ψ‖ = 1) {d T' C' N : ℕ}
    (b : A.Bud live tick nx s d T' C' N) :
    |(μ.E fun ω => A.pr (h ω) (a ω) tick nx s ψ) - μ.E fun ω => A.pr (h' ω) (a' ω) tick nx s ψ|
      ≤ 2 * √(d * (T' * P)) + (C' * P + N * P') :=
  QAdv.hiddenQ μ h h' a a' tick nx R live hR hl P0 P0' hP hP' A s ψ h1 (QAdv.budFree _ _ _ _ _ _ _ _ _ b)

/-- halting on a further event adds its chance in one run -/
theorem hidden_sets_halt {B Pt Val Rq Rc Out σ : Type} [Fintype B] (Bad : σ → Prop) {rd rd' : σ → Pt → Val}
    {tick : σ → Option ℕ → σ} {O O' : σ → Rq → Law (Rc × σ)} {f : Out → σ → ℝ}
    (hf : ∀ o s, 0 ≤ f o s ∧ f o s ≤ 1) (h1 : ∀ s, ¬ Bad s → rd s = rd' s)
    (h2 : ∀ s e, Bad s → Bad (tick s e)) (h3 : ∀ s q, Bad s → ∀ a, (O' s q).w a ≠ 0 → Bad a.2)
    (h4 : ∀ s q, O s q = O' s q ∨ ∀ a, (O' s q).w a ≠ 0 → Bad a.2) (A : QAdv B Pt Val Rq Rc Out) (s ψ) :
    |A.val rd tick O f s ψ - A.val rd' tick O' f s ψ|
      ≤ A.val rd' tick O' (fun _ s => if Bad s then 1 else 0) s ψ :=
  QAdv.until_bad Bad hf h1 h2 h3 h4 A s ψ

variable {B Rq' NS NF Wd' Dg Tag D₁ Ws Sl : Type} [Fintype B] [Finite NS] [Finite NF] [Finite Wd']
  [Nonempty Wd'] [Finite Dg] [Finite Tag] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws]
  [Finite Sl] [Nonempty Sl]

theorem seeded_pattern_quantum {Ω Pt Val Rc In : Type} [Finite In]
    (g : QSeeded B Ω Pt Val Rq' Rc NS NF Wd' In Dg (D₁ × Sl)) (inp' : Rq' → In)
    (G : Wd' → Wd' → Dg → D₁ × Ws) (st : Ws → Sl) {d T' C' N : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : ‖g.ψ‖ = 1) :
    let g' : QSeeded B Ω Pt Val Rq' Rc NS NF Wd' In Dg (D₁ × Sl) := {g with inp := inp'}
    g.A.Always (fun q' q => g.tri q' = g.tri q ↔ g'.tri q' = g'.tri q) [] → g.A.Total d T' C' N →
    (∀ ω q, ∃ L, KLle ((unif _).map (g.att ω (g.inp q))) L η ∧ KLle ((unif _).map (g.att ω (inp' q))) L η) →
    |g.real G st - g'.real G st| ≤ √(2 * (N * η)) + (g.prfs G st + g.col) + (g'.prfs G st + g'.col) := by
  intro g' hp hN hwi
  have a := abs_le.mp (g.seed_hop G st)
  have b := abs_le.mp (g'.seed_hop G st)
  have c := abs_le.mp (g.fresh_two inp' h1 hp hN h0 fun ω q => (hwi ω q).imp fun L h => ⟨h.1.dv, h.2.dv⟩)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- leaf, quantum: true-coin bounds lift to seeded coins -/
theorem seeded_wi_lift_quantum {Pt Val Rc In σ : Type} [Finite Pt] [Finite Val] [Nonempty Val] [Finite In]
    (g : QRom B Pt Val Rq' Rc NS NF Wd' In Dg Tag) (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val)
    (Sim : (Pt → Val) → σ → In → Law (Rc × σ)) {d T C T' C' N : ℕ} {ε : ℝ}
    (h : TrueCoinQ B g.att s₀ rd Sim d T C T' C' N ε) (h1 : ‖g.ψ‖ = 1) (b : g.A.Total d T' C' N)
    (e : g.A.Early T C 0 0) :
    let up : ℝ := Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹
    |g.real - g.ideal s₀ rd Sim| ≤ 2 * √(d * (T' * up)) + (C' + N) * up + g.col + ε := by
  intro up
  have a := abs_le.mp (g.mask_hop h1 b)
  have b' := abs_le.mp g.col_hop
  have c := abs_le.mp (g.lift_hop s₀ rd Sim h h1 b e)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b'.1, b'.2, c.1, c.2]

/-- top, quantum.  Pb: points of a fixed public function hb (may be empty). -/
theorem seeded_wi_lift_top_quantum {Pb Pt Val Rc In σ : Type} [Finite Pt] [Finite Val] [Nonempty Val]
    [Finite In] (g : QSeeded B (Pt → Val) (Pb ⊕ Pt) Val Rq' Rc NS NF Wd' In Dg (D₁ × Sl)) (hb : Pb → Val)
    (hμ : g.μ = unif _) (hh : ∀ H, g.h H = Sum.elim hb H) (G : Wd' → Wd' → Dg → D₁ × Ws) (st : Ws → Sl)
    (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val) (Sim : (Pt → Val) → σ → In → Law (Rc × σ))
    {d T C T' C' N : ℕ} {ε : ℝ} (h : TrueCoinQ B g.att s₀ rd Sim d T C T' C' N ε) (h1 : ‖g.ψ‖ = 1)
    (b : g.A.Total d T' C' N) (e : g.A.Early T C 0 0) :
    |g.real G st - (unif (Pt → Val)).E fun H =>
        g.A.win (fun t => Sum.elim hb (rd H t.1)) (replay g.tri g.inp (Sim H)) (s₀, []) g.ψ|
      ≤ g.prfs G st + g.col + ε := by
  refine (abs_sub_le _ g.fresh _).trans (add_le_add (g.seed_hop G st) ?_)
  have x := QAdv.strip_bud hb g.tri g.inp T C g.A []
  have := h _ g.ψ h1 (x.1 _ _ _ _ _ _ le_rfl le_rfl b) (x.2 _ _ _ le_rfl e)
  simp only [← QAdv.strip_win] at this
  simp only [QSeeded.fresh, hμ, hh]
  exact this

variable {X P0 Pf Id Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Finite (A x)]
  [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  {m : X → ℝ} {e δ p : ℝ} {N C C' : ℕ}

/-- hwi of seeded_pattern and seeded_pattern_quantum for the compiled prover, any fixed H; e bounds card J * card Z * m -/
theorem seeded_pattern_compiled {D : Type} [Finite D] [Nonempty D] {cut} (hc : Cut (D := D) I cut)
    (hH : ∀ x, (I x).HypWI (m x)) (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e)
    (H : Pts P0 St Wd Sn Nn → Val) (x : X) (w w' : {w // (I x).R w}) :
    ∃ L, KLle ((unif D).map (seedAtt I K cut H ⟨x, w⟩)) L e ∧
      KLle ((unif D).map (seedAtt I K cut H ⟨x, w'⟩)) L e :=
  (seed_hWitInd K hc hH hn H x w w').imp fun _ h => ⟨h.1.kl, h.2.kl⟩

/-- seeded_pattern for the compiled prover: any fixed H, quantum adversary, two valid inputs a request -/
theorem seeded_pattern_whole [Finite (Rq I)] {Pt Val' : Type} {cut} (hc : Cut I cut) (hH : ∀ x, (I x).HypWI (m x))
    (e0 : 0 ≤ e) (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (H : Pts P0 St Wd Sn Nn → Val)
    (𝒜 ψ) (h : Pt → Val') (name o dg) (two : Rq' → Σ x, Bool → {w // (I x).R w})
    (G : Wd' → Wd' → Dg → D₁ × Ws) (st : Ws → Sl) {d T' : ℕ} :
    let g : Bool → QSeeded B Unit Pt Val' Rq' Rc NS NF Wd' (Rq I) Dg (D₁ × Sl) := fun b =>
      ⟨ret (), 𝒜, ψ, fun _ => h, name, o, fun q => ⟨(two q).1, (two q).2 b⟩, fun _ => dg, fun _ => seedAtt I K cut H⟩
    ‖ψ‖ = 1 → 𝒜.Total d T' C' N →
    𝒜.Always (fun q' q => (g false).tri q' = (g false).tri q ↔ (g true).tri q' = (g true).tri q) [] →
    |(g false).real G st - (g true).real G st|
      ≤ √(2 * (N * e)) + ((g false).prfs G st + (g false).col) + ((g true).prfs G st + (g true).col) := by
  intro g h1 b hp
  exact seeded_pattern_quantum (g false) (g true).inp G st e0 h1 hp b fun _ q =>
    seeded_pattern_compiled I K hc hH hn H _ _ _

omit [∀ x, Finite (A x)] [∀ x, Finite (Z x)] in
/-- the last premise of repeated_seed for the compiled prover: the record shows the key, of mass ν -/
theorem repeated_seed_compiled {D Key : Type} [Finite D] [Nonempty D] {cut} (hc : Cut (D := D) I cut)
    (θ : Rc → Key) (κ : ∀ x, (V x →+ A x) → Key) (hθ : ∀ H0 x r, θ ((K H0 x).out r) = κ x r.1) {ν : ℝ}
    (hν : ∀ x k, ((I x).key.Pr fun T => κ x T = k) ≤ ν) (H : Pts P0 St Wd Sn Nn → Val) (q k) :
    ((unif D).Pr fun d => θ (seedAtt I K cut H q d) = k) ≤ ν := by
  have := congrArg (fun μ => Law.Pr μ fun c => κ q.1 c.1 = k) (hc q.1 q.2.1 q.2.2)
  simp only [Pr, E_map, E_bind, E_const] at this
  simp only [seedAtt, det, exe, hθ, Pr]
  exact this.trans_le (le_trans (E_mono _ fun T => E_le _ fun _ => E_le _ fun _ => le_rfl) (hν _ _))

omit [∀ x, Finite (A x)] [∀ x, Finite (Z x)] in
/-- the logging Sim of extraction is the Sim of the seeded statements -/
theorem extraction_log [Finite Val] (H : Pts P0 St Wd Sn Nn → Val) (s : Log X Val Nn Sn St Wd) (x : X) :
    (simL I K H s x).map (fun a => (a.1, a.2.1.1)) = simO I K H s.1.1 x := simL_proj I K H s x

variable [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]

/-- Leaves, no quantum query, all hops -/
theorem seeded_wi_classical [Finite (Rq I)] {cut} (hc : Cut I cut) (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (I x) (K H0 x) (I x).s δ)
    (g : Rom (Pts P0 St Wd Sn Nn) Val Rq' Rc NS NF Wd' (Rq I) Dg Tag) (hg : g.att = seedAtt I K cut)
    (hN : g.A.Reqs N) (hE : g.A.Early C 0) (hC : g.A.Calls C') :
    adv g.real (g.ideal (fun _ => none) rdH fun H L q => simO I K H L q.1)
      ≤ (C' + N) * (Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹) + g.seeded.col
        + (√(2 * (N * e)) + 2 * (N * ((C + N) * δ))) := by
  refine seeded_wi_lift g _ _ _ (fun 𝒜 a b _ => (adv_le_SD _ _).trans ?_) hN hE hC
  simp only [hg, seed_real K hc]
  exact sim_bound_true I K hH e0 hn h0 hM 𝒜 a b

/-- Early top, no quantum query, all hops; δ = p² -/
theorem seeded_wi_top_classical [Finite (Rq I)] {Pb : Type} {cut} (hc : Cut I cut)
    (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) (p0 : 0 ≤ p)
    (hM : ∀ H0 x, MassTop (I x) (K H0 x) δ p)
    (𝒜 : Adv (Pb ⊕ Pts P0 St Wd Sn Nn) Val Rq' Rc Bool) (hb : Pb → Val) (name o inp dg)
    (G : Wd' → Wd' → Dg → D₁ × Ws) (st : Ws → Sl) (hN : 𝒜.Reqs N) (hE : 𝒜.Early C 0) :
    let g : Seeded _ _ Val Rq' Rc NS NF Wd' (Rq I) Dg (D₁ × Sl) :=
      ⟨unif _, fun _ => 𝒜, fun H => Sum.elim hb H, name, o, inp, dg, seedAtt I K cut⟩
    adv (g.real G st) ((unif _).bind fun H => 𝒜.play (fun t => Sum.elim hb (rdH H t.1))
        (replay g.tri inp fun L q => simO I K H L q.1) (fun _ => none, []))
      ≤ g.prfs G st + g.col + (√(2 * (N * e)) + 2 * (N * ((C + N) * (δ + p)))) := by
  intro g
  refine (adv_tr _ g.fresh _).trans (add_le_add (g.seed_hop G st) ((adv_le_SD _ _).trans ?_))
  have x := strip_budget hb g.tri inp C 𝒜 []
  have := sim_bound_true_top I K hH e0 hn h0 p0 hM _ (x.2.1 _ hN) (x.2.2 _ _ le_rfl hE)
  simp only [MaskedHiding.Real, MaskedHiding.Ideal, ← strip_play, ← seed_real K hc] at this
  exact this

end MaskedHiding.HidingStatements
