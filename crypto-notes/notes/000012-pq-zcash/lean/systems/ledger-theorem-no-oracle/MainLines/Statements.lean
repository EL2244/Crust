import Extraction.Uncut
import Extraction.Level
import Extraction.Replay
import Extraction.ReedSolomon
import Extraction.ZK
import Extraction.Mark
import Extraction.Example
import Extraction.Sim
import Extraction.WorkFactor
import Extraction.Machine
/-!
# The statements

Definitions to read first: Law, E, P, Ex; Tree and draw; Game and Params; Point, MeanU and Hyp. Rounds count from 0.
M.law is the law of a run. M.PP is the product measure of the main run and all infinite tapes. M.Ev A is the
event that A holds for all long enough cuts of the tapes, and M.MeanU f is the mean of the limit of a count f.
-/
open Finset BigOperators Classical MeasureTheory
namespace TapeTheorems.MainResultsModel
variable {S : Sys}

/-- Two valid paths to different columns at one position of one root give a collision. -/
theorem paths_collide (p : ℕ) (o o' : S.Opening) (ne : o.col ≠ o'.col) (len : o.path.length = o'.path.length)
    (rt : climb S.h S.node (S.h (S.leaf (o.salt, o.col))) p o.path =
      climb S.h S.node (S.h (S.leaf (o'.salt, o'.col))) p o'.path) :
    Coll S.h (clash S.h S.node (S.leaf (o.salt, o.col)) (S.leaf (o'.salt, o'.col)) p o.path o'.path) :=
  clash_coll _ _ S.node_inj _ _ _ _ _ (fun e => ne (Prod.mk.inj (S.leaf_inj e)).2) len rt

/-- The tree of a program that keeps G as a table samples only new queries, and an accepted,
untouched stub has all its queries on the log. These are the fields fresh and derive of Game. -/
alias tables_give_trees := machine

/-- A replay from s has the law of a run given that it goes through s. -/
theorem draw_is_conditional (M : MainLine S) (s : M.Fork) (f : M.Run → ℝ) :
    M.law.E (fun H => ind (M.On s H) * f H) = M.law.P (M.On s) * (M.t.draw S.oracle s).E f :=
  M.reach_eq s ▸ M.draw_cond s f

/-- The filter passes exactly when u is listed, at most K values are listed, and a failure of a
filter of F_i solves S_i. -/
theorem filter_facts (M : MainLine S) :
    (∀ s K u l, filt (M.val s) K u ∅ l = .pass ↔ u ∈ lst (M.val s) K ∅ l) ∧ (∀ s K l, #(lst (M.val s) K ∅ l) ≤ K) ∧
    ∀ H tp, ∀ π ∈ M.Out H, ∀ i ≤ π.last, ∀ U, M.Fil i H tp π = .fail U → S.Solves π.id i (insert (π.val i) U) :=
  ⟨fun _ _ _ _ => pass_iff _ _ _ _, fun _ _ _ => lst_card _ _ _, fun _ _ _ hπ _ hi _ h => M.fail_solves hπ hi h⟩

/-- Exchange. -/
theorem exchange_form (M : MainLine S) (s : M.Fork) (New : List M.Run → M.Run → Prop) (n : ℕ)
    (few : ∀ l : List M.Run, #{j ∈ range l.length | NewAt New l j} ≤ n) (read : M.Run → List M.Run → Finset ℕ)
    (rule : ∀ H l, ∀ j ∈ read H l, M.On s H ∧ j < l.length ∧ New (l.take j) H) :
    M.MeanU (fun H tp => #(read H (tp s))) ≤ .ofReal (n * M.law.P (M.On s)) :=
  M.MeanU_le (fun _ _ => Nat.cast_nonneg _) fun k => M.exchange_at s New n k few read rule

/-- The all-witnesses theorem. δ_i is the probability of M.Ev (M.FWin id i). -/
theorem all_witnesses (M : MainLine S) :
    (M.PP.real (M.Ev M.ExtOk)ᶜ ≤
      S.sumKinds fun id i => S.K id i * (S.iop id).ε i * M.N id i + M.PP.real (M.Ev (M.FWin id i))) ∧
    (∀ id, ∀ i ≤ (S.iop id).last, M.MeanU (fun H tp => M.FRuns id i H tp) ≤ .ofReal (1 + S.K id i * M.N id i)) ∧
    M.MeanU (fun H tp => M.ExtRuns H tp) ≤ .ofReal (1 + ∑ id, S.K id 0 * (S.iop id).ℓ * M.N id 0) ∧
    M.law.E (fun H => #(M.Out H)) ≤ ∑ id, M.N id 0 :=
  ⟨M.all_witness_uncut, fun id i hi => M.MeanU_le (fun _ _ => Nat.cast_nonneg _) fun n => M.cost_F n id i hi,
    M.MeanU_le (fun _ _ => Nat.cast_nonneg _) M.cost_Ext, M.cost_Dec⟩

/-- The limits exist: an output of Ext does not change on longer tapes. -/
theorem ext_is_final (M : MainLine S) (H : M.Run) (tp tp' : M.Tapes) (longer : ∀ s, tp s <+: tp' s) :
    ∀ π ∈ M.Out H, M.Ext H tp π ≠ .nothing → M.Ext H tp' π = M.Ext H tp π := fun _ hπ => M.Ext_stable hπ longer

/-- The query budget; m is any bound on the maximum. -/
theorem budget_form (M : MainLine S) (Q : ℕ) (hQ : ∀ H, M.t.nq H ≤ Q) (Λ : S.Ty → ℕ → ℝ) (m : ℝ) (m0 : 0 ≤ m)
    (hm : ∀ id, ∀ i ≤ (S.iop id).last, (1 / 2) ^ S.b id i * Λ id i ≤ m) :
    S.sumKinds (fun id i => Λ id i * M.N id i) ≤ Q * m := M.query_budget Q hQ Λ m m0 hm

/-- The order lemma; |Link| = 2^μ. -/
theorem link_order (t : Tree S.Query S.Ans) (fresh : ∀ H, ((t.qlog H).map Prod.fst).Nodup) (Q : ℕ) (hQ : ∀ H, t.nq H ≤ Q) :
    (t.law S.oracle).P (fun H => ¬ ∀ π : S.Proof, π.trace ⊆ t.qlog H → π.trace.Sublist (t.qlog H)) ≤
      Q / Fintype.card S.Link := order_lemma t fresh Q hQ

/-- δ W ≤ θ. An outcome of F has a time ≥ 1 and a verdict ok; succ P ok time m n is the success of F[n] over m
outcomes of F. -/
theorem work_factor_general {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ok : Ω → Prop)
    (time : Ω → ℕ) (hok : Measurable ok) (ht : Measurable time) (t1 : ∀ ω, 1 ≤ time ω) (θ : ℝ) (θ0 : 0 ≤ θ)
    (hθ : ∫⁻ ω, time ω ∂P ≤ .ofReal θ) :
    (∀ (m : ℕ) (ψ : ℕ → ℝ), (∀ n < m, succ P ok time m n ≤ ψ n) → P.real {ω | ok ω} * ∑ n ∈ range m, max 0 (1 - ψ n) ≤ θ) ∧
    ∀ L : ℕ, (Law.uniform (Fin (L + 1))).E (fun n =>
        1 - (1 - succ P ok time (L + 1) (L - n)) * (1 - succ P ok time (L + 1) n)) ≤ 1 / 2 →
      P.real {ω | ok ω} * ((L + 1) / √2) ≤ θ := level_general P ok time hok ht t1 θ θ0 hθ

/-- The ledger theorem. Hyp holds Q, κ, the work factors W_i and W* = Wc, and the bound m on the maximum. -/
theorem ledger_bound_form {t : Tree S.Query S.Ans} (G : Game S t) (b : Break S t.Run) (Win Short : t.Run → Prop)
    (hw : G.Witnessed b Win Short) {Q : ℕ} {κ T Wc m : ℝ} {W : S.Ty → ℕ → ℝ} (h : G.Hyp b Q κ T Wc m W) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short +
      G.line.PP.real (G.line.Ev fun H tp => b.Hit H (G.line.ExtBrk b H tp)) + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc := G.ledger_uncut b Win Short hw h

/-- The one-replay lemma. slot lists the opened proofs of a type under n indices; psi is δ'_i. -/
theorem one_replay (M : MainLine S) (Q : ℕ) (hQ : ∀ H, M.t.nq H ≤ Q) (hK : ∀ id i, S.K id i = 1) (n : S.Ty → ℕ)
    [∀ id, NeZero (n id)] (slot : ∀ id, M.Run → Fin (n id) → Option S.Proof)
    (hslot : ∀ H, ∀ π ∈ M.Out H, ∃ j, slot π.id H j = some π) :
    S.sumKinds (fun id i => M.PP.real (M.Ev (M.FWin id i))) ≤
      √(Q * S.sumKinds fun id i => n id * M.psi i (n id) (slot id) / 2 ^ S.b id i) := by
  have c0 : ∀ id i, 0 ≤ n id * M.psi i (n id) (slot id) := fun id i =>
    mul_nonneg (Nat.cast_nonneg _) (Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _)
  refine M.replay_sum Q hQ _ _ c0 fun id i hi => (Real.le_sqrt measureReal_nonneg
    (mul_nonneg (M.N_nonneg id i) (c0 id i))).mp (M.Ev_le fun k => Real.le_sqrt_of_sq_le
      (M.replay_kind id i hi (hK id i) _ _ (fun H π hπ e => ?_) k))
  subst e; exact hslot H π hπ

/-- Any bound Δ on Σ δ_i can replace the terms in W_i. -/
theorem ledger_bound_replaced {t : Tree S.Query S.Ans} (G : Game S t) (b : Break S t.Run) (Win Short : t.Run → Prop)
    (hw : G.Witnessed b Win Short) {Q : ℕ} {κ T Wc m Δ : ℝ} (hQ : ∀ H, t.nq H ≤ Q)
    (hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ κ) (T0 : 0 ≤ T) (K1 : ∀ id, 1 ≤ S.K id 0) (m0 : 0 ≤ m)
    (hm : ∀ id, ∀ i ≤ (S.iop id).last, S.K id i / 2 ^ S.b id i *
      ((S.iop id).ε i + (if i = 0 then ((S.iop id).ℓ + 1) / Wc else 0) * T) ≤ m) (Wc0 : 0 < Wc)
    (hWc : G.line.PP.real (G.line.Ev fun H tp => b.Solved (G.line.ExtBrk b H tp)) ≤
      T * (G.line.MeanU G.line.ExtBrkTime).toReal / Wc)
    (hΔ : S.sumKinds (fun id i => G.line.PP.real (G.line.Ev (G.line.FWin id i))) ≤ Δ) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short +
      G.line.PP.real (G.line.Ev fun H tp => b.Hit H (G.line.ExtBrk b H tp)) + Q * m + Δ + 2 * T / Wc := by
  have := G.assemble_uncut b Win Short hw (W := fun _ _ => 0) (Δ := Δ) ⟨hQ, hκ, T0, K1, m0, by simpa using hm⟩ Wc0
    (fun n => by
      simpa [Sys.sumKinds] using (S.sumKinds_mono fun id i _ => (G.line.FWin_stable id i).le (fun _ _ h => h) n).trans hΔ)
    hWc
  simp only [div_zero, Sys.sumKinds, sum_const_zero] at this
  linarith

open Ledger in
/-- The ledger facts, and the pool covers the claims. -/
theorem ledger_covers_claims {Hash : Type} {L : Ledger Hash} (es : List L.Entry) (snaps : List (List Hash)) (cl : List L.Note)
    (wit : ∀ e ∈ es, Spend e.tx e.w) (acc : Accepted (es.map (·.tx)) snaps) (claims : Claims (es.map (·.tx)) cl)
    (free : NoColl L.h (calls snaps cl (es.map (·.w)))) :
    (∀ o ∈ inputs es, (leaves (es.map (·.tx)))[o.ι]? = some o.cm) ∧
    (∀ o ∈ inputs es, ∃ z, (outputs es)[o.ι]? = some z ∧ z.2.1 = o.v) ∧
    ((inputs es).map (·.ι)).Nodup ∧
    (∀ o ∈ cl, o.ι ∉ (inputs es).map (·.ι) ∧ ∃ z, (outputs es)[o.ι]? = some z ∧ z.2.1 = o.v) ∧
    total (cl.map (·.v)) ≤ pool (es.map (·.tx)) := ledger_lemma es snaps cl wit acc claims free

/-- The supply theorem. S holds the spend types alone; queries of other types are coin nodes. -/
theorem supply_bound {t : Tree S.Query S.Ans} {G : Game S t} {L : Ledger S.Hash} (P : Supply G L)
    (sel : ∀ H, ∀ π ∈ P.spends H, π ∈ G.Sel H) {Q : ℕ} {κ T Wc m : ℝ} {W : S.Ty → ℕ → ℝ}
    (h : G.Hyp P.toBreak Q κ T Wc m W) :
    G.line.law.P P.Sup ≤ κ + Q / Fintype.card S.Link + Q * m + S.sumKinds (fun id i => T / W id i) + 2 * T / Wc := by
  let C : t.Run → Prop := fun _ => False
  have z : G.line.law.P C = 0 := Law.P_false _
  have := G.ledger_uncut P.toBreak P.Sup C ⟨fun _ h => h.1, fun H rd hs _ w hw =>
    Or.inl (P.brk_found rd.1 hs w fun π hπ => hw π (sel H π hπ))⟩ h
  have x := G.line.Ev_le (A := fun H tp => P.toBreak.Hit H (G.line.ExtBrk P.toBreak H tp)) (c := 0) fun n => by
    simp [MainLine.Pr, Supply.toBreak, ind, MainLine.Mean_const]
  linarith

/-- The simulation lemma. A holds all other parties and the event. One hypothesis is for the explicit distinguisher mid
with a leaf oracle; ζ1 bounds the probability of a stop. (Z1) is asked only of challenges that the prover answers. -/
theorem simulation_bound [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] (P : Prover S)
    (z : S.Stmt × S.Port → P.Chals → (P.View → ℝ) → ℝ)
    (Z1 : ∀ e ρ g, P.Answered ρ → z (P.x e, P.y e) ρ g = (P.coins e).E fun r => g (P.view r ρ)) (A : P.Adv) (tb : P.Table) {γ ζ1 : ℝ}
    (Z2 : |P.val 1 (P.mid P.hashLeaf) A tb - P.val 1 (P.mid fun _ => Law.uniform S.Hash) A tb| ≤ γ)
    (Z3 : P.val 0 (P.real (some 1)) A tb ≤ ζ1) :
    |P.val 1 (P.real none) A tb - P.val 1 (P.sim z) A tb| ≤ ζ1 + γ := P.simulation z Z1 A tb Z2 Z3

section auth
variable {L : Ledger S.Hash} [Fintype L.Key] [Nonempty L.Key] [Fintype S.Hash] {U : ℕ}
  {nx : Keys L U → Tree S.Query S.Ans} {G : Game S (keyTree nx)} {A : AuthData G}

/-- The authority theorem in the simulated game (ζ is in simulation_bound), joint form. |Hash| = 2^σ, |Key| = 2^|sk|. -/
theorem authority_bound_joint (R : A.Rules) (P : Supply G L) (sel : ∀ H, ¬ A.Thf H → ∀ π ∈ P.spends H, π ∈ G.Sel H)
    {Q : ℕ} {κ T Wc m W' W1 : ℝ} {W : S.Ty → ℕ → ℝ} (h : G.Hyp (A.toBreak P.brk) Q κ T Wc m W)
    (h' : G.line.law.P A.CutColl ≤ T / W') (h1 : G.line.law.P A.DigColl ≤ T / W1) :
    G.line.law.P (fun H => A.Thf H ∨ P.Sup H) ≤ κ + Q / Fintype.card S.Link +
      (T / W' + T / W1 + U ^ 2 / Fintype.card L.Key) + U * (Fintype.card S.Hash / Fintype.card L.Key) + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc := by
  have c : G.line.law.P A.Short ≤ _ := (Law.P_or _ _ _).trans (add_le_add AuthData.equal_keys
    ((Law.P_or _ _ _).trans (add_le_add h' h1)))
  have x := G.line.Ev_le (AuthData.hit_bound R P.brk)
  exact (G.ledger_uncut _ _ _ (AuthData.witnessed R P.Sup P.brk (fun _ h => h.1) fun H rd hs nt w hw =>
    P.brk_found rd.1 hs w fun π hπ => hw π (sel H nt π hπ)) h).trans (by linarith)

/-- The authority theorem in the simulated game, Thf alone. S holds the approval types alone. -/
theorem authority_bound (R : A.Rules) {Q : ℕ} {κ T Wc m W' W1 : ℝ} {W : S.Ty → ℕ → ℝ}
    (h : G.Hyp (A.toBreak fun _ _ => none) Q κ T Wc m W)
    (h' : G.line.law.P A.CutColl ≤ T / W') (h1 : G.line.law.P A.DigColl ≤ T / W1) :
    G.line.law.P A.Thf ≤ κ + Q / Fintype.card S.Link +
      (T / W' + T / W1 + U ^ 2 / Fintype.card L.Key) + U * (Fintype.card S.Hash / Fintype.card L.Key) + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc := by
  have c : G.line.law.P A.Short ≤ _ := (Law.P_or _ _ _).trans (add_le_add AuthData.equal_keys
    ((Law.P_or _ _ _).trans (add_le_add h' h1)))
  have x := G.line.Ev_le (AuthData.hit_bound R fun _ _ => none)
  exact (Law.P_mono _ fun _ => Or.inl).trans ((G.ledger_uncut _ _ _ (AuthData.witnessed R (fun _ => False) _
    (fun _ h => h.elim) fun _ _ h => h.elim) h).trans (by linarith))

/-- The hidden-signer lemma; D.mult = 1 for uniform keys. D.factor is (1 + n_T)(ℓ+1) for spends and ℓ+3 for approvals. The finder for C* is
cut at tape length n, and W* = Wc is assumed in the limit of long cuts (LimitWork). -/
theorem hidden_signer (D : Signers G) (b : Break S G.line.Run) (Win Short : G.line.Run → Prop) (hw : D.Witnessed b Win Short)
    {Q : ℕ} {κ T Wc m : ℝ} {W : S.Ty → ℕ → ℝ} (hQ : ∀ H, (keyTree nx).nq H ≤ Q)
    (hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ κ) (T0 : 0 ≤ T) (K1 : ∀ id, 1 ≤ S.K id 0) (m0 : 0 ≤ m)
    (hm : ∀ id, ∀ i ≤ (S.iop id).last, S.K id i / 2 ^ S.b id i *
      ((S.iop id).ε i + T / W id i + (if i = 0 then D.factor id / Wc else 0) * T) ≤ m) (W0 : ∀ id i, 0 < W id i)
    (hW : ∀ id, ∀ i ≤ (S.iop id).last, G.line.PP.real (G.line.Ev (G.line.FWin id i)) ≤
      T * (G.line.MeanU fun H tp => G.line.FRuns id i H tp).toReal / W id i)
    (hWc : LimitWork Wc (fun n => G.line.Mean3 n fun H x => ind (b.Solved (D.extBrk b H x)))
      fun n => T * (2 + G.line.Mean3 n fun H x => D.time H x)) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short +
      U * (D.nS * Fintype.card S.Hash * D.mult / Fintype.card L.Key) + Q * m + S.sumKinds (fun id i => T / W id i) +
      2 * T / Wc :=
  (D.hidden_lemma b Win Short hw hQ hκ T0 K1 m0 hm (fun n => (S.sumKinds_mono fun id i hi =>
    ((G.line.FWin_stable id i).le (fun _ _ h => h) n).trans ((hW id i hi).trans (G.up T0
      (fun _ _ => Nat.cast_nonneg _) (fun n => G.line.cost_F n id i hi) (W0 id i)))).trans_eq (add_zero _).symm)
    hWc).trans_eq (add_zero _)

/-- The hidden-signer lemma with a bound Δ on Σ δ_i, as in the one-replay lemma, in place of the terms in W_i. -/
theorem hidden_signer_replaced (D : Signers G) (b : Break S G.line.Run) (Win Short : G.line.Run → Prop)
    (hw : D.Witnessed b Win Short) {Q : ℕ} {κ T Wc m Δ : ℝ} (hQ : ∀ H, (keyTree nx).nq H ≤ Q)
    (hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ κ) (T0 : 0 ≤ T) (K1 : ∀ id, 1 ≤ S.K id 0) (m0 : 0 ≤ m)
    (hm : ∀ id, ∀ i ≤ (S.iop id).last, S.K id i / 2 ^ S.b id i *
      ((S.iop id).ε i + (if i = 0 then D.factor id / Wc else 0) * T) ≤ m)
    (hΔ : S.sumKinds (fun id i => G.line.PP.real (G.line.Ev (G.line.FWin id i))) ≤ Δ)
    (hWc : LimitWork Wc (fun n => G.line.Mean3 n fun H x => ind (b.Solved (D.extBrk b H x)))
      fun n => T * (2 + G.line.Mean3 n fun H x => D.time H x)) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short +
      U * (D.nS * Fintype.card S.Hash * D.mult / Fintype.card L.Key) + Q * m + Δ + 2 * T / Wc := by
  have := D.hidden_lemma b Win Short hw (W := fun _ _ => 0) (Δ := Δ) hQ hκ T0 K1 m0 (by simpa using hm) (fun n => by
    simpa [Sys.sumKinds] using (S.sumKinds_mono fun id i _ => (G.line.FWin_stable id i).le (fun _ _ h => h) n).trans hΔ)
    hWc
  simp only [div_zero, Sys.sumKinds, sum_const_zero] at this
  linarith
end auth

open Polynomial in
/-- The Reed–Solomon IOP is an instance of IOP with these errors. -/
theorem rs_iop_instance {F Row Inst Chal : Type} [Field F] [Fintype Row] [Fintype Chal] (C : RS F Row Inst Chal) :
    ∃ I : IOP Inst F[X] (Row → F) Chal (Row → F[X]), I.last = 2 ∧ I.ℓ = C.ℓ ∧ I.law = C.law ∧ I.pos = C.pos ∧
      I.V = C.V ∧ I.R = C.Enc ∧ I.ε = C.ε ∧ I.Dec = C.Dec := ⟨C.iop, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Polynomial ZeroKnowMask in
/-- Zero knowledge of the Reed–Solomon IOP, for exactly t = |P| opened points z and k0 = |I| points x. The view is a bijection from the
prover's coins onto a set that depends on the target alone, so it is uniform there. comp is the unmasked part of
Ψ(z, φ(z)). ZeroKnowMask.rest_of_view gives the two remaining entries of a column. -/
theorem rsIopColumn_zk {F P I W : Type} [Field F] [Fintype P] [Fintype I] [Fintype W] (z : P → F) (x : I → F) (J : ℕ)
    (distinct : Function.Injective (Sum.elim x z)) (ρ : W → F) (ρ' : Fin (J + 1) → F) (comp : (W → F[X]) → F[X])
    (w : W → I → F) (target : F)
    (honest : ∀ φ : W → F[X], (∀ a, (φ a).degree < (Fintype.card I + Fintype.card P : ℕ) ∧ ∀ i, (φ a).eval (x i) = w a i) →
      (comp φ).degree < (Fintype.card I + Fintype.card P + J * Fintype.card I : ℕ) ∧ ∑ i, (comp φ).eval (x i) = target) :
    Set.BijOn (view (I := I) z J ρ ρ' comp) (Coins (P := P) x J w) (Views x J target) :=
  view_bij z x J distinct ρ ρ' comp w target honest

open MarkingGame in
/-- The marking game: two edges of one site are shown with probability at most R m. -/
theorem path_max_first_term {Edge : Type} [Fintype Edge] (σ : Hist Edge → List Edge) (up : Edge → List Edge)
    (paths : ∀ h l e l', σ h = l ++ e :: l' → l = up e) (μ : Edge → Law Bool) (m : ℝ) (m0 : 0 ≤ m)
    (hm : ∀ e, (μ e).P (· = true) ≤ m) (n R : ℕ)
    (hR : ∀ mk, ∑ k ∈ range n, ind (∃ e ∈ σ (hist σ mk k), ¬ Used (hist σ mk k) e) ≤ R) :
    (Law.pi μ).P (fun mk => Two up (hist σ mk n)) ≤ R * m := mark σ up paths μ m m0 hm n R hR

/-- The last-fork theorem, tapes cut at n: error, draws of Ext', draws of F_0 beyond those. -/
theorem last_fork (C : Plus S) (M : MainLine S) :
    (∃ c : ℝ, ∀ n > 0, M.Pr n (fun H tp => ¬ ∀ π ∈ M.Out H, ∃ w, C.ext M H tp π = some w ∧ π.Witness w) ≤
      S.sumKinds (fun id i => S.K id i * (S.iop id).ε i * M.N id i) + S.sumKinds (fun id i => M.Pr n (M.FWin id i)) +
      ∑ id, C.ω id * C.δ0 M id n + c / n) ∧
    (∀ n id, M.Mean n (fun H tp => C.draws M id H tp) ≤ S.K id (S.iop id).last * C.a id * M.N id (S.iop id).last) ∧
    ∀ n id j, M.Mean n (fun H tp => C.draws0 M id j H tp) ≤ S.K id 0 * (S.iop id).ℓ * M.N id 0 :=
  ⟨⟨_, C.error M⟩, C.cost M, C.cost0 M⟩
/-- The ledger theorem for Ext'. -/
alias last_fork_ledger := Plus.ledger_last_challenge
/-- Chained digests that share the last call collide below it. -/
alias chained_digests := chained

/-- Non-vacuity of the all-witnesses and ledger theorems: all hypotheses hold for every W > 0, the cheater wins with probability 5/16,
the bound is 3/4 + 12/W, and for the true statement Out is nonempty with probability at least 1/4. -/
theorem toy1 (W : ℝ) (hW : 0 < W) :
    (Toy.game false).Hyp (Toy.brk false) 2 0 1 W (1 / 4 + 4 / W) (fun _ _ => W) ∧
    (Toy.game false).Witnessed (Toy.brk false) (Toy.game false).Acc (fun _ => False) ∧
    (Toy.game false).line.law.P (Toy.game false).Acc = 5 / 16 ∧
    (Toy.game false).line.law.P (Toy.game false).Acc ≤ 3 / 4 + 12 / W ∧
    1 / 4 ≤ (Toy.game true).line.law.P fun H => ((Toy.game true).line.Out H).Nonempty :=
  ⟨Toy.hyp false W hW, Toy.witnessed, Toy.acc_prob false, Toy.toy_bound W hW, Toy.toy_out⟩
/-- Non-vacuity of the supply and authority theorems: the hypotheses hold, and Sup and Thf have positive probability. -/
alias toy2 := Toy.toy_supply
alias toy3 := Toy.toy_authority
/-- Non-vacuity of the hidden-signer lemma: a game with a spend and a tied, named approval. -/
alias toy4 := Toy.toy_signers
end TapeTheorems.MainResultsModel
