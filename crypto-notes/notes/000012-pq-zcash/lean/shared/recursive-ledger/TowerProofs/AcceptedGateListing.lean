import TowerProofs.ForgeryGame
/-! A form with no walk: the forger lists the gates of every proof that is accepted inside the log; a step may import any accepted item of lower rank. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs.System
open SealedCell
variable {In Out G : Type} [Fintype Out] {σ : Sig In Out} (s : System σ G)
structure GoodFrame (ε : ℝ) (rank : Item s.t.N → ℕ) : Prop extends s.t.GoodProof ε where
  /-- circuit = check and export semantics in one: rows and issued gates derive each asserted fact from accepted items of lower rank -/
  step : ∀ h B Iss it w, (∀ e, B e → h e.1 = e.2) → s.Fn B Iss → (s.t.N it.i).Valid it.x it.a w → (∀ g ∈ (s.t.N it.i).gates it.x w, Iss g) →
    ∀ f, s.outs it f → Rule s.Γ (s.m.env h Iss) (s.m.Q h B) (fun f => ∃ k, s.t.Ok B k ∧ rank k < rank it ∧ s.outs k f) f
  ax : ∀ h B Iss, (∀ e, B e → h e.1 = e.2) → s.Fn B Iss → s.Γ.Ax (s.m.env h Iss) (s.m.Q h B)
/-- the gates that the extractor decodes from some transcript accepted inside the log -/
def Listed (B : Log In Out) (g : G) : Prop := ∃ it : Item s.t.N, (s.t.N it.i).F.Acc B it.x ((s.t.N it.i).ver it.x) [] it.tr it.a ∧ g ∈ s.t.gs B it
/-- a validator accepts the chain c on proofs that it checked with calls in B -/
def AcceptsCalls (h : In → Out) (B : Log In Out) (Iss : G → Prop) (c : Led) : Prop :=
  s.Fn B Iss → Accepted s.Γ (s.m.env h Iss) (s.m.Q h B) (s.m.par h) (fun f => ∃ it, s.t.Ok B it ∧ s.outs it f) c
/-- the premises of the witness theorems (main, no_theft, ...) -/
def Wit (h : In → Out) (B : Log In Out) (Iss : G → Prop) (c : Led) : Prop := Inj (s.m.env h Iss) (s.m.Q h B) ∧ Reach (s.m.env h Iss) (s.m.par h) (s.m.Q h B) s.Γ.r c
variable {s} {ε : ℝ} {D : Finset (In × Out)} {h : In → Out} {Iss : G → Prop} {rank c}
theorem core_listed (g : s.GoodFrame ε rank) (hh : ∀ e ∈ D, h e.1 = e.2) (d0 : s.D0 ⊆ D) (lw : s.Law (· ∈ D)) (is : ∀ x, Iss x → ∃ e ∈ D, s.Hold e x) (a : s.AcceptsCalls h (· ∈ D) Iss c) :
    s.Wit h (· ∈ D) Iss c ∨ σ.Rb (s.Bad ε) D ∨ ∃ x, s.Listed (· ∈ D) x ∧ s.t.V x ∧ ¬ Iss x := by
  by_contra n; rw [not_or, not_or] at n
  have f : s.Fn (· ∈ D) Iss := ⟨⟨h, hh⟩, d0, is, fun c => n.2.1 (.inl c), fun e m z => n.2.1 (.inr ⟨e, m, .inr (.inl z)⟩), lw, fun e m z => n.2.1 (.inr ⟨e, m, .inr (.inr z)⟩)⟩
  have J := s.m.good h (· ∈ D) Iss f.col f.zero
  have : _root_.Fact _ := ⟨g.ax h _ _ hh f⟩
  have all : ∀ it, s.t.Ok (· ∈ D) it → ∀ u, s.outs it u → u.True s.Γ (s.m.env h Iss) (s.m.Q h (· ∈ D)) := fun it => by
    induction it using (InvImage.wf rank Nat.lt_wfRel.wf).induction with | _ it ih =>
    intro o u m
    have v := Tree.val_of_ok g.toGoodProof (fun _ _ => .inl) n.2.1 o
    exact (g.step h _ _ it _ hh f v (fun x k => by_contra fun c => n.2.2 ⟨x, ⟨it, o.1, k⟩, g.cert _ _ _ _ v x k, c⟩) u m).sound J fun u ⟨k, a, b, c⟩ => ih k b a u c
  exact n.1 ⟨J, (a f).reach J fun u ⟨it, o, m⟩ => all it o u m⟩
end TowerProofs.System
namespace TowerProofs.System
open SealedCell
variable {In Out M Cert Qy : Type} [Fintype Out] {σ : Sig In Out} (s : System σ (M × Cert)) (Sh : In × Out → M → Prop) (sg : M → Cert)
  (I : Ideal Qy (In × Out)) (fw : I.Ω → In → Out) (A : CP Qy (In × Out) M Cert Led) (ω : I.Ω)
/-- the run of all parties ends in an accepted chain without witnesses -/
def WinBare : Prop := let r := (A.real Sh sg s.D0).run (I.ans ω); let B := (· ∈ I.log ω (A.real Sh sg s.D0) s.D0)
  s.AcceptsCalls (fw ω) B (·.1 ∈ r.2) r.1 ∧ ¬ s.Wit (fw ω) B (·.1 ∈ r.2) r.1
/-- the simulator's log lists a pair that verifies on a message never sent to the signing oracle -/
def EUFSim : Prop := ∃ g, s.Listed (· ∈ ((A.sim Sh I ω s.D0).run sg).2) g ∧ s.t.V g ∧ g.1 ∉ ((A.sim Sh I ω s.D0).calls sg).map (·.1)
variable {s I fw}
theorem ledgerHold (hS : ∀ e g, Sh e g.1 → s.Hold e g) (hfw : ∀ ω e, I.Gr ω e → fw ω e.1 = e.2) (hlw : ∀ ω B, (∀ e, B e → I.Gr ω e) → s.Law B)
    {ε u v : ℝ} {N Q : ℕ} {rank} (g : s.GoodFrame ε rank) (hu : 0 ≤ u) (hv : 0 ≤ v) (st : I.Step (σ.Rb (s.Bad ε)) N u v)
    (h0 : ¬ σ.Rb (s.Bad ε) s.D0) (hM : #s.D0 + Q ≤ N) (hQ : ∀ ω, ((A.real Sh sg s.D0).calls (I.ans ω)).length ≤ Q) :
    I.PrC s.D0 (s.WinBare Sh sg I fw A) ≤ Q * (u + v * #s.D0) + v * (Q ^ 2 / 2) + I.PrC s.D0 (s.EUFSim Sh sg I A) := by
  refine le_trans (I.PrC_mono fun ω m ⟨a, n⟩ => ?_) ((I.PrC_or s.D0 _ _).trans (add_le_add_left (I.bound hu hv st h0 hM _ hQ) _))
  have lg := I.log_gr ω (A.real Sh sg s.D0) s.D0 (I.mem_con.mp m)
  obtain ⟨x, y, z⟩ := A.sim_real Sh sg I ω s.D0
  refine ((core_listed g (fun e k => hfw ω e (lg e k)) (I.sub_log ω _ _) (hlw ω _ lg) (fun g i => (z _ i).imp fun e k => ⟨k.1, hS e g k.2⟩) a).resolve_left n).imp_right fun f => ?_
  simpa only [EUFSim, x, y] using f
end TowerProofs.System
