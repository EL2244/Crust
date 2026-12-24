import MaskedHiding.SeededMaskHops
import MaskedHiding.ClassicalExtractionTools
/-! Seeded draws, classical hops and classical extraction.  u = Nat.card (NS ⊕ NF), p = 1 / Nat.card Wd. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding Adv

section seeded
variable {Ω Pt Val Rq Rc NS NF Wd In Dg D₁ Ws Sl : Type} [Finite NS] [Finite NF] [Finite Wd]
  [Nonempty Wd] [Finite Dg] [Finite In] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws]
  [Finite Sl] [Nonempty Sl]

/-- Side 0 is g, side 1 is g with inputs inp'.  hwi: on true coins both inputs of a request are within
relative entropy η (= nδ) of one law. -/
theorem seeded_pattern (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl)) (inp' : Rq → In)
    (G : Wd → Wd → Dg → D₁ × Ws) (st : Ws → Sl) {N : ℕ} {η : ℝ} (h0 : 0 ≤ η) :
    let g' : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl) := {g with inp := inp'}
    (∀ ω, (g.A ω).Always (fun q' q => g.tri q' = g.tri q ↔ g'.tri q' = g'.tri q) []) →
    (∀ ω, (g.A ω).Reqs N) →
    (∀ ω q, ∃ L, KLle ((unif _).map (g.att ω (g.inp q))) L η ∧ KLle ((unif _).map (g.att ω (inp' q))) L η) →
    adv (g.real G st) (g'.real G st)
      ≤ √(2 * (N * η)) + (g.prfs G st + g.col) + (g'.prfs G st + g'.col) := by
  intro g' hp hN hwi
  have a := g.seed_hop G st
  have b := g'.seed_hop G st
  have c := g.fresh_two inp' hp hN h0 fun ω q => (hwi ω q).imp fun L h => ⟨h.1.dv, h.2.dv⟩
  have d := adv_tr (g.real G st) g.fresh (g'.real G st)
  have e := adv_tri g.fresh g'.fresh (g'.real G st)
  linarith

/-- col is 0 if no (name, o) comes with two inputs -/
theorem seeded_col_zero (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl))
    (h : ∀ ω a, ∀ q ∈ (g.A ω).asked (g.h ω) a, ∀ q' ∈ (g.A ω).asked (g.h ω) a,
      g.name q = g.name q' → g.o q = g.o q' → g.inp q = g.inp q') : g.col = 0 := by
  unfold Seeded.col Pr
  rw [← g.μ.E_const 0]
  refine E_congr _ fun ω => ?_
  rw [← E_const (unif ((NS ⊕ NF) × Wd × In → D₁ × Sl)) 0]
  exact E_congr _ fun F => by
    rw [if_neg fun ⟨q, m, q', m', a, b, c, _⟩ => c (h ω _ q m q' m' a b)]; simp only [E_const]

/-- the leak: two requests agree on side 0 only; θ reads the key, which has mass at most ν (= q^-37) -/
theorem repeated_seed {Key : Type} (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl)) (inp' : Rq → In)
    (G : Wd → Wd → Dg → D₁ × Ws) (st : Ws → Sl) (θ : Rc → Key) (q₁ : Ω → Rq) (q₂ : Ω → Rc → Rq) {ν : ℝ} :
    let g' : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl) := {g with inp := inp'}
    (∀ ω, g.A ω = .req (q₁ ω) fun r₁ => .req (q₂ ω r₁) fun r₂ => .done (decide (θ r₂ = θ r₁))) →
    (∀ ω r, g.tri (q₁ ω) = g.tri (q₂ ω r) ∧ g'.tri (q₁ ω) ≠ g'.tri (q₂ ω r)) →
    (∀ ω i k, ((unif _).Pr fun d => θ (g.att ω i d) = k) ≤ ν) →
    1 - ν - g'.prfs G st - g'.col ≤ adv (g.real G st) (g'.real G st) := by
  intro g' hA ht hν
  have b := g'.seed_hop G st
  have a : ((g.real G st).E fun b => if b = true then (1:ℝ) else 0) = 1 := by
    simp only [Seeded.real, Seeded.on, E_bind, E_map, hA, eval]
    have := fun ω r => (ht ω r).1.symm
    simp only [Seeded.tri, Prod.mk.injEq] at this
    simp [this]
  have c : (g'.fresh.E fun b => if b = true then (1:ℝ) else 0) ≤ ν := by
    simp only [Seeded.fresh, E_bind]
    refine E_le _ fun ω => ?_
    have e : g'.A ω = g.A ω := rfl
    simp only [e, hA, play, playS, replay, look, E_map, E_bind, Option.elim_none, if_neg (ht ω _).2, E_ret]
    refine E_le _ fun d => le_trans (le_of_eq (E_congr _ fun d' => ?_)) (hν ω (inp' (q₂ ω (g.att ω (inp' (q₁ ω)) d)))
      (θ (g.att ω (inp' (q₁ ω)) d)))
    simp [g']
  rw [adv_E] at b ⊢
  have := (abs_le.mp b).2
  rw [a]; refine le_trans ?_ (le_abs_self _); linarith
end seeded

/-- leaf, classical: any true-coin bound ε lifts to seeded coins -/
theorem seeded_wi_lift {Pt Val Rq Rc NS NF Wd In Dg Tag σ : Type} [Finite Pt] [Finite Val]
    [Nonempty Val] [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag] [Finite In]
    (g : Rom Pt Val Rq Rc NS NF Wd In Dg Tag) (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val)
    (Sim : (Pt → Val) → σ → In → Law (Rc × σ)) {N C C' : ℕ} {ε : ℝ}
    (h : TrueCoin g.att s₀ rd Sim N C C' ε) (hN : g.A.Reqs N) (hE : g.A.Early C 0) (hC : g.A.Calls C') :
    adv g.real (g.ideal s₀ rd Sim)
      ≤ (C' + N) * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹) + g.seeded.col + ε :=
  g.seeded_zk s₀ rd Sim h hN hE hC

section extraction
variable {X P0 Pf Id Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  (I : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  (Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd)

/-- Classical.  Requests are any (format, statement).  The protocol may read H on the other tags.  Sim makes c calls.  Adversary and Sim
are one algorithm on H with C' + N c calls.  The bound holds for every algorithm F that computes their run
within that many calls, with the extractor reading the calls of F. -/
theorem extraction_bound {nxt ι fst} (hc : ∀ H0, Chains (Id := Id) (I H0) K Vf nxt ι fst)
    (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val X Rc (X × Pf)) {C' N c : ℕ} (hC : 𝒜.Calls C') (hN : 𝒜.Reqs N)
    (hS : ∀ s x, ∃ F, Computes c F fun H => simL (I fun p => H (.inl p)) K H s x)
    (Fail : X × Pf → List (Pts P0 St Wd Sn Nn × Val) → Prop) {ε : ℝ}
    (ks : KS (fun H => Acc (I fun p => H (.inl p)) K Vf H) Fail (C' + N * c) ε) :
    let run := fun H => 𝒜.playS (fun s => rdH H s.1.1) (simL (I fun p => H (.inl p)) K H) ((fun _ => none, []), [])
    (∀ H, (run H).map (fun r => (r.1, r.2.1.1)) = 𝒜.playS (rdH H) (simO (I fun p => H (.inl p)) K H) fun _ => none) ∧
    (∃ F, Computes (C' + N * c) F run) ∧ ∀ F, Computes (C' + N * c) F run →
      ((unif _).E fun H => (F H).Pr fun r => Acc (I fun p => H (.inl p)) K Vf (rdH H r.1.2.1.1) r.1.1 ∧ r.1.1.1 ∉ r.1.2.2 ∧
        Fail r.1.1 (r.2.map fun p => (p, H p)))
      ≤ ε + (unif _).E fun H => (run H).Pr fun r => Col (I fun p => H (.inl p)) K Vf nxt ι H r.1 r.2 := by
  intro run
  refine ⟨fun H => playS_proj (fun s : Log X Val Nn Sn St Wd => s.1.1) (rdH H) _ _ (simL_proj _ K H) 𝒜 _,
    compose (fun H (s : Log X Val Nn Sn St Wd) => rdH H s.1.1)
    (fun s p y => rdH (fun _ => y) s.1.1 p) (fun H s p => by
      rcases p with p | ⟨x, ν⟩
      · rfl
      · simp only [rdH, vw]; cases s.1.1 x <;> simp [Function.update_apply]) (fun H => simL (I fun p => H (.inl p)) K H) hS 𝒜 C' N
    ((fun _ => none, []), []) hC hN, fun F hF => ?_⟩
  refine le_trans ?_ (add_le_add (ks _ (hF.1.out Prod.fst)) le_rfl)
  rw [← E_add]
  refine E_mono _ fun H => ?_
  have e : run H = (F H).map Prod.fst := (hF.2 H).symm
  refine le_trans (Pr_mono _ fun r m h => ?_) ((Pr_orS (F H) (fun r => Acc (I fun p => H (.inl p)) K Vf H r.1.1 ∧
    Fail r.1.1 (r.2.map fun p => (p, H p))) fun r => Col (I fun p => H (.inl p)) K Vf nxt ι H r.1.1 r.1.2).trans (le_of_eq ?_))
  · exact (accept_H (hc _) 𝒜 H r.1 (by have := w_map_ne Prod.fst m; rwa [← e] at this) h.2.1 h.1).imp_left
      fun a => ⟨a, h.2.2⟩
  · rw [e]; simp only [Pr, E_map]
end extraction
end MaskedHiding.HidingStatements
