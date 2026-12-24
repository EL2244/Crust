import AdaptiveUniformity
/-! Causality: if each coin depends on earlier messages only, the honest run exists, is unique, and is the
fixed point that Lay.sim assumes. -/
open Finset Polynomial
namespace AesProofSig
variable {S L P ι X Rw Y Dd I : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Rw] [DecidableEq Rw] [Fintype Y] [Fintype Dd] [DecidableEq Dd]
  [Fintype I] [DecidableEq I] {κ a m q n1 n2 η l : ℕ}

lemma zcM_pre (e : Cube a → L) : ∀ (m : ℕ) (τ c c' : Fin m → L) A B C (i : Fin m), (∀ j < i, c j = c' j) →
    zcM e m τ c A B C i = zcM e m τ c' A B C i
  | m + 1, τ, c, c', A, B, C, i => by
    refine Fin.cases (fun _ => rfl) (fun i h => ?_) i
    simp only [zcM, Fin.cons_succ, h 0 (Fin.succ_pos i)]
    exact zcM_pre e m _ _ _ _ _ _ i fun j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj)
lemma dM_pre {U : Type} [Fintype U] (v : U → L) (r) : ∀ (n : ℕ) ψ (δ δ' : Fin n → L) c (i : Fin n),
    (∀ j < i, δ j = δ' j) → dM v r n ψ δ c i = dM v r n ψ δ' c i
  | n + 1, ψ, δ, δ', c, i => by
    refine Fin.cases (fun _ => rfl) (fun i h => ?_) i
    simp only [dM, Fin.cons_succ, h 0 (Fin.succ_pos i)]
    exact dM_pre v r n _ _ _ _ i fun j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj)
lemma tr_pre {W : Type} [Fintype W] : ∀ (κ : ℕ) (ρ ρ' : Fin κ → L) (a t : W → Cube κ → L) (i : Fin κ),
    (∀ j < i, ρ j = ρ' j) → tr κ ρ a t i = tr κ ρ' a t i
  | κ + 1, ρ, ρ', a, t, i => by
    refine Fin.cases (fun _ => rfl) (fun i h => ?_) i
    simp only [tr, Fin.cons_succ, h 0 (Fin.succ_pos i)]
    exact tr_pre κ _ _ _ _ i fun j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj)

/-- v and v' agree on the first t messages. Order: R, quotient, zerocheck rounds, c', (eps, o_0), o_1, ..,
column rounds, V, opened rows. -/
structure Ag {j0 : Cube κ} (t : ℕ) (v v' : Sent S L Rw Dd κ a m q n1 n2 η l j0) : Prop where
  R : 0 < t → v.2.2.2.2.2.2 = v'.2.2.2.2.2.2
  mq : 1 < t → v.1.1 = v'.1.1
  mz : ∀ i : Fin m, 2 + i < t → v.1.2 i = v'.1.2 i
  c : 2 + m < t → v.2.2.2.1.1 = v'.2.2.2.1.1
  ε : 3 + m < t → v.2.1 = v'.2.1
  o1 : ∀ i : Fin n1, 3 + m + i < t → v.2.2.1.1 i = v'.2.2.1.1 i
  o2 : ∀ i : Fin n2, 3 + m + n1 + i < t → v.2.2.1.2 i = v'.2.2.1.2 i
  g : ∀ i : Fin κ, 3 + m + n1 + n2 + i < t → v.2.2.2.1.2.1 i = v'.2.2.2.1.2.1 i
  V : 3 + m + n1 + n2 + κ < t → v.2.2.2.1.2.2 = v'.2.2.2.1.2.2 ∧ v.2.2.2.2.2.1 = v'.2.2.2.2.2.1
  op : 4 + m + n1 + n2 + κ < t → v.2.2.2.2.1 = v'.2.2.2.2.1
/-- k and k' agree on the coins drawn before message number t (from 0). -/
structure Cg (t : ℕ) (k k' : Coins S L P X Rw Dd κ a m n1 n2 η l) : Prop where
  Γ : k.Γ = k'.Γ
  τ : 1 ≤ t → k.τ1 = k'.τ1 ∧ k.τ2 = k'.τ2
  r : 2 ≤ t → k.r = k'.r
  c : ∀ i : Fin m, 3 + i ≤ t → k.c i = k'.c i
  χ : 3 + m ≤ t → k.χ = k'.χ
  δ1 : ∀ i : Fin n1, 4 + m + i ≤ t → k.δ1 i = k'.δ1 i
  θ : 3 + m + n1 ≤ t → k.θ = k'.θ ∧ k.θ' = k'.θ'
  δ2 : ∀ i : Fin n2, 4 + m + n1 + i ≤ t → k.δ2 i = k'.δ2 i
  ρ : ∀ i : Fin κ, 4 + m + n1 + n2 + i ≤ t → k.ρ i = k'.ρ i
  J : 4 + m + n1 + n2 + κ ≤ t → k.J = k'.J

lemma Ag.eq {j0 : Cube κ} {v v' : Sent S L Rw Dd κ a m q n1 n2 η l j0} (h : Ag (5 + m + n1 + n2 + κ) v v') : v = v' :=
  Prod.ext (Prod.ext (h.mq (by omega)) (funext fun i => h.mz i (by omega))) (Prod.ext (h.ε (by omega))
    (Prod.ext (Prod.ext (funext fun i => h.o1 i (by omega)) (funext fun i => h.o2 i (by omega)))
    (Prod.ext (Prod.ext (h.c (by omega)) (Prod.ext (funext fun i => h.g i (by omega)) (h.V (by omega)).1))
    (Prod.ext (h.op (by omega)) (Prod.ext (h.V (by omega)).2 (h.R (by omega)))))))

/-- Coins that are arbitrary functions of the messages just before them are causal. -/
theorem causal_prev {j0 : Cube κ} (Γ) (f1 f2 : (Fin η → Fin l ⊕ Cube κ → S) → _) (fr : (Fin q → L) → _) (fc : Fin m → L × L → _)
    (fχ : L → _) (fδ : Fin n1 → (Cube a → L) → L → _) (fθ fθ' : (Fin n1 → L) → _) (fδ' : Fin n2 → L → _)
    (fρ : Fin κ → L × L → _) (fJ : ({j // j ≠ j0} → L) → (Fin l → L) → _) :
    let coins : Sent S L Rw Dd κ a m q n1 n2 η l j0 → Coins S L P X Rw Dd κ a m n1 n2 η l := fun v =>
      ⟨Γ, f1 v.2.2.2.2.2.2, f2 v.2.2.2.2.2.2, fr v.1.1, fun i => fc i (v.1.2 i), fχ v.2.2.2.1.1,
        fun i => fδ i v.2.1 (v.2.2.1.1 i), fθ v.2.2.1.1, fθ' v.2.2.1.1, fun i => fδ' i (v.2.2.1.2 i),
        fun i => fρ i (v.2.2.2.1.2.1 i), fJ v.2.2.2.1.2.2 v.2.2.2.2.2.1⟩
    ∀ t v v', Ag t v v' → Cg t (coins v) (coins v') := fun t v v' h =>
  ⟨rfl, fun e => ⟨congrArg f1 (h.R e), congrArg f2 (h.R e)⟩, fun e => congrArg fr (h.mq e),
    fun i e => congrArg (fc i) (h.mz i (by omega)), fun e => congrArg fχ (h.c (by omega)),
    fun i e => congrArg₂ (fδ i) (h.ε (by omega)) (h.o1 i (by omega)),
    fun e => ⟨congrArg fθ (funext fun i => h.o1 i (by omega)), congrArg fθ' (funext fun i => h.o1 i (by omega))⟩,
    fun i e => congrArg (fδ' i) (h.o2 i (by omega)), fun i e => congrArg (fρ i) (h.g i (by omega)),
    fun e => congrArg₂ fJ (h.V (by omega)).1 (h.V (by omega)).2⟩

namespace Lay
variable (z : Lay S L ι X Rw Y Dd (I → S) κ a m q n1 n2) (x : P → S) (N : Fin l → S[X]) (N' : Cube κ → S[X]) (j0 : Cube κ)
/-- Message number t depends only on the coins drawn before it. -/
theorem causal (t) (k k' : Coins S L P X Rw Dd κ a m n1 n2 η l) (h : Cg t k k') (T) :
    Ag (t + 1) (z.sent k x N N' j0 T) (z.sent k' x N N' j0 T) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hc : 2 + m ≤ t → k.c = k'.c := fun _ => funext fun j => h3 j (by omega)
  have hfd : 2 + m ≤ t → z.fd k = z.fd k' := fun a => by funext A; rw [fd, fd, hc a, h2 (by omega)]
  have hG : 3 + m ≤ t → z.G k = z.G k' := fun a => by
    funext A; rw [G, G, hfd (by omega), h4 a, (h1 (by omega)).2]
  have hε : 3 + m ≤ t → z.eps k = z.eps k' := fun a => by funext v A; rw [eps, eps, hG a]
  have hf0 : 3 + m ≤ t → z.f0 k = z.f0 k' := fun a => by
    funext ε; rw [f0, f0, kpw, kpw, hfd (by omega), h4 a, (h1 (by omega)).2, (h1 (by omega)).1, hc (by omega), h2 (by omega)]
  have hf1 : 3 + m + n1 ≤ t → z.f1 k = z.f1 k' := fun a => by
    funext ε
    rw [f1, f1, hf0 (by omega), hG (by omega), (h6 a).1, (h6 a).2, show k.δ1 = k'.δ1 from funext fun j => h5 j (by omega)]
  have hg : 3 + m + n1 + n2 ≤ t → z.g k = z.g k' := fun a => by
    funext ε w j; rw [g, g, hf1 (by omega), show k.δ2 = k'.δ2 from funext fun j => h7 j (by omega)]
  refine ⟨fun _ => ?_, fun _ => ?_, fun i _ => ?_, fun _ => ?_, fun _ => ?_, fun i _ => ?_, fun i _ => ?_,
    fun i _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp only [sent, regroup, view, Equiv.coe_fn_mk, mbar, o, back]
  · rw [h0]
  · simp only [q0, (h1 (by omega)).1, (h1 (by omega)).2]
  · rw [z0, z0, (h1 (by omega)).1, (h1 (by omega)).2, h2 (by omega),
      zcM_pre _ _ _ k.c k'.c _ _ _ i fun j hj => h3 j (by have := Fin.lt_def.1 hj; omega)]
  · rw [c', c', hfd (by omega)]
  · rw [hε (by omega)]
  · rw [hε (by omega), hf0 (by omega)]
    exact dM_pre _ _ _ _ _ _ _ i fun j hj => h5 j (by have := Fin.lt_def.1 hj; omega)
  · rw [hε (by omega), hf1 (by omega)]
    exact dM_pre _ _ _ _ _ _ _ i fun j hj => h7 j (by have := Fin.lt_def.1 hj; omega)
  · rw [hε (by omega), hg (by omega)]
    exact tr_pre _ _ _ _ _ i fun j hj => h8 j (by have := Fin.lt_def.1 hj; omega)
  · rw [hε (by omega), hg (by omega), show k.ρ = k'.ρ from funext fun j => h8 j (by omega)]; exact ⟨rfl, rfl⟩
  · rw [h9 (by omega)]

/-- If every coin is a function of the messages before it, each tape has exactly one transcript that is
honest for the coins it determines: the run. -/
theorem run_unique (coins : Sent S L Rw Dd κ a m q n1 n2 η l j0 → Coins S L P X Rw Dd κ a m n1 n2 η l)
    (hc : ∀ t v v', Ag t v v' → Cg t (coins v) (coins v')) (T) :
    ∃! v, z.sent (coins v) x N N' j0 T = v := by
  let F := fun v => z.sent (coins v) x N N' j0 T
  have A : ∀ t v v', Ag t (F^[t] v) (F^[t] v') := fun t => by
    induction t with
    | zero => intro v v'; constructor <;> intros <;> omega
    | succ t ih =>
      intro v v'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact z.causal x N N' j0 t _ _ (hc t _ _ (ih v v')) T
  let v0 : Sent S L Rw Dd κ a m q n1 n2 η l j0 := (0, 0, 0, 0, 0, 0, 0)
  refine ⟨F^[5 + m + n1 + n2 + κ] v0, ?_, fun v hv => ?_⟩
  · show F _ = _
    rw [← Function.iterate_succ_apply' F, Function.iterate_succ_apply]
    exact (A _ _ _).eq
  · rw [← Function.iterate_fixed (f := F) hv (5 + m + n1 + n2 + κ)]
    exact (A _ _ _).eq
end Lay
end AesProofSig
#print axioms AesProofSig.causal_prev
#print axioms AesProofSig.Lay.run_unique
