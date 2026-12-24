import NodeHiding.SmallJoins
import MaskedHiding.TopStatements
/-! view_uniform, the sampler, sampler_law. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] (S : Setup K F)
  {P : Circ F} {x : Fin 8 → K} {W W₂ : ℕ → ℕ → K} {c : ℕ → Coin F} {t : Fin 48 ↪ Fin n0}
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc

/-- view_uniform: fill reads coins, circuit and x only. -/
theorem view_uniform (hZ : P.Z) (h : Sat S P x W) (h3 : SpanTest c) (h4 : FoldTest K c) (ht : (c 41).t = some t) :
    (unif (Mask K F)).map (fun μ => core (view S P W c μ)) = unif (Core K F) ∧
    ∀ μ, let v := view S P W c μ
      v = fill S P x c t (core v) ∧ Eq1 S P x c v ∧ Eq2 S c t v :=
  ⟨core_unif S c hZ h h3 h4 ht, fun μ =>
    have a := eq1_view S c μ (sat_put S hZ h _)
    have b := eq2_view S c μ (sat_put S hZ h _) ht
    ⟨(fill_core S c h4.1 a b).symm, a, b⟩⟩

omit [Field K] [Field F] [Algebra K F] [CharP F 2] in
theorem view_uniform_space : Nat.card (Core K F) = Nat.card F ^ (k0 + 64 + 140 + 1) * Nat.card K ^ (52 * 48) := by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Pad), pad_card,
    pow_add, pow_mul, pow_one, mul_assoc]

/-- The view has the law of the sampler, which needs no table and is uniform on the solutions of the two
equations. -/
theorem view_uniform_sampler (hZ : P.Z) (h : Sat S P x W) (h3 : SpanTest c) (h4 : FoldTest K c) (ht : (c 41).t = some t) :
    (unif (Mask K F)).map (view S P W c) = sampler S P x c t ∧ ∀ v, (sampler S P x c t).w v
      = if Eq1 S P x c v ∧ Eq2 S c t v then (Nat.card (Core K F) : ℝ)⁻¹ else 0 := by
  refine ⟨view_law S c hZ h h3 h4 ht, fun v => ?_⟩
  have l := h4.1
  have e : ∀ q, fill S P x c t q = v ↔ (Eq1 S P x c v ∧ Eq2 S c t v) ∧ q = core v := fun q => by
    refine ⟨?_, fun ⟨a, b⟩ => b ▸ fill_core S c l a.1 a.2⟩
    rintro rfl
    refine ⟨⟨?_, fun j => ?_⟩, rfl⟩ <;> simp only [Eq1, fill] <;> field_simp <;> ring
  rw [sampler, w_map]
  simp only [e, Pr]
  by_cases g : Eq1 S P x c v ∧ Eq2 S c t v
  · simp only [g, true_and, if_true]
    exact (E_congr _ fun _ => by congr).trans (w_eq (unif (Core K F)) (core v)).symm
  · simp only [g, false_and, if_false, E_const]

/-- in sending order, all elements up to E₂ are uniform -/
theorem view_uniform_order (hZ : P.Z) (h : Sat S P x W) (h3 : SpanTest c) (h4 : FoldTest K c) (ht : (c 41).t = some t) :
    (unif (Mask K F)).map (fun μ => let v := view S P W c μ; ((v.m, v.s, v.E0), v.E2)) = unif _ := by
  have l := h4.1
  have w : W1 S P c 96 ≠ 0 := by
    rw [W1, GG_off S c (by norm_num), add_zero, W'_96 S c hZ]
    exact mul_ne_zero l (mul_ne_zero (right_ne_zero_of_mul h3.1) fun e => h4.2 (.inl e))
  refine (law_of' (fun v : Vw K F => ((v.m, v.s, v.E0), v.E2)) (view_law S c hZ h h3 h4 ht)).trans
    (UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (unif_of_shift _ fun τ => ⟨(0, τ.2.1, τ.1, τ.2.2, 0), fun _ => rfl⟩))
  refine ⟨(fun p => if (p : ℕ) = 96 then lam3 c ^ 2 * τ / W1 S P c 96 else 0, 0), fun q => ⟨?_, ?_⟩⟩ <;>
    simp only [fill, Prod.fst_add, Prod.snd_add, add_zero]
  rw [funext (nat_add _ _), dot_add, dot_one]
  field_simp; ring

/-- message i, made from the first i coins, is part i of the view at any coins that extend them -/
theorem prover_causal (μ : Mask K F) (cs : List (Coin F)) (h : ∀ j < cs.length, feed cs j = c j) :
    prover S P W μ cs = part cs.length (view S P W c μ) := Ag.part S P h W μ

/-- sampler_law, the law: 43 messages, any strategy with its own randomness ν -/
theorem sampler_law (hZ : P.Z) (h : Sat S P x W) (h' : Sat S P x W₂) {R : Type} (ν : Law R)
    (Γ : R → List (Vw K F) → Coin F) :
    let law := fun W => ν.bind fun r => (unif (Mask K F)).map fun μ => (r, trace (InCut S) (prover S P W μ) (Γ r) 43)
    law W = law W₂ :=
  MaskedHiding.HidingStatements.equal_traces _ _ _ _ _ _ (fun cs g _ => pre_law S hZ h h' cs g) ν Γ

omit [CharP F 2] [Finite K] [Finite F] in
/-- sampler_law, the stops: the cut trace fixes after how many coins the prover stops.  Either the prover's
own trace is the cut trace, or it ends before f₁ (message 41), so before the tail and both searches. -/
theorem sampler_law_stops (μ : Mask K F) (Γ : List (Vw K F) → Coin F) :
    let v := trace (InCut S) (prover S P W μ) Γ 43
    let w := trace (InLive S) (prover S P W μ) Γ 43
    w.2.length = stopAt S v.2 ∧ (w = v ∨ w.2.length ≤ 41) := stops_fixed S _ Γ

omit [CharP F 2] in
/-- the messages of iop are the cut trace, then none -/
theorem iop_is_trace (μ : Mask K F) (Γ : List (Option (Vw K F)) → Coin F) (n : ℕ) :
    (run ((iop S P).msg x W μ) Γ n).1.reduceOption
      = (trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) n).1 := (run_cut S μ Γ n).1
end NodeHiding.HidingResults
