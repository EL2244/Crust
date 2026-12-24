import BlockCiphers.ShortWitnesses.Summation.MixturesOfPlantedMatrices
import Foundations.Prob.Majority

/-! Solvers of the hint problem (`Finds`) are closed under three operations. A solver for pseudorandomly stretched
labels gives one for their keys (`unpad`), solvers for several values run in parallel (`pi`), and a majority of
independent runs on slices of the labels reduces the error (`majority`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm.Coord.Finds

variable {c : Coord} {D P O : Type} [Bits D] [Bits P] [Finite P] [Nonempty P] [Bits O] {S : ℕ} {η : ℝ}

/-- From pads to keys: apply the solver for the pads of the entries to the pads of all entries, and
replace those keys that are not planted. -/
theorem unpad {K : Type} [Bits K] [Finite K] [Nonempty K] [Faithful O] {s t : ℕ} {ε : ℝ} {pad : K → P}
    (hpad : Pseudorandom s ε pad) (ht : LocalCirc pad t) {g : D → (c.X → F2) → c.X → K} {τ : (c.X → F2) → O}
    (h : c.Finds (fun d x a => pad (g d x a)) τ S η) (hS : S + len O ≤ s) :
    c.Finds g τ (S + 2 * Fintype.card c.X * len P * t) (η + 2 * Fintype.card c.X * ε) := by
  obtain ⟨Ω, _, _, A, hA, e⟩ := h
  classical
  refine ⟨Ω, inferInstance, inferInstance, fun ω p => A ω (p.1, fun a b => pad (p.2 a b)), fun ω => ?_, fun d x => ?_⟩
  · have pads : LocalCirc (fun (p : D × (c.X → F2 → K)) a b => pad (p.2 a b)) t :=
      .pi fun a => .pi fun b => ht.comp_proj (by fun_prop)
    refine ((hA ω).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk pads.hasCirc)).mono (le_of_eq ?_)
    simp only [len_fun, ZMod.card]
    ring
  · have close := c.idle hpad (Φ := fun T => T) (.pi fun a => .pi fun b => .entry a b) (g d x) x
    have test := close.prob (unif Ω) (D := fun ω T => if A ω (d, T) = τ x then 1 else 0) fun ω =>
      ((hasCirc_eq_const (τ x)).comp ((hA ω).comp_proj (by fun_prop))).mono (by omega)
    have := e d x
    simp only [ne_eq, Law.pr_not, unif_prod, Law.pr_bind, Law.pr_map, pr_law, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not] at this test ⊢
    linarith [(abs_le.1 test).1]

/-- Running solvers for several values in parallel finds all these values. -/
theorem pi {ι : Type} [Fintype ι] {g : D → (c.X → F2) → c.X → P} {τ : (c.X → F2) → ι → O}
    (h : ∀ i, c.Finds g (τ · i) S η) : c.Finds g τ (Fintype.card ι * S) (Fintype.card ι * η) := by
  choose Ω _ _ A hA e using h
  refine ⟨∀ i, Ω i, inferInstance, inferInstance, fun ω p i => A i (ω i) p, fun ω => .pi_const fun i => hA i _,
    fun d x => ?_⟩
  simp only [ne_eq, funext_iff, not_forall]
  refine Law.pr_exists_le_card_mul_const _ fun i => ?_
  have := e i d x
  rwa [← law_pair_unif (law_apply i) fun _ => law_id] at this

/-- Run the solvers independently on the slices of the entries and take the majority of their answers. -/
theorem majority {b : ℕ} {g : D → (c.X → F2) → c.X → Fin (2 ^ b - 1) → P} {τ : (c.X → F2) → F2} (h0 : 0 ≤ η)
    (h : ∀ r, c.Finds (fun d x a => g d x a r) τ S (1 / 2 - η)) :
    c.Finds g τ (2 ^ b * (S + (b + 2) ^ 2)) ((1 - η ^ 2) ^ (2 ^ b - 1)) := by
  choose Ω _ _ A hA e using h
  refine ⟨∀ r, Ω r, inferInstance, inferInstance,
    fun ω p => Pke.majority fun r => A r (ω r) (p.1, fun a v => p.2 a v r), fun ω => ?_, fun d x => ?_⟩
  · refine ((hasCirc_majority b).comp (HasCirc.pi_const fun r => (hA r (ω r)).comp_proj (by fun_prop))).mono ?_
    rw [Fintype.card_fin, mul_add, add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right S (Nat.sub_le _ 1)) _
  · let split : (∀ r, Ω r) × (c.X → F2 → Fin (2 ^ b - 1) → P) ≃ ∀ r, Ω r × (c.X → F2 → P) :=
      ⟨fun p r => (p.1 r, fun a v => p.2 a v r), fun q => (fun r => (q r).1, fun a v r => (q r).2 a v),
        fun _ => rfl, fun _ => rfl⟩
    have := pr_majority_ne_le (c := τ x) h0
      (X := fun r (q : Ω r × (c.X → F2 → P)) => A r q.1 (d, c.plant (fun a => g d x a r) x q.2))
      fun r => by have := e r d x; simp only [ne_eq, Law.pr_not] at this; linarith
    rw [← law_bijective split.bijective, pr_law, Fintype.card_fin] at this
    convert this using 6 with p r
    classical
    exact congrArg (fun T => A r (p.1 r) (d, T)) (funext₂ fun a v => apply_ite (fun y : _ → P => y r) ..)

end Pke.Kdm.Coord.Finds
