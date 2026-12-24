import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem
import Foundations.Bridge.Oracle
import Foundations.Circuit.Select
import Foundations.Prob.Tree

/-! # Reductions between hint problems

Lemma 12.43(a) to (c). One generalized hint problem reduces to another if a probabilistic circuit turns each instance of
the first into something that looks like a random instance of the second with the same answer (`Solved.of_reduction`).
Truncating the labels and renaming the hidden bits are special cases.

The hint problem itself (Definition 12.42) is the generalized hint problem whose parameter describes the circuit for the
labels (`Solved.hintSolved`). -/

open scoped Classical

noncomputable section

/-! ## Reductions -/

namespace Pke.Keys
variable {R R' I I' P P' : Type} [Bits R] [Bits R'] [Finite I] [Finite I'] [Bits P] [Finite P] [Nonempty P] [Bits P']
  [Finite P'] [Nonempty P'] {φ : R × (I → F2) → I → P} {φ' : R' × (I' → F2) → I' → P'} {v₀ : I} {v₀' : I'}
  {Z Z' T s : ℕ} {η η' ε : ℝ}

/-- **Lemma 12.43(a).** The size can be increased and the advantage decreased. -/
theorem Solved.mono (h : Solved φ v₀ Z η) (hZ : Z ≤ Z') (hη : η' ≤ η) : Solved φ v₀ Z' η' :=
  let ⟨Ω, _, _, A, hA, solves⟩ := h
  ⟨Ω, inferInstance, inferInstance, A, fun ω => (hA ω).mono hZ, fun ρ c => (add_le_add le_rfl hη).trans (solves ρ c)⟩

/-- **Lemma 12.43(b).** The reduction M has size T and coins Ω. On the instance of φ at (ρ, c), its output looks like
the instance of φ' at a random pair `y ξ` with the same answer, up to advantage ε. Running M before a solver for φ'
therefore solves φ. -/
theorem Solved.of_reduction (h : Solved φ' v₀' Z η) (hZ : Z ≤ s)
    {Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ]
    {M : Ω → R × (I → F2 → P) → R' × (I' → F2 → P')} (hM : ∀ ω, HasCirc (M ω) T)
    (close : ∀ ρ c, ∃ y : Ξ → R' × (I' → F2), (∀ ξ, (y ξ).2 v₀' = c v₀) ∧
      (law fun p : Ω × (I → F2 → P) => M p.1 (ρ, plant₂ (φ (ρ, c)) c p.2)) ≈[s, ε]
        law fun p : Ξ × (I' → F2 → P') => ((y p.1).1, plant₂ (φ' (y p.1)) (y p.1).2 p.2)) :
    Solved φ v₀ (Z + T) (η - ε) := by
  obtain ⟨Coins, _, _, A, hA, solves⟩ := h
  refine ⟨Coins × Ω, inferInstance, inferInstance, fun ω p => A ω.1 (M ω.2 p), fun ω => (hA _).comp (hM _),
    fun ρ c => ?_⟩
  obtain ⟨y, answer, close⟩ := close ρ c
  -- The solver succeeds on the random instance, and cannot tell it from the output of the reduction.
  have succeeds := solves_random_instance solves y answer
  have same := (unif Coins).abs_ex_sub_le_const fun ω => close.accept ((hA ω).mono hZ) (c v₀)
  simp only [pr_law, pr_unif_prod, ex_unif_pair] at succeeds same ⊢
  linarith [(abs_le.1 same).1]

/-- Truncation, from Lemma 12.43(c). A solver that needs only a part π of each label also solves the problem with the
whole labels, provided that this part of a uniform label is uniform. -/
theorem Solved.of_cut {π : P → P'} (hπ : IsProj π) (hu : law π = unif P') (h : Solved (fun p v => π (φ p v)) v₀ Z η) :
    Solved φ v₀ Z η := by
  -- The reduction has no coins and no gates, and its output is exactly the instance at the same (ρ, c).
  refine (h.of_reduction (Ω := Unit) (Ξ := Unit) (T := 0) (M := fun _ p => (p.1, fun v b => π (p.2 v b))) le_rfl
    (fun _ => IsProj.hasCirc (by fun_prop))
    fun ρ c => ⟨fun _ => (ρ, c), fun _ => rfl, .of_eq (law_prod_congr fun _ => ?_)⟩).mono le_rfl (sub_zero η).ge
  simp only [apply_plant₂ π]
  exact law_comp (law_pi_unif fun _ => law_pi_unif fun _ => hu) fun u => (ρ, plant₂ (fun v => π (φ (ρ, c) v)) c u)

/-- Renaming, from Lemma 12.43(c). A solver still works if the hidden bits are renamed by a bijection e and its
parameter is put together by r from constants and bits of the given one. -/
theorem Solved.of_rename {r : R → R'} (hr : IsProj r) (e : I' ≃ I) {φ' : R' × (I' → F2) → I' → P}
    (eq : ∀ ρ c v, φ' (r ρ, fun v => c (e v)) v = φ (ρ, c) (e v)) (h : Solved φ' v₀' Z η) : Solved φ (e v₀') Z η := by
  refine (h.of_reduction (Ω := Unit) (Ξ := Unit) (T := 0) (M := fun _ p => (r p.1, fun v => p.2 (e v))) le_rfl
    (fun _ => IsProj.hasCirc (by fun_prop))
    fun ρ c => ⟨fun _ => (r ρ, fun v => c (e v)), fun _ => rfl, .of_eq (law_prod_congr fun _ => ?_)⟩).mono le_rfl
    (sub_zero η).ge
  rw [← law_comp (law_restrict e.injective)]
  exact law_congr fun u => Prod.ext rfl (funext₂ fun v b => by simp only [plant₂, eq])

end Pke.Keys

/-! ## The hint problem as a generalized one -/

namespace Pke.Kdm

/-- The n² output bits of a circuit, split into n consecutive labels of n bits. -/
def blocks {n : ℕ} (y : Fin (n * n) → F2) : Fin n → Key n := fun a j => Notions.Bits.nth y (a * n + j)

/-- To solve the hint problem it is enough to give circuits that read a description and a matrix of labels, with coins
from any finite set. The definition `Notions.HintSolved` asks for one flat string as input and for numbered coins. -/
theorem hintSolved_of_circ {n s Z : ℕ} {Ω : Type} [Finite Ω] [Nonempty Ω]
    {S : Ω → Notions.Description n s (n * n) × (Fin n → F2 → Key n) → F2} (hS : ∀ ω, HasCirc (S ω) Z)
    (solves : ∀ g x, 1 / 2 + 1 / Z ≤
      (unif (Ω × _)).pr fun p => S p.1 (g, plant₂ (blocks (g.run x)) x p.2) = Notions.Bits.nth x 0) :
    Notions.HintSolved n s Z := by
  obtain ⟨r, ⟨coins⟩⟩ : ∃ r, Nonempty (Fin (r + 1) ≃ Ω) :=
    ⟨Nat.card Ω - 1, ⟨(finCongr (Nat.sub_add_cancel Nat.card_pos)).trans (Finite.equivFin Ω).symm⟩⟩
  let matrix : (Fin n × F2 × Fin n → F2) ≃ (Fin n → F2 → Key n) :=
    ⟨fun z a b j => z (a, b, j), fun Y p => Y p.1 p.2.1 p.2.2, fun _ => rfl, fun _ => rfl⟩
  refine ⟨r, fun ω y _ => S (coins ω) (fun i => y (.inl i), fun a b j => y (.inr (a, b, j))),
    fun ω => hasCircuit_unit_iff.2 ((hS _).comp_proj (by fun_prop)), fun g x => ?_⟩
  -- The two bijections turn one probability of success into the other.
  rw [← Rat.cast_le (K := ℝ), prob_eq]
  push_cast
  refine (solves g x).trans_eq ?_
  rw [← law_bijective (coins.bijective.prodMap matrix.bijective), pr_law]
  refine congrArg _ (funext fun p => congrArg (fun Y => S (coins p.1) (g, Y) = _) ?_)
  funext a b j
  exact apply_ite (fun k : Key n => k j) ..

end Pke.Kdm

namespace Pke.Keys

/-- **Definition 12.42.** The hint problem is the generalized hint problem of the first bit, where the parameter
describes a circuit and the selected labels are the blocks of its output. -/
theorem Solved.hintSolved {Z n s : ℕ} (hn : 0 < n)
    (h : Solved (fun p : Notions.Description n s (n * n) × V n => Kdm.blocks (p.1.run p.2)) ⟨0, hn⟩ Z (1 / Z)) :
    Notions.HintSolved n s Z :=
  let ⟨_, _, _, _, hA, solves⟩ := h
  Kdm.hintSolved_of_circ hA fun g x => Kdm.nth_eq x ⟨0, hn⟩ rfl ▸ solves g x

end Pke.Keys
