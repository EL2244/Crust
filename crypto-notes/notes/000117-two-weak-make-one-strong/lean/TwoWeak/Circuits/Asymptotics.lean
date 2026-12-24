import TwoWeak.Background.Negligible
import TwoWeak.Circuits.Parallel
import TwoWeak.Circuits.Wiring
import Shared.Cryptography.Efficient
import Shared.Quantum.Circuits.Uniform

/-!
# From the asymptotic definitions to the concrete ones

At each large security parameter, a family that is pseudorandom against non-uniform distinguishers meets the hypotheses of the
concrete theorems: it resists all circuits of a given polynomial size, and its members have small circuits.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Filter Shared Shared.Quantum
variable {Name : Type} {G : ℕ → Type} {F : Family G} {A : ∀ κ, Access Name (G κ)} {ε : ℕ → ℝ} {s Q k : ℕ → ℕ}

/-- The bound holds for all circuits at once, since a non-uniform distinguisher may use the worst one at each length. -/
theorem Family.IsPseudorandom.eventually_pseudorandom [Coded Name] (h : F.IsPseudorandom A .nonUniform ε) (hs : PolyBounded s)
    (hQ : PolyBounded Q) (hk : PolyBounded k) (pos : ∀ κ, 0 < k κ) :
    ∀ᶠ κ in atTop, (A κ).Pseudorandom (s κ) (Q κ) (ε κ + 1 / k κ) (law (F.member κ)) := by
  have worst (κ : ℕ) : ∃ p, (A κ).IsTest (s κ + Q κ + 1) (s κ + Q κ + 1) p ∧
      ((A κ).advantage (law (F.member κ)) p ≤ ε κ + 1 / k κ →
        (A κ).Pseudorandom (s κ) (Q κ) (ε κ + 1 / k κ) (law (F.member κ))) := by
    by_contra none
    refine none ⟨_, Access.isTest_zero (Nat.succ_pos _), fun _ p test => ?_⟩
    by_contra large
    exact none ⟨p, test.mono (by omega) (by omega), fun small => (large small).elim⟩
  choose p test suffice using worst
  exact (atMostUpToNegligible_iff.1 (h.secure p ⟨_, (hs.add hQ).succ, test⟩) k hk pos).mono suffice

/-- A written circuit of standard gates is a circuit of two-qubit gates. -/
theorem Access.Realizes.of_code {G : Type} {A : Access Name G} {a b s : ℕ} {δ δ' : ℝ} {code : List (ℕ × List ℕ)}
    {U : Op (Block a)} (close : ImplementsWithin δ' (codeOp numberedGate (a + b) code) U) (unitary : IsUnitary U)
    (size : 19 * code.length + b < s) (small : δ' ≤ |δ|) : A.Realizes δ (fun _ => U) s 0 := by
  have gates (code : List (ℕ × List ℕ)) : IsProductOf standardGates (codeOp numberedGate (a + b) code) code.length := by
    induction code with
    | nil => exact .one
    | cons step code ih =>
      refine ih.mul ?_
      rcases gateAt_cases (a + b) (numberedGate step.1) step.2 with same | ⟨w, same⟩ <;> rw [same]
      exacts [.one, .gate (numberedGate_mem _) w]
  obtain ⟨C, length, same⟩ := ((gates code).translate expresses_standardGates_gatesOn_two).relabel finSumFinEquiv.symm.toEmbedding
  rw [← onWires_symm_onWires finSumFinEquiv.symm (codeOp _ _ code), ← same] at close
  exact .of_approximates C (by rw [Fintype.card_fin]; omega) unitary
    ((implementsWithin_iff.1 close).mono (small.trans (le_mul_of_one_le_left (abs_nonneg δ) (Nat.one_le_cast.2 (by omega)))))

/-- One polynomial bounds the length of the circuit for every key. -/
theorem exists_forall_length_le {code : ∀ κ, F.Key κ → List (ℕ × List ℕ)} (keys : Samplable fun κ => unif (F.Key κ))
    (written : Efficient code) : ∃ c, PolyBounded c ∧ ∀ κ K, (code κ K).length ≤ c κ := by
  obtain ⟨coins, draw, few, drawn, uniform⟩ := keys
  have length : PTime (ext enc fun κ => Str (coins κ)) fun r => (code r.1 (draw r.1 r.2)).length := by
    ptime [written.call, drawn.call]
  obtain ⟨c, poly, le⟩ := length.pbound.exists_forall_le (by have := few.ptime; ptime)
  refine ⟨c, polyBounded_of_pbound poly, fun κ K => ?_⟩
  obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 (show K ∈ (law (draw κ)).support by simp [← uniform κ])
  exact le ⟨κ, r⟩

/-- The members of an efficient family have circuits of one polynomial size, with one negligible error. -/
theorem Family.IsEfficient.exists_isWord [Finite Name] [∀ κ, Group (G κ)] (h : F.IsEfficient A)
    (unitary : ∀ κ, (A κ).HasUnitaryOracles) (arity : ∀ a, PolyBounded fun κ => (A κ).arity a) :
    ∃ c δ, PolyBounded c ∧ Negligible δ ∧ ∀ κ, ∀ g ∈ (law (F.member κ)).support, (A κ).IsWord (δ κ) (c κ) g := by
  have := Fintype.ofFinite Name
  choose ancillas code η few written small close using h.circuits
  choose length poly short using fun a => exists_forall_length_le h.keys (written a)
  let size (a : Name) (κ : ℕ) := (A κ).arity a + (19 * length a κ + ancillas a κ)
  have bounded : PolyBounded (∑ a, size a) := Finset.sum_induction _ _ (fun _ _ => .add) (.const 0) fun a _ =>
    (arity a).add (((PolyBounded.const 19).mul (poly a)).add (polyBounded_of_pbound (few a).ptime.pbound))
  have negligible : Negligible (∑ a, |η a|) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun a _ =>
    Asymptotics.SuperpolynomialDecay.trans_abs_le (small a) fun _ => (abs_abs _).le
  refine ⟨_, _, bounded.succ, negligible, fun κ g mem => ?_⟩
  obtain ⟨K, -, rfl⟩ := Law.mem_support_map.1 mem
  have large (a : Name) : (A κ).arity a + (19 * length a κ + ancillas a κ) ≤ (∑ a, size a) κ :=
    Finset.single_le_sum (f := size) (fun _ _ _ => Nat.zero_le _) (Finset.mem_univ a) κ
  have error (a : Name) : |η a κ| ≤ (∑ a, |η a|) κ := Finset.single_le_sum (fun a _ => abs_nonneg (η a)) (Finset.mem_univ a) κ
  exact .member (Nat.succ_pos _) (fun a => by have := large a; omega) fun a =>
    .of_code (close a κ K) (unitary κ _ _) (by have := large a; have := short a κ K; omega)
      (((le_abs_self _).trans (error a)).trans (le_abs_self _))

/-- Run two distinguishers, and accept if both do. -/
theorem IsEfficientTest.mul_nonUniform [Coded Name] {p p' : ∀ κ, G κ → ℝ} (unitary : ∀ κ, (A κ).HasUnitaryOracles)
    (h : IsEfficientTest A .nonUniform p) (h' : IsEfficientTest A .nonUniform p') :
    IsEfficientTest A .nonUniform fun κ g => p κ g * p' κ g := by
  obtain ⟨s, poly, test⟩ := h
  obtain ⟨s', poly', test'⟩ := h'
  refine ⟨fun κ => 2 * (s κ + s' κ) + 326, by fun_prop, fun κ => ?_⟩
  have both : ∀ b, (A κ).IsTest (s κ + s' κ) (s κ + s' κ) (bif b then p κ else p' κ)
    | true => (test κ).mono (by omega) (by omega)
    | false => (test' κ).mono (by omega) (by omega)
  refine ((Access.IsTest.combine both (unitary κ) (HasCirc.decideForall (s := 0) fun b => (IsProj.apply b).hasCirc)).mono
    (by simp) (by simp)).congr fun g => ?_
  simp only [decide_eq_true_eq]
  rw [Law.pr_pi_forall _ fun _ => (· = true)]
  simp only [fun b => pr_coin ((both b).mem_Icc (unitary κ) g).1 ((both b).mem_Icc (unitary κ) g).2]
  simp

end TwoWeak
