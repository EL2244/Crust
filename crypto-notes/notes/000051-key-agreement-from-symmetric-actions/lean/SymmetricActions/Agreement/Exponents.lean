import SymmetricActions.Agreement.Sampling
import Shared.Cryptography.Efficient
import SymmetricActions.Growth

/-! # The trade-off between hardness and security

All sizes are written as powers of 2. An eavesdropper of size `2 ^ σ` with advantage `2 ^ (-τ)` gives a solver of size
`2 ^ (σ + 2 τ + 5 b)` if the object is a common input, and of size `2 ^ (σ + 3 τ + 5 b)` if it is sampled. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter Complexity Cryptography

variable {A : Action} {Q : QuantumModel} {n : ℕ} {S S' p p' ε ε' : ℝ}

theorem WeaklyOneWay.mono {μ : Law (A.Object n)} (h : WeaklyOneWay Q μ S p) (size : S' ≤ S) (fails : p' ≤ p) :
    WeaklyOneWay Q μ S' p' := fun solver computes => (h solver (computes.mono size)).trans (sub_le_sub_left fails 1)

theorem Parties.Secure.mono {X M : Type} [Bits X] [Bits M] {P : Parties X M} {x : X} (h : P.Secure Q x S ε) (size : S' ≤ S)
    (le : ε ≤ ε') : P.Secure Q x S' ε' := fun eve computes => (h eve (computes.mono size)).trans_le le

/-- On a hard object, there is no attack, so there is a key. -/
theorem KeyOrAttack.secure {M : Type} [Bits M] {P : Parties (A.Object n) M} {x : A.Object n} {β σ τ H : ℝ}
    (h : KeyOrAttack Q P (2 ^ β)) (hard : Hard Q x (2 ^ H)) (two : 2 ≤ n) (range : 0 ≤ σ ∧ 0 ≤ τ ∧ τ ≤ n ∧ β + σ + 2 * τ ≤ H) :
    P.Secure Q x (2 ^ σ) (2 ^ (-τ)) := fun eve computes => by
  by_contra! large
  obtain ⟨solver, size, solves⟩ := h.2 eve _ (2 ^ (-τ)) (Real.one_le_rpow one_le_two range.1)
    (two_rpow_neg_nat n ▸ two_rpow_le (neg_le_neg range.2.2.1))
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 range.2.1)) computes
  exact hard ⟨solver, size.mono (((add_zero _).trans (two_rpow_div ..)).trans_le (two_rpow_le (by exact_mod_cast range.2.2.2))),
    fun g => (two_thirds_le two).trans (solves x large g)⟩

variable {d : ℕ → ℕ} {b : ℕ → ℝ}

/-- The parties on bit strings, with the object as common input. -/
theorem Ample.exists_common (ample : Ample b) (slack : PTime enc d) (hd : ∀ n, d n ≤ Nat.sqrt n) (hA : A.IsEfficient)
    {P : ∀ n, BlackBoxParties n} (time : BlackBoxParties.RunIn (fun n => n ^ d n) P) :
    ∃ (m : ℕ → ℕ) (P' : ∀ n, Parties (A.Object n) (Str (m n))), Parties.RunIn (fun n => n ^ d n) P' ∧
      ∀ᶠ n in atTop, ∀ x, ((P' n).on x).error = (((P n).acting _).on x).error ∧
        ∀ Q (σ ε : ℝ), 0 ≤ σ → ((P n).acting _).Secure Q x (2 ^ (σ + b n)) ε → (P' n).Secure Q x (2 ^ σ) ε := by
  have hn : PTime (clock d) fun n => n := PTree.self.fst
  have format := time.format.ptime hn (PTime.pbound (PTree.self (e := clock d)).snd)
  -- A circuit may know the length of the objects, even if no machine can compute it.
  let advised (n : ℕ) : Tree := .node (clock d n) (enc (A.length n))
  have base : PTree advised (clock d) := PTree.self.fst
  have objects : PSpace advised A.Object := pspace_object (n := id) PTree.self.snd
  replace format := format.pull id base
  obtain ⟨m, s, P', hm, hs, timed, same⟩ := (time.timed hA).exists_strings base
    ((PBound.size.add (hA.pbound_length hn).size_enc_nat).add (.const 1)) objects
    ((PSpace.cube format.snd.snd.fst).prod (.arrow (.fin format.snd.snd.snd) objects))
  refine ⟨m, P', timed.runIn slack hm, (ample.pbound_le hd ((PBound.const 1).add hs)).mono fun n le x =>
    ⟨(same n x).1, fun Q σ ε nonneg secure => (same n x).2 Q _ ε (secure.mono ?_ le_rfl)⟩⟩
  have one := Real.one_le_rpow one_le_two nonneg
  rw [Real.rpow_add two_pos]
  push_cast at le
  linarith [mul_le_mul_of_nonneg_left le (zero_le_one.trans one), mul_le_mul_of_nonneg_right one (s n).cast_nonneg]

/-- The parties without a common input, for an action on which circuits fail with probability `1 / q n`. -/
theorem Ample.exists_sampled (ample : Ample b) (slack : PTime enc d) (hd : ∀ n, d n ≤ Nat.sqrt n) (hA : A.IsEfficient)
    {P : ∀ n, BlackBoxParties n} (time : BlackBoxParties.RunIn (fun n => n ^ d n) P) {μ : ∀ n, Law (A.Object n)} (hμ : Samplable μ)
    {q : ℕ → ℕ} (hq : PTime (clock d) q) (pos : ∀ n, 0 < q n) :
    ∃ (m : ℕ → ℕ) (P' : ∀ n, Parties Unit (Str (m n))), Parties.RunIn (fun n => n ^ d n) P' ∧
      ∀ᶠ n : ℕ in atTop, ∀ Q, KeyOrAttack Q ((P n).acting (A.Object n)) (2 ^ (4 * b n)) → 0 ≤ b n ∧ b n ≤ n / 2 →
        ((P' n).on ()).error ≤ 2 ^ (-(n / 2) : ℝ) ∧ ∀ σ τ H : ℝ, 0 ≤ σ ∧ 0 ≤ τ ∧ τ ≤ n / 2 ∧ 5 * b n + σ + 3 * τ ≤ H →
          WeaklyOneWay Q (μ n) (2 ^ H) (1 / q n) → (P' n).Secure Q () (2 ^ σ) (2 ^ (-τ)) := by
  have hn : PTime (clock d) fun n => n := PTree.self.fst
  have format := time.format.ptime hn (PTime.pbound (PTree.self (e := clock d)).snd)
  have sample : PSample (clock d) μ := hμ.call hn
  obtain ⟨x, hx, -⟩ := sample.exists_ptime
  have objects : PSpace (clock d) A.Object := pspace_object (n := id) (.of_listed_fin (PTime.listed (f := fun n => (x n).1) hx))
  obtain ⟨m, s, P', hm, hs, timed, h⟩ := (time.timed hA).exists_sampled hA hn
    ((PSpace.cube format.snd.snd.fst).prod (.arrow (.fin format.snd.snd.snd) objects)) sample objects hq
  refine ⟨m, P', timed.runIn slack hm, ?_⟩
  filter_upwards [ample.pbound_le hd hs, ample.pbound_le hd ((PBound.const 4).mul hq.pbound), eventually_ge_atTop 2]
    with n loss often two Q attack ⟨nonneg, half⟩
  have two : (2 : ℝ) ≤ n := by exact_mod_cast two
  obtain ⟨error, secure⟩ := h n Q _ attack
  refine ⟨error.trans ((mul_le_mul_of_nonneg_right loss (by positivity)).trans ?_), fun σ τ H ⟨hσ, hτ, small, total⟩ oneWay => ?_⟩
  · rw [← two_rpow_neg_nat, ← Real.rpow_add two_pos]
    exact two_rpow_le (by linarith)
  refine secure _ _ ⟨pos n, ?_⟩ (Real.one_le_rpow one_le_two (by linarith)) (Real.one_le_rpow one_le_two hσ)
    ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hτ)⟩
    (oneWay.mono ((mul_le_mul_of_nonneg_right loss (by positivity)).trans ?_) le_rfl)
  · exact_mod_cast (often.trans (two_rpow_le (show b n ≤ n by linarith))).trans_eq (Real.rpow_natCast 2 n)
  · rw [← two_rpow_neg_nat]
    exact (two_rpow_le (show _ ≤ -τ - 1 by linarith)).trans_eq (by rw [Real.rpow_sub two_pos, Real.rpow_one])
  · rw [two_rpow_div, ← Real.rpow_add two_pos]
    exact two_rpow_le (by push_cast; linarith)

/-- Parties may be run at a smaller length `ν N`, at which their time is polynomial in `N`. -/
theorem Parties.RunIn.comp {T m ν : ℕ → ℕ} {P : ∀ n, Parties Unit (Str (m n))} (h : RunIn T P) (hν : PTime enc ν)
    (small : PBound enc fun N => T (ν N)) : RunInPolyTime fun N => P (ν N) := by
  have first : PTime enc fun p : Σ N, Unit × Str (P (ν N)).coins × List (Str (m (ν N))) => p.1 := PTime.self.sigmaFst
  have input : PTime enc fun p : Σ N, Unit × Str (P (ν N)).coins × List (Str (m (ν N))) =>
    (⟨ν p.1, p.2⟩ : Σ n, Unit × Str (P n).coins × List (Str (m n))) := PTree.node (hν.pull Sigma.fst first :) PTree.self.snd
  exact ⟨(h.format.ptime hν small).polyTime.polyTimeIn _, (h.moves.ptime input (small.pull Sigma.fst first :)).polyTime.polyTimeIn _⟩

end SymmetricActions
