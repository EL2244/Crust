import QuantumOracleQueries.Background.AlmostAllOracles
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Classes.Randomized
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Efficient

/-!
# Putting a problem in PromiseBPP

It is enough to err with probability at most 4/9 on all long inputs. Repetition reduces the error, and the answers for the short
inputs are hardwired.

The shared library writes `A.InBP C` if fair coins followed by a test in the class `C` solve `A` with error 1/3. With `C = P`
that is `PromiseBPP`, and with `C = PWith {O}` it is `PromiseBPP` relative to `O`.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {A : Problem} {O : Lang} {C : Set Lang}

/-! ## Polynomial time with one oracle -/

open Classical in
/-- A test is in `P` relative to `O` if its outcome can be computed from the answers of `O`. -/
theorem pIn_oracle {p : α → Prop} : PIn e p (PWith {O}) ↔ OTime e (fun a => decide (p a)) fun _ => O.boolIndicator :=
  pIn_PWith.trans (by simp only [Set.mem_singleton_iff, exists_eq_left, boolIndicator_eq_decide])

theorem pIn_of_oTime {f : α → Bool} (h : OTime e f fun _ => O.boolIndicator) : PIn e (fun a => f a = true) (PWith {O}) :=
  pIn_oracle.2 (h.congr fun _ => by simp)

/-- An oracle machine can repeat a test and count how often it passes. -/
instance thresholds_oracle : Thresholds (PWith {O}) where
  atLeast {α e k θ r} hk hθ h := by
    classical
    refine (pIn_of_oTime ((OTime.map (f := fun a i => decide (r a i)) hk.finRange (pIn_oracle.1 h)).apply fun a results =>
      decide (θ a ≤ (Finset.univ.filter fun i : Fin (k a) => results.getD i.val false = true).card))).congr fun a => ?_
    simp [exists_card_le_iff]

/-- The definition of `PromiseBPPWith`, in the terms of the shared library. -/
theorem mem_promiseBPPWith : A ∈ PromiseBPPWith O ↔ A.InBP (PWith {O}) := by
  constructor
  · rintro ⟨V, c, hV, correct⟩
    exact ⟨fun x r => (x, r) ∈ V, c,
      pIn_PWith.2 ⟨O, rfl, (PolyTimeWith.oTime hV).pull (fun p : Σ _ : List Bool, List Bool => (p.1, p.2)) .self⟩, correct⟩
  · rintro ⟨test, c, h, correct⟩
    obtain ⟨_, rfl, time⟩ := pIn_PWith.1 h
    exact ⟨{p | test p.1 p.2}, c,
      (time.pull (e' := enc) (fun p : List Bool × List Bool => ⟨p.1, p.2⟩) .self).polyTimeWith, correct⟩

/-- The answers for the finitely many inputs of length below `N` can be hardwired. -/
theorem pIn_hardwire [Robust C] {test : α → Prop} {x : α → List Bool} (h : PIn e test C) (hx : PTime e x) (N : ℕ) (L : Lang) :
    PIn e (fun a => if (x a).length < N then x a ∈ L else test a) C := by
  obtain ⟨table, mem⟩ : ∃ table : Finset (List Bool), ∀ w, w ∈ table ↔ w.length < N ∧ w ∈ L :=
    ⟨((List.finite_length_lt Bool N).inter_of_left L).toFinset, by simp⟩
  refine (Robust.cases (c := fun a => (x a).length < N) (by ptime) (PDec.mem hx (.const table)).pIn h).congr fun a => ?_
  by_cases short : (x a).length < N <;> simp [mem, short]

/-! ## Acceptance probabilities -/

/-- An algorithm that accepts `x` with probability `p` errs on that input with probability at most `error`. -/
def ErrsAtMost (A : Problem) (error : ℝ) (x : List Bool) (p : ℝ) : Prop := (x ∈ A.yes → 1 - error ≤ p) ∧ (x ∈ A.no → p ≤ error)

/-- A machine that tosses polynomially many coins and then runs a test in `C` accepts `x` with probability `p x`. -/
def AcceptsWithCoins (C : Set Lang) (p : List Bool → ℝ) : Prop :=
  ∃ (coins : List Bool → ℕ) (test : List Bool → List Bool → Prop), PTime enc coins ∧
    PIn (ext enc fun _ : List Bool => List Bool) (fun q => test q.1 q.2) C ∧ ∀ x, p x = coinProb (coins x) (test x)

/-- Coins may be taken from `𝔽₂`, as the samplers of the shared library take them. -/
theorem coinProb_eq_pr_str (m : ℕ) (F : List Bool → Prop) :
    coinProb m F = (unif (Str m)).pr fun r => F (List.ofFn fun i => F2.toBool (r i)) :=
  (coinProb_eq_pr m F).trans <| .symm <| pr_unif_equiv (Ω' := Str m)
    ⟨fun r i => F2.toBool (r i), fun r i => F2.ofBool (r i), fun _ => by simp, fun _ => by simp⟩ fun r => F (List.ofFn r)

namespace AcceptsWithCoins

protected theorem congr {p p' : List Bool → ℝ} (h : AcceptsWithCoins C p) (eq : ∀ x, p' x = p x) : AcceptsWithCoins C p' :=
  funext eq ▸ h

/-- The coins can be used to draw from any samplable distribution. -/
theorem of_sample {Ω : List Bool → Type} [∀ x, Coded (Ω x)] {μ : ∀ x, Law (Ω x)} {test : ∀ x, Ω x → Prop} (hμ : PSample enc μ)
    (h : PIn (ext enc Ω) (fun q => test q.1 q.2) C) : AcceptsWithCoins C fun x => (μ x).pr (test x) := by
  obtain ⟨coins, draw, hcoins, hdraw, drawn⟩ := hμ
  refine ⟨coins, fun x r => test x (draw x fun i => F2.ofBool (r.getD i.val false)), hcoins,
    h⟪fun q => ⟨q.1, draw q.1 fun i => F2.ofBool (q.2.getD i.val false)⟩⟫, fun x => ?_⟩
  simp [drawn, coinProb_eq_pr_str]

/-- **Error 4/9 on all long inputs is enough.** -/
theorem inBP [Robust C] [Thresholds C] {p : List Bool → ℝ} (h : AcceptsWithCoins C p) (N : ℕ)
    (correct : ∀ x, N ≤ x.length → ErrsAtMost A (4 / 9) x (p x)) : A.InBP C := by
  obtain ⟨coins, test, hcoins, htest, accepts⟩ := h
  have hardwired (x : List Bool) :
      ErrsAtMost A (4 / 9) x (coinProb (coins x) fun r => if x.length < N then x ∈ A.yes else test x r) := by
    by_cases short : x.length < N <;> simp only [short, ite_true, ite_false]
    · exact ⟨fun yes => by rw [coinProb_eq_one fun _ => yes]; norm_num,
        fun no => by rw [coinProb_eq_zero fun _ yes => A.disjoint x yes no]; norm_num⟩
    · exact accepts x ▸ correct x (not_lt.1 short)
  exact .of_gap (fun x r => if x.length < N then x ∈ A.yes else test x r) (pIn_hardwire htest (by ptime) N A.yes) hcoins
    (.const 9) (.const 4) (fun _ => by norm_num) (fun x yes => le_trans (by norm_num) ((hardwired x).1 yes))
    fun x no => ((hardwired x).2 no).trans (by norm_num)

end AcceptsWithCoins
end QuantumOracleQueries
