import PerfectCorrectness.Copies
import PerfectCorrectness.Obfuscation.ManyOutputs
import PerfectCorrectness.OneKey

/-!
# Obfuscation that never fails (Theorem 4.4(c))

The new program is the majority of many obfuscations of the circuit, whose coins all come from one key. The test for failure
now contains the circuit and an input, so the old obfuscator cannot be scaled down: we need `λ ≥ n`.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

/-- An obfuscator for circuits with one output, as two deterministic algorithms that run in polynomial time. -/
structure BitObfuscator where
  (coins programSize : ℕ → ℕ)
  obfuscate : ∀ l, Gates (Fin l) (Fin 1) l → Str (coins l) → Str (programSize l)
  eval : ∀ l, Str (programSize l) → Str l → Str 1
  ptime_lengths : PTime enc coins ∧ PTime enc programSize
  efficient_obfuscate : Efficient fun l => Function.uncurry (obfuscate l)
  efficient_eval : Efficient fun l => Function.uncurry (eval l)

/-- A circuit of any size, with the output 0. -/
def zeroCircuit (l : ℕ) : Gates (Fin l) (Fin 1) l :=
  ⟨fun _ _ _ => 0, fun g => .inl g, fun g => .inl g, fun _ => .inr (.inl 0)⟩

namespace BitObfuscator
variable (O : BitObfuscator)

/-- The paper's `B_{C,x}`, for `input = (C, x)`. There is no second party, so its string of coins is empty. -/
def Fails (l : ℕ) (input : Gates (Fin l) (Fin 1) l × Str l) (r : Str (O.coins l)) (_ : Str 0) : Prop :=
  O.eval l (O.obfuscate l input.1 r) input.2 ≠ input.1.run input.2

variable {κ : ℕ → ℕ} (c : SafeCoins (m' := fun _ => 0) κ O.Fails)

/-- The new obfuscator. -/
def byMajority (n : ℕ) : Obfuscator (κ n) (κ n) 1 (Fin (c.copies n) → Str (O.programSize (κ n))) where
  obf C := law fun k i => O.obfuscate (κ n) C (c.sender.coins n k i)
  eval programs x _ := majority fun i => O.eval (κ n) (programs i) x 0

theorem byMajority_efficient (hκ : PTime enc κ) : Obfuscator.IsEfficient (O.byMajority c) := by
  have hN := c.ptime_copies
  constructor <;> dsimp only [byMajority, majority] <;>
    efficient [c.sender.efficient.call, O.efficient_obfuscate.call₂, O.efficient_eval.call₂]

/-- For every circuit, every key and every input, the majority is right. -/
theorem byMajority_correct (n : ℕ) : (O.byMajority c n).Correct 0 := fun C =>
  le_of_eq <| (unif _).pr_eq_zero fun k => not_not.2 <| funext₂ fun x j =>
    c.majority_right (C, x) k k fun _ right => (congrFun (not_not.1 right) 0).trans (congrArg _ (Subsingleton.elim 0 j))

/-- The new obfuscator hides whatever one copy hides. -/
theorem byMajority_hides (hκ : PTime enc κ) (hides : Polynomially fun n S ε =>
      ∀ C C', C.run = C'.run → law (O.obfuscate (κ n) C) ≈[S, ε] law (O.obfuscate (κ n) C')) :
    Polynomially fun n => (O.byMajority c n).Hides := by
  obtain ⟨hm, hp⟩ := O.ptime_lengths
  have (l : ℕ) : Nonempty (Gates (Fin l) (Fin 1) l) := ⟨zeroCircuit l⟩
  have same (n C) : c.views n (fun r => O.obfuscate (κ n) C r.1) = (O.byMajority c n).obf C :=
    law_fst fun k i => O.obfuscate (κ n) C (c.sender.coins n k i)
  unfold Obfuscator.Hides
  simpa only [same] using c.views_hide (view := fun l C r => O.obfuscate l C r.1)
    (by efficient [O.efficient_obfuscate.call₂]) hκ hm (.const 0) (by ptime) (by ptime)
    (fun _ C C' => C.run = C'.run) (by simpa only [law_fst] using hides)

end BitObfuscator

/-- The given obfuscator, with its coins in view. -/
theorem FaultyObfuscationExists.exists_bitObfuscator (h : FaultyObfuscationExists) : ∃ O : BitObfuscator,
    (∀ᶠ l in atTop, ∀ input, ((unif (_ × _)).pr fun r => O.Fails l input r.1 r.2) ≤ 1 / 4) ∧
    Polynomially fun l S ε => ∀ C C', C.run = C'.run → law (O.obfuscate l C) ≈[S, ε] law (O.obfuscate l C') := by
  obtain ⟨p, O, hO, rare, hides⟩ := h
  obtain ⟨r, obfuscate, hr, hobfuscate, obf_eq⟩ := PSample.common (e := enc) (X := fun l => Gates (Fin l) (Fin 1) l)
    (Z := fun l _ => Str (p l)) (f := fun l => (O l).obf) (ppt_iff.1 hO.obf) (by ptime)
  have hp : PTime enc p := (hO.obf.call (x := zeroCircuit) .self (by unfold zeroCircuit; ptime)).length
  refine ⟨⟨r, p, obfuscate, fun l => (O l).eval, ⟨hr, hp⟩, by efficient, hO.eval⟩, rare.mono fun l rare (C, x) => ?_,
    by simp only [← obf_eq]; exact hides⟩
  simp only [obf_eq] at rare
  exact (pr_unif_fst fun ρ => (O l).eval (obfuscate l C ρ) x ≠ C.run x).trans_le (rare C x)

/-- **An exponentially hard function removes the errors of an obfuscator.** -/
theorem FaultyObfuscationExists.perfect (h : FaultyObfuscationExists) (owf : OneWayFunctionExists Polynomially)
    (hard : ∀ b, ∃ p : Parameters Polynomially b, ∀ n, n ≤ p.keyLength n) : PerfectObfuscationExists Polynomially := by
  obtain ⟨O, rare, hides⟩ := h.exists_bitObfuscator
  obtain ⟨hm, hp⟩ := O.ptime_lengths
  -- On each circuit and input, failures are rare and easy to recognize, so there are safe coins.
  obtain ⟨b, safe⟩ := (exists_safeCoins (m' := fun _ => 0) owf O.Fails hm (.const 0) (by ptime)
    (by unfold BitObfuscator.Fails; ptime [O.efficient_obfuscate.call₂, O.efficient_eval.call₂]) rare).exists
  obtain ⟨p, large⟩ := hard b
  obtain ⟨c⟩ := safe p
  have hκ := p.ptime_keyLength
  have hN := c.ptime_copies
  replace hp := hp.pull _ hκ
  exact perfectObfuscationExists_of_one_output hκ large (O.byMajority_efficient c hκ) (O.byMajority_correct c)
    (O.byMajority_hides c hκ (p.secure hides (by monotonic)))

end PerfectCorrectness
