import EKEM.ChosenCiphertexts.Aborts
import EKEM.ChosenCiphertexts.Games
import EKEM.ChosenCiphertexts.Test
import EKEM.Hashing.Expand

/-! # The probability that the test accepts

We put the test's random choices in the order in which the analysis needs them. First come those that make the other
keys and the hash function, then the four codes, and last the messages and challenges. -/

noncomputable section
namespace EKEM

/-- The choices that come before the four codes. -/
structure Setup (U : ℕ) where
  seed : Fin U → List Bool
  mask : Fin U → Mask n
  oracle : Hash
  pattern : ℕ → Bool

def randomSetup (U : ℕ) : Law (Setup U) :=
  ((randomString 512).iid (Fin U)).bind fun seed => (unif _).bind fun mask => (randomOracle maxQuery).bind fun H =>
    randomValue.map fun pattern => ⟨seed, mask, H, pattern⟩

variable {A : Program Query} {U T Q m : ℕ}

namespace Setup
variable (σ : Setup U) (i : Fin U)

def hash (M : FirstCode) : Hash := Function.update σ.oracle (header 9 (σ.seed i)) (plant M σ.pattern)

def keys (M : FirstCode) (key : Source) : Option (Fin U → Source) :=
  allSome fun j => if j = i then some key else honestSource (σ.hash i M) (σ.seed j) (σ.mask j)

variable (A T m) in
/-- The probability that the test accepts, once it has embedded `e`, if its halves have the law `μ`. -/
def acceptance (μ : Law (Finset (Fin n))) (e : Embedded) : ℝ :=
  (σ.keys i e.first e.source).elim 0 fun keys => interrupted A T m i (simulations μ keys (σ.hash i e.first))

theorem acceptance_mem (asks : A.CostsAtMost queries Q) (μ e) : σ.acceptance A T m i μ e ∈ Set.Icc (0 : ℝ) 1 :=
  elim_mem_unit _ fun _ => interrupted_mem asks ..

theorem keys_eq (M : FirstCode) (key key' : Source) :
    σ.keys i M key' = (σ.keys i M key).map fun keys j => if j = i then key' else keys j := by
  rw [keys, keys, ← allSome_map fun j k => if j = i then key' else k]
  exact congrArg _ (funext fun j => by split_ifs <;> simp)

theorem keys_self {σ : Setup U} {i M key keys} (h : σ.keys i M key = some keys) : keys i = key := by
  simpa using (allSome_eq_some.1 h i).symm

end Setup

theorem pr_test (hU : U ≤ 2 ^ 32) (asks : A.CostsAtMost queries Q) (i : Fin U) (ν : Law Square) :
    (ν.bind (test A T m i)).pr (· = true) =
      (randomSetup U).ex fun σ => ν.ex fun X => (embed (σ.seed i) X).elim 0 (σ.acceptance A T m i sortedHalf) := by
  have toss {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) : (coin p).pr (· = true) = p := by
    simp [Law.pr, coin, Law.ex_ofFinset, h.1, h.2]
  have mem (a : Advice U) (o : Option Embedded) :
      o.elim 0 (fun e => a.acceptance A T m i e.first e.source) ∈ Set.Icc (0 : ℝ) 1 :=
    elim_mem_unit _ fun _ => ex_mem_unit _ fun _ => ex_mem_unit _ fun _ => ex_mem_unit _ fun _ =>
      elim_mem_unit _ fun S => interrupted_mem asks i (.pure S)
  simp only [test, Law.pr_bind, toss (mem ..)]
  rw [Law.ex_comm (randomSetup U)]
  refine Law.ex_congr _ fun X => ?_
  simp only [randomAdvice, randomSetup, randomValue, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun seed => Law.ex_congr _ fun mask => ?_
  cases embed (seed i) X with
  | none => simp only [Option.elim_none, Law.ex_const]
  | some e =>
    rw [Law.ex_comm (unif _), Law.ex_comm (randomOracle _)]
    refine Law.ex_congr _ fun x => (Law.ex_comm ..).trans (Law.ex_congr _ fun H => ?_)
    simp only [Advice.simulation, Option.elim_map, Function.comp_def, ex_option_elim, Option.elim_some,
      Setup.acceptance, interrupted, ← ex_simulate hU]
    rfl

end EKEM
