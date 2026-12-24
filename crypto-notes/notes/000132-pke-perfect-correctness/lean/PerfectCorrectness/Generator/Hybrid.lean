import PerfectCorrectness.Generator.Design
import PerfectCorrectness.Generator.HardCore
import Shared.Probability.Extractors.NisanWigderson

/-!
# The hybrid argument of Nisan and Wigderson

A seed has `n` rows. A *call* takes one bit from each row, adds a shift, and evaluates a function on the result. The calls
form a *design* if any two of them share few bits. Then the functions can be exchanged, one call at a time, for others that
look the same on a single input: once the rest of the seed is fixed, the other calls are small tables.

The test may see the seed, which is the observation of Kinne, van Melkebeek and Shaltiel.
-/

noncomputable section
namespace PerfectCorrectness.Generator
open Complexity Cryptography Finset NisanWigderson WeakDesign

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n b B S : ℕ} {γ : ℝ}

/-- The input of a call that reads the positions `c` of the seed `y` and adds the shift `σ`. -/
def query (c : Choice n b) (σ : Str n) (y : Seed n b) : Str n := fun r => y (r, c r) + σ r

/-- The seed, together with the results of all the calls. Each call has its own function. -/
def calls (D : ι → Choice n b) (σ : ι → Str n) (g : ι → Str n → F2) : Law (Seed n b × (ι → F2)) :=
  law fun y : Seed n b => (y, fun i => g i (query (D i) (σ i) y))

/-- As a function of the bits that one call reads, another call is a table on the bits that the two share. -/
theorem hasCirc_other_call (c c' : Choice n b) (σ : Str n) (g : Str n → F2) (y : Seed n b) :
    HasCirc (fun z => g (query c' σ (plant c y z))) (2 ^ #{r | c' r = c r} * (n + 2)) := by
  have table := HasCirc.table fun z : {r // c' r = c r} → F2 =>
    g fun r => (if h : c' r = c r then z ⟨r, h⟩ else y (r, c' r)) + σ r
  refine ((table.comp_proj (f := fun (z : Str n) r => z r.1) (by fun_prop)).congr fun z => rfl).mono ?_
  have few : #{r | c' r = c r} ≤ n := (card_le_univ _).trans (Fintype.card_fin n).le
  rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype]
  exact Nat.mul_le_mul_left _ (by simpa [Fintype.card_subtype] using few)

variable {D : ι → Choice n b} {μ ν : Law (Str n → F2)}

/-- The gates that it takes to simulate `M` calls. -/
def tablesSize (M B n : ℕ) : ℕ := M * (B * (n + 2)) + n

/-- One step of the hybrid argument: a challenge is planted as the input and the result of call `i`. -/
theorem IsDesign.exchange_one (design : IsDesign D B) (σ : ι → Str n)
    (h : graph μ ≈[S + tablesSize (Fintype.card ι) B n, γ] graph ν) (g : ι → Str n → F2) (i : ι) :
    (μ.bind fun f => calls D σ (Function.update g i f)) ≈[S, γ] ν.bind fun f => calls D σ (Function.update g i f) := by
  let simulate (y : Seed n b) (p : Str n × F2) : Seed n b × (ι → F2) :=
    (plant (D i) y p.1, fun j => if j = i then p.2 else g j (query (D j) (σ j) (plant (D i) y p.1)))
  have small (y : Seed n b) : HasCirc (simulate y) (0 + Fintype.card ι * (B * (n + 2))) := by
    refine .prodMk (IsProj.hasCirc (by unfold plant; fun_prop)) (.pi_const fun j => ?_)
    by_cases eq : j = i
    · simp only [ite_eq_left eq]
      exact IsProj.hasCirc (by fun_prop)
    · simp only [ite_eq_right eq]
      exact ((hasCirc_other_call (D i) (D j) (σ j) (g j) y).comp_proj (f := Prod.fst) (by fun_prop)).mono
        (Nat.mul_le_mul_right _ (design j i eq))
  have unshift : HasCirc (fun p : Str n × F2 => (p.1 + -σ i, p.2)) n :=
    ((HasCirc.add (s := 0) (t := 0) IsProj.id.fst.hasCirc (IsProj.const _).hasCirc).prodMk
      (IsProj.id.snd.hasCirc (s := 0))).mono (by simp)
  have faithful (μ : Law (Str n → F2)) : (μ.bind fun f => calls D σ (Function.update g i f)) =
      (unif (Seed n b)).bind fun y => (graph μ).map fun p => simulate y (p.1 + -σ i, p.2) := by
    refine Law.ext' fun φ => ?_
    simp only [graph, calls, Law.ex_bind, Law.ex_map, ex_law]
    rw [(unif (Seed n b)).ex_comm]
    refine Law.ex_congr _ fun f => (ex_plant (D i) _).trans (Law.ex_congr _ fun y => ?_)
    refine Eq.trans (Law.ex_congr _ fun z => ?_) (ex_unif_comp (law_add_right (σ i)) _)
    have own : query (D i) (σ i) (plant (D i) y z) = z + σ i := funext fun r => by simp [query, plant]
    simp only [add_neg_cancel_right, simulate]
    refine congrArg φ (Prod.ext rfl (funext fun j => ?_))
    rcases eq_or_ne j i with rfl | ne <;> simp [*]
  rw [faithful, faithful]
  exact .bind _ fun y => h.map ((small y).comp unshift) (by simp [tablesSize])

/-- **Nisan and Wigderson.** Functions that look the same in one call look the same in all the calls of a design. -/
theorem IsDesign.exchange_all (design : IsDesign D B) (σ : ι → Str n)
    (h : graph μ ≈[S + tablesSize (Fintype.card ι) B n, γ] graph ν) :
    (μ.iid ι).bind (calls D σ) ≈[S, Fintype.card ι * γ] (ν.iid ι).bind (calls D σ) := by
  let hybrid (U : Finset ι) :=
    (μ.iid ι).bind fun g => (ν.iid ι).bind fun g' => calls D σ fun j => if j ∈ U then g j else g' j
  have step (i : ι) (U : Finset ι) (new : i ∉ U) : hybrid (insert i U) ≈[S, γ] hybrid U := by
    have exchanged := Indist.bind (μ.iid ι) fun g => Indist.bind (ν.iid ι) fun g' =>
      design.exchange_one σ h (fun j => if j ∈ U then g j else g' j) i
    convert exchanged using 1 <;> refine Law.ext' fun φ => ?_ <;> simp only [hybrid, Law.ex_bind]
    · refine (Law.ex_pi_update _ i _).trans (Law.ex_congr _ fun g => (Law.ex_comm ..).trans ?_)
      refine Law.ex_congr _ fun g' => Law.ex_congr _ fun f => congrArg (fun g => (calls D σ g).ex φ) (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | ne <;> simp [*]
    · refine Law.ex_congr _ fun g => (Law.ex_pi_update _ i _).trans ?_
      refine Law.ex_congr _ fun g' => Law.ex_congr _ fun f => congrArg (fun g => (calls D σ g).ex φ) (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | ne <;> simp [*]
  simpa [hybrid] using Indist.chain_insert (H := hybrid) (e := fun _ => γ) (fun _ => 0) (fun i U new _ => step i U new) univ

end PerfectCorrectness.Generator
