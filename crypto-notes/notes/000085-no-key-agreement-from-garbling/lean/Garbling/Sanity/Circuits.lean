import Garbling.Corollaries.Definitions
import Shared.Cryptography.Ideal.Simulation

/-!
# Ordinary circuits form a language

The separations hold for every `Language`. This includes the paper's circuits: lists of Boolean gates and of gates for
the five algorithms, with any encoding in which a circuit has no more wires than its description has bits.
-/

noncomputable section
namespace Garbling.Sanity
open Cryptography Classical

/-- A gate, with the numbers of the wires that it reads. -/
inductive Gate
  | nand (a b : ℕ)
  | f (v : List ℕ)
  | lab (r i : List ℕ) (b : ℕ)
  | gb (ι : Shape) (r : Fin ι.κ → ℕ) (C : Fin ι.size → ℕ)
  | ev (ι : Shape) (pair : List ℕ)
  | sim (ι : Shape) (y : Fin ι.outputs → ℕ) (coins : List ℕ)

/-- A string, read as a number in binary. -/
def number (bits : List Bool) : ℕ := Nat.ofDigits 2 (bits.map Bool.toNat)

theorem log2_number_lt (bits : List Bool) : (number bits).log2 < max 1 bits.length := by
  have : number bits < 2 ^ bits.length := bits.length_map Bool.toNat ▸
    Nat.ofDigits_lt_base_pow_length one_lt_two (List.forall_mem_map.2 fun b _ => b.toNat_lt)
  by_cases zero : number bits = 0
  · rw [zero, Nat.log2_zero]; omega
  · have := (Nat.log2_lt zero).2 this; omega

/-- The bit that a gate computes, or the call that it makes, when the wires have the values `w`. -/
def Gate.act (w : ℕ → Bool) : Gate → Bool ⊕ Call
  | nand a b => .inl !(w a && w b)
  | f v => .inr (.f (v.map w))
  | lab r i b => .inr (.lab (r.map w) (number (i.map w)) (w b))
  | gb ι r C => .inr (.gb ι (w ∘ r) (w ∘ C))
  | ev ι pair => .inr (.ev ι (pair.map w))
  | sim ι y coins => .inr (.sim ι (w ∘ y) (coins.map w))

/-- The number of input and output wires of a gate. -/
def Gate.wires (ℓ : Lengths) : Gate → ℕ
  | nand _ _ => 3
  | f v => 2 * v.length
  | lab r i _ => r.length + max 1 i.length + 1 + ℓ.label r.length
  | gb ι _ _ => ι.κ + ι.size + ℓ.garbled ι
  | ev ι _ => ℓ.pair ι + ι.outputs
  | sim ι _ _ => ι.outputs + ℓ.coins ι + ℓ.pair ι

/-- The values of all the wires. Each gate appends its outputs to the list. -/
def evaluate (P : Call → List Bool) (gates : List Gate) (input : List Bool) : List Bool :=
  gates.foldl (fun w g => w ++ (g.act (w.getD · false)).elim ([·]) P) input

/-- The circuit as an algorithm that makes calls. -/
def algorithm : List Gate → List Bool → QueryAlg Call (List Bool) (List Bool)
  | [], w => .ret w
  | g :: gates, w => (g.act (w.getD · false)).elim (fun b => algorithm gates (w ++ [b]))
    (.ask · fun r => algorithm gates (w ++ r))

theorem run_algorithm (P : Call → List Bool) (gates : List Gate) (w : List Bool) :
    (algorithm gates w).run P = evaluate P gates w := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gates ih => cases g <;> exact ih _

theorem cost_algorithm (ℓ : Lengths) (gates : List Gate) (w : List Bool) :
    (algorithm gates w).CostsAtMost (Call.wires ℓ) (gates.map (Gate.wires ℓ)).sum := by
  induction gates generalizing w with
  | nil => trivial
  | cons g gates ih =>
    cases g with
    | nand a b => exact (ih _).mono (by simp)
    | lab r i b =>
      have index := log2_number_lt (i.map (w.getD · false))
      refine ⟨?_, fun _ => (ih _).mono ?_⟩ <;>
        simp only [Gate.wires, Call.wires, List.map_cons, List.sum_cons, List.length_map] at index ⊢ <;> omega
    | _ => simp [algorithm, Gate.act, Gate.wires, Call.wires, ih]

/-- Only a gate that evaluates asks for an evaluation. -/
theorem exists_ev_of_asked {P : Call → List Bool} {ι : Shape} {pair : List Bool} {gates : List Gate} {w : List Bool}
    (asked : .ev ι pair ∈ (algorithm gates w).asked P) : ∃ wires, .ev ι wires ∈ gates := by
  induction gates generalizing w with
  | nil => cases asked
  | cons g gates ih =>
    have later {w} (asked : .ev ι pair ∈ (algorithm gates w).asked P) : ∃ wires, .ev ι wires ∈ g :: gates :=
      (ih asked).imp fun _ => List.mem_cons_of_mem _
    cases g with
    | nand a b => exact later asked
    | ev ι' wires => exact (List.mem_cons.1 asked).elim (fun h => ⟨wires, (Call.ev.inj h).1 ▸ List.mem_cons_self⟩) later
    | _ => exact (List.mem_cons.1 asked).elim nofun later

/-- However strings are decoded into gates and output wires, there is a language in which they compute what these
circuits do. It is evaluation-free if no gate evaluates. -/
theorem circuits_form_a_language (ℓ : Lengths) (gates : ∀ ι : Shape, Word ι.size → List Gate)
    (output : ∀ ι : Shape, Word ι.size → Fin ι.outputs → ℕ)
    (small : ∀ ι C, ((gates ι C).map (Gate.wires ℓ)).sum ≤ ι.size) :
    ∃ L : Language ℓ,
      (∀ ι C x P j, (L.circuit ι C x).run P j = (evaluate P (gates ι C) (List.ofFn x)).getD (output ι C j) false) ∧
      ((∀ ι C ι' wires, .ev ι' wires ∉ gates ι C) → L.EvaluationFree) := by
  refine ⟨⟨fun ι C x => (algorithm (gates ι C) (List.ofFn x)).map fun w j => w.getD (output ι C j) false,
    fun ι C _ => ((cost_algorithm ℓ _ _).mono (small ι C)).map _⟩, by simp [run_algorithm], ?_⟩
  intro none ι C x P ι' pair asked
  obtain ⟨wires, mem⟩ := exists_ev_of_asked (QueryAlg.asked_map (O := P) _ _ ▸ asked)
  exact none ι C ι' wires mem

/-- The same holds for the circuits of Garg et al., whose only oracle gates are for the function. -/
theorem circuits_form_a_plainLanguage (ℓ : Lengths) (gates : ∀ ι : Shape, Word ι.size → List Gate)
    (output : ∀ ι : Shape, Word ι.size → Fin ι.outputs → ℕ)
    (small : ∀ ι C, ((gates ι C).map (Gate.wires ℓ)).sum ≤ ι.size) :
    ∃ L : PlainLanguage, ∀ ι C x f j, (L.circuit ι C x).run f j =
      (evaluate (fun | .f v => f v | _ => []) (gates ι C) (List.ofFn x)).getD (output ι C j) false := by
  obtain ⟨L, computes, -⟩ := circuits_form_a_language ℓ gates output small
  refine ⟨⟨fun ι C x => (L.circuit ι C x).subst fun | .f v => .query v | _ => .ret [], fun ι C x =>
    (L.wires_le ι C x).subst fun call => ?_⟩, fun ι C x f j => ?_⟩
  · cases call <;> simp [Call.wires]
  · rw [← computes, QueryAlg.run_subst]
    exact congrArg (fun P => (L.circuit ι C x).run P j) (funext fun call => by cases call <;> rfl)

end Garbling.Sanity
