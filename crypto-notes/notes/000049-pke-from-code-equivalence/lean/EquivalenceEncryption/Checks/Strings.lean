import EquivalenceEncryption.Definitions.Security
import Shared.Complexity.PolyTime.Binary.ZMod
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Basic
import Shared.Cryptography.UniformAdvice

/-! # Machines and strings of a fixed length

The library's notion that encryption exists has keys and ciphertexts that are strings of a fixed length, and attackers that are
circuits. This file has the textbook facts that lead there from Turing machines: their outputs can be padded, they do something on
every input, and with advice they can evaluate circuits. The library writes all data as binary trees. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Shared

/-! ## Padding -/

/-- The string of a tree, filled up with zeros to the length `ℓ`. -/
def pad (ℓ : ℕ) (x : Tree) : Str ℓ := fun i => F2.ofBool (x.word.getD i.val false)

/-- The tree with which a string begins. -/
def unpad {ℓ : ℕ} (s : Str ℓ) : Tree := (Tree.parse (List.ofFn fun i => F2.toBool (s i))).fst

theorem unpad_pad {ℓ : ℕ} {x : Tree} (fits : x.size ≤ ℓ) : unpad (pad ℓ x) = x := by
  obtain ⟨rest, eq⟩ : x.word <+: List.ofFn fun i => F2.toBool (pad ℓ x i) :=
    List.prefix_iff_getElem.2 ⟨by simpa [Tree.length_word] using fits, fun i inside => by simp [pad, inside]⟩
  rw [unpad, ← eq, Tree.parse_word_append]
  rfl

universe u
variable {α : Type u} {e : α → Tree} {ℓ : α → ℕ} {Y : α → Type} [∀ a, Coded (Y a)] {μ : ∀ a, Law (Y a)}

theorem ptime_pad {x : α → Tree} (hℓ : PTime e ℓ) (hx : PTree e x) : PTime e fun a => pad (ℓ a) (x a) := by
  have word : PTime e fun a => (x a).word := hx.word
  unfold pad
  polytime

theorem ptree_unpad {s : ∀ a, Str (ℓ a)} (hℓ : PTime e ℓ) (hs : PTime e s) : PTree e fun a => unpad (s a) :=
  (PTree.parse (by polytime)).fst

/-! ## Machines -/

/-- A randomized machine with a clock can be run on any input, whether or not that input is well formed. -/
theorem exists_total_machine (h : PSample e μ) :
    ∃ machine : Tree → Law Tree, PSample (fun x => x) machine ∧ ∀ a, machine (e a) = (μ a).map enc := by
  obtain ⟨coins, run, hcoins, hrun, eq⟩ := h
  obtain ⟨count, hcount, sameCount⟩ := exists_total_of_ptree hcoins
  obtain ⟨output, houtput, sameOutput⟩ := exists_total_of_ptree hrun
  let runWith (x : Tree) (r : ℕ) : Law Tree := law fun ρ : Str r => output (.node x (enc ρ))
  have size : PTime (fun x => x) fun x => (count x).size := (ptime_size (e := fun x : Tree => x)).pull count hcount
  refine ⟨fun x => runWith x ((count x).size / 2),
    PSample.law (by ptime) (houtput.pull (ext (fun x => x) fun x => Str ((count x).size / 2)) .self), fun a => ?_⟩
  have number : (count (e a)).size / 2 = coins a := by rw [sameCount, size_enc_nat]; omega
  rw [eq a, law_map]
  exact (congrArg (runWith (e a)) number).trans (law_congr fun ρ => sameOutput ⟨a, ρ⟩)

/-- A test with circuits of polynomial size, applied to the output of an algorithm, is an algorithm with advice. -/
theorem hasAlgorithm_of_polySize {X Z : ℕ → Type} [∀ k, Coded (X k)] [∀ k, Bits (Z k)] [∀ k, Coded (Z k)] [∀ k, Coded (Idx (Z k))]
    {f : ∀ k, X k → Z k} {D : ∀ k, Z k → F2} (fast : Efficient f) (small : PolySize D) (hZ : PSpace enc Z) :
    Model.HasAlgorithm ⟨.classical, true⟩ fun k x => Law.pure (D k (f k x)) := by
  obtain ⟨size, polynomial, circuits⟩ := small
  obtain ⟨advice, knowsLength, short, evaluates⟩ := exists_advice circuits (pbound_of_polyBounded polynomial) hZ (.const F2)
  have test : PTime (ext advice X) fun x => D x.1 (f x.1 x.2) :=
    evaluates.pull (fun x : Σ k, X k => ⟨x.1, f x.1 x.2⟩) (ptree_ext.node (fast.call (PTime.weaken knowsLength) .var))
  obtain ⟨machine, hmachine, same⟩ := exists_total_machine (PSample.pure test)
  refine ⟨fun k => (advice k).word,
    fun a => (machine (.node (Tree.parse a.2.1).fst (enc a.2.2))).map fun output => if output = enc (1 : F2) then 1 else 0,
    ?_, ?_, fun k x => ?_⟩
  · simpa [Model.Allows, Tree.length_word] using polyBounded_of_pbound short
  · exact samplable_iff.2 ((hmachine.pull _ ((PTree.parse (by polytime)).fst.node PTree.self.snd.snd)).map (by ptime))
  · dsimp only
    rw [← List.append_nil (advice k).word, Tree.parse_word_append]
    refine Eq.trans ?_ (congrArg (Law.map · _) (same ⟨k, x⟩)).symm
    rcases F2.eq_zero_or_one (D k (f k x)) with eq | eq <;> simp [eq, enc_injective.eq_iff]

end EquivalenceEncryption
