import Forrelation.Oracle
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Classes.Randomized

/-!
# The hierarchy is as large as it should be

Theorem 1.2 would say little if `ModPH` were too small. We check that it contains the polynomial hierarchy of the shared
library, so that the theorem of Raz and Tal follows, and that it can count exponentially many strings of the oracle.
-/

namespace Forrelation
open Complexity Shared.Quantum

variable {p : ℕ} {O L : Lang}

/-- Witnesses can be padded to an exact length: the new verifier tries every prefix. -/
theorem exists_exact_length {C : Set Lang} [Robust C] (member : L ∈ withWitness C) :
    ∃ V ∈ C, ∃ m : Polynomial ℕ, L = {x | ∃ y : List Bool, y.length = m.eval x.length ∧ encode (x, y) ∈ V} := by
  obtain ⟨V, hV, c, correct⟩ := member
  obtain ⟨V', hV', prefixes⟩ := (Robust.any (C := C) (e := (enc : List Bool × List Bool → Tree))
    (n := fun a => a.2.length + 1) (r := fun a i => encode (a.1, a.2.take i) ∈ V) (by ptime)
    (PIn.of_mem hV (PTime.encode (by ptime)))).exists_lang
  refine ⟨V', hV', .X ^ c + .C c, Set.ext fun x => (correct x).trans ?_⟩
  rw [Set.mem_ofPred_eq, show (.X ^ c + .C c : Polynomial ℕ).eval x.length = poly c x.length by simp [poly]]
  refine ⟨fun ⟨w, short, accepted⟩ => ?_, fun ⟨y, length, accepted⟩ => ?_⟩
  · exact ⟨w ++ List.replicate (poly c x.length - w.length) false, by simp [short],
      (prefixes (x, _)).1 ⟨w.length, by simp, by simpa using accepted⟩⟩
  · obtain ⟨i, -, accepted⟩ := (prefixes (x, y)).2 accepted
    exact ⟨y.take i, by simp [length], accepted⟩

/-- Every level `Σₖ` of the polynomial hierarchy relative to `O` is in `ModₚPH`, and so is `Πₖ`. -/
theorem modPH_of_mem_alternating {k : ℕ} (member : L ∈ alternating (PWith {O}) k) : ModPH p O L ∧ ModPH p O Lᶜ := by
  induction k generalizing L with
  | zero => exact ⟨.polyTime member, .polyTime (mem_co.1 (co_PWith.symm ▸ member))⟩
  | succ k ih =>
    obtain ⟨V, hV, m, rfl⟩ := exists_exact_length (C := co (alternating (PWith {O}) k)) member
    obtain ⟨complement, itself⟩ := ih hV
    refine ⟨.some m (by simpa using itself), Eq.subst ?_ (ModPH.all m complement)⟩
    ext x
    simp

/-- **Raz and Tal.** Relative to some oracle, BQP is not contained in the polynomial hierarchy. -/
theorem raz_tal : ∃ O : Lang, ∃ L ∈ BQPWith O, ∀ k, L ∉ alternating (PWith {O}) k := by
  obtain ⟨O, L, quantum, outside⟩ := oracle_separation
  exact ⟨O, L, quantum, fun k member => outside 2 Nat.prime_two (modPH_of_mem_alternating member).1⟩

/-- The hierarchy can count, modulo `p`, the strings of the oracle that are as long as the input. -/
theorem modPH_count (p : ℕ) (O : Lang) : ModPH p O {x | ¬p ∣ Nat.card {y : Fin x.length → Bool // List.ofFn y ∈ O}} := by
  obtain ⟨V, hV, second⟩ := (PIn.of_mem (e := (enc : List Bool × List Bool → Tree)) (f := fun a => a.2)
    (subset_PWith (Set.mem_singleton O)) (by ptime)).exists_lang
  refine Eq.subst (Set.ext fun x => ?_) (ModPH.mod (p := p) .X (.polyTime hV))
  rw [Set.mem_ofPred_eq, witnesses, Polynomial.eval_X]
  simp only [encode, ← second, Set.mem_ofPred_eq]

/-- A randomized machine can at least ask its oracle, so `oracle_separation_randomized` includes Theorem 1.2. -/
theorem self_mem_BPPWith (O : Lang) : O ∈ BPPWith O := by
  obtain ⟨V, hV, first⟩ := (PIn.of_mem (e := (enc : List Bool × List Bool → Tree)) (f := fun a => a.1)
    (subset_PWith (Set.mem_singleton O)) (by ptime)).exists_lang
  exact ⟨V, hV, 0, fun x => le_trans (by norm_num) (coinProb_eq_one fun r => (first (x, r)).symm).ge⟩

/-- The coins are of use, together with the oracle: the class contains what the shared library's randomized machines decide
with a test in `Pᴼ`. -/
theorem mem_BPPWith_of_inBP (member : (PromiseProblem.ofSet L).InBP (PWith {O})) : L ∈ BPPWith O := by
  obtain ⟨test, b, easy, yes, no⟩ := member
  obtain ⟨c, enough⟩ := PBound.le_poly_length (x := id)
    (show PTime enc fun x : List Bool => poly b (codeLength x) by ptime).pbound
  obtain ⟨V, hV, same⟩ := (easy.pull (e' := (enc : List Bool × List Bool → Tree))
    (fun a => ⟨a.1, a.2.take (poly b (codeLength a.1))⟩)
    (show PTime enc fun a : List Bool × List Bool => (a.1, a.2.take (poly b (codeLength a.1))) by ptime)).exists_lang
  refine ⟨V, hV, c, fun x => ?_⟩
  -- Only the first coins are used.
  have first : (coinProb (poly c x.length) fun r => test x (r.take (poly b (codeLength x)))) =
      coinProb (poly b (codeLength x)) (test x) := by
    have prefixes (r : List Bool) (long : r.length = poly c x.length) :
        (List.ofFn fun i : Fin (poly b (codeLength x)) => r.getD i false) = r.take (poly b (codeLength x)) := by
      have : poly b (codeLength x) ≤ r.length := long ▸ enough x
      refine List.ext_getElem (by simpa) fun i h _ => ?_
      simp [show i < r.length from (List.length_ofFn ▸ h).trans_le this]
    rw [coinProb_eq_pr (poly b _), ← coinProb_select Fin.val Fin.val_injective (fun i => i.2.trans_le (enough x))]
    exact le_antisymm (coinProb_mono fun r long h => prefixes r long ▸ h) (coinProb_mono fun r long h => prefixes r long ▸ h)
  by_cases hx : x ∈ L
  · exact ((yes x hx).trans first.ge).trans (coinProb_mono fun r _ h => iff_of_true ((same (x, r)).1 h) hx)
  · refine le_trans ?_ (coinProb_mono (F := fun r => ¬test x (r.take (poly b (codeLength x)))) fun r _ h =>
      iff_of_false (mt (same (x, r)).2 h) hx)
    rw [coinProb_not, first]
    linarith [no x hx]

/-- In particular it contains BPP. -/
theorem BPP_subset_BPPWith (O : Lang) : BPP ⊆ BPPWith O := fun _ member =>
  mem_BPPWith_of_inBP ((PromiseProblem.inBPP_iff.1 member).mono (P_subset (C := PWith {O})))

end Forrelation
