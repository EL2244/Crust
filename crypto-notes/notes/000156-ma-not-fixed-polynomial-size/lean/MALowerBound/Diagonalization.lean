import MALowerBound.Background.CircuitCodes
import MALowerBound.OracleSpace
import Shared.Complexity.Boolean.Compose
import Shared.LinearAlgebra.GrowthTactic

/-!
# A hard language in polynomial space (Fact 6.4, Kannan)

Descriptions of `S` bits cannot produce all the tables of values at `S + 1` inputs. The hard language follows the first
table that none of them produces. This takes three alternating quantifiers, and so polynomial space.

One language serves for all exponents `k`, since the size of the circuits to be beaten is given to it as padding.
-/

noncomputable section

namespace MALowerBound

open Complexity Filter

namespace Diagonalization

variable {A : Lang} {n s S : ℕ}

/-- The input of `n` bits with the number `j`. -/
def inputAt (n j : ℕ) : Fin n → Bool := fun i => j.testBit i

theorem inputAt_injective (room : S < 2 ^ n) : Function.Injective fun j : Fin (S + 1) => inputAt n j := by
  have number (j : Fin (S + 1)) : Nat.ofBits (inputAt n j) = j :=
    (Nat.ofBits_testBit ..).trans (Nat.mod_eq_of_lt (by omega))
  exact fun j j' same => Fin.ext (by simpa only [number] using congrArg Nat.ofBits same)

/-- Some description of `S` bits has the values `w` at the first `S + 1` inputs of length `n`. -/
def Easy (A : Lang) (n : ℕ) (w : Fin (S + 1) → Bool) : Prop :=
  ∃ τ : Fin S → Bool, ∀ j : Fin (S + 1), evalDescription A (List.ofFn τ) (List.ofFn (inputAt n j)) = [w j]

/-- `w` is the first table that is not easy. -/
def FirstHard (A : Lang) (n : ℕ) (w : Fin (S + 1) → Bool) : Prop :=
  ¬Easy A n w ∧ ∀ w' : Fin (S + 1) → Bool, ¬Easy A n w' → enc w ≤ enc w'

/-- The first hard table has a 1 at the input `x`. -/
def Accepted (A : Lang) (S : ℕ) (x : List Bool) : Prop := ∃ w : Fin (S + 1) → Bool,
  (∃ j : Fin (S + 1), x = List.ofFn (inputAt x.length j) ∧ w j = true) ∧ FirstHard A x.length w

/-- There are more tables than descriptions. -/
theorem exists_not_easy (A : Lang) (n S : ℕ) : ∃ w : Fin (S + 1) → Bool, ¬Easy A n w := by
  by_contra! all
  choose τ values using all
  have count := Fintype.card_le_of_injective τ fun w w' same => funext fun j => by
    simpa [same, values w' j] using (values w j).symm
  simp [Nat.pow_le_pow_iff_right] at count

theorem exists_firstHard (A : Lang) (n S : ℕ) : ∃ w : Fin (S + 1) → Bool, ∀ w', FirstHard A n w' ↔ w' = w := by
  classical
  obtain ⟨w, hard, first⟩ := Finset.exists_min_image {w : Fin (S + 1) → Bool | ¬Easy A n w} enc
    ((exists_not_easy A n S).imp (by simp))
  have found : FirstHard A n w := ⟨by simpa using hard, by simpa using first⟩
  exact ⟨w, fun w' => ⟨fun h => enc_injective (le_antisymm (h.2 w found.1) (found.2 w' h.1)), fun h => h ▸ found⟩⟩

/-- A circuit of size `s` would describe the first hard table. -/
theorem not_inSize {f : (Fin n → Bool) → Bool} (inputs : n ≤ s) (pos : 1 ≤ s) (room : descriptionLength s < 2 ^ n)
    (spec : ∀ x, f x = true ↔ Accepted A (descriptionLength s) (List.ofFn x)) : ¬InSize (gatesWith A s) f s := by
  intro circuit
  obtain ⟨τ, length, values⟩ := exists_description (MapInSize.reindex circuit fun _ : Fin 1 => ())
    (List.ofFn fun i => i) (by simp) (by simpa using inputs) pos
  rw [← length] at room spec
  obtain ⟨w, first⟩ := exists_firstHard A n τ.length
  refine ((first w).2 rfl).1 ⟨τ.get, fun j => ?_⟩
  have table : f (inputAt n j) = w j := by
    rw [Bool.eq_iff_iff, spec, Accepted, List.length_ofFn]
    simp [first, (inputAt_injective room).eq_iff]
  simpa [table, Function.comp_def] using values (inputAt n j)

section
variable {α : Type} {e : α → Tree} {n S : α → ℕ} {w : ∀ a, Fin (S a + 1) → Bool} {x : α → List Bool}

theorem pIn_easy (hn : PTime e n) (hS : PTime e S) (hw : PTime e w) :
    PIn e (fun a => Easy A (n a) (w a)) (withWitness (PWith {A})) := by
  refine PIn.exists_bounded (PIn.all (by ptime) ?_)
  exact (ptimeWith_evalDescription (subset_PWith (C := {A}) rfl) (by polytime) (by polytime)).test
    fun (p : Σ p : Σ a, Fin (S a) → Bool, Fin (S p.1 + 1)) y => y = [w p.1.1 p.2]

theorem pIn_firstHard (hn : PTime e n) (hS : PTime e S) (hw : PTime e w) :
    PIn e (fun a => FirstHard A (n a) (w a)) (co (alternating (PWith {A}) 2)) := by
  have easy := (pIn_easy (A := A) hn hS hw).mono
    (withWitness_mono (co_subset_comm.1 (co_PWith.subset.trans subset_withWitness)))
  have earlier : PIn e (fun a => ∃ w' : Fin (S a + 1) → Bool, ¬enc (w a) ≤ enc w' ∧ ¬Easy A (n a) w')
      (withWitness (co (withWitness (PWith {A})))) :=
    .exists_bounded (.guard (PDec.enc_le hw.weaken .var).not (pIn_easy hn.weaken hS.weaken .var).not)
  simp only [alternating, co_PWith]
  exact (easy.or earlier).not.congr fun a => by unfold FirstHard; grind

/-- The language is in the third level of the polynomial hierarchy. -/
theorem pIn_accepted (hS : PTime e S) (hx : PTime e x) :
    PIn e (fun a => Accepted A (S a) (x a)) (alternating (PWith {A}) 3) :=
  PIn.exists_bounded (C := co (alternating (PWith {A}) 2))
    (.guard (by polytime) (pIn_firstHard hx.length.weaken hS.weaken .var))

end

theorem eventually_room (k : ℕ) : ∀ᶠ n in atTop, descriptionLength (n ^ k) < 2 ^ n := by
  unfold descriptionLength
  growth

end Diagonalization

open Diagonalization in
/-- **Fact 6.4.** One language in polynomial space, padded with `n ^ k`, has no circuit of size `n ^ k` at any large
length. -/
theorem exists_hard_language (A : Lang) : ∃ H ∈ PSPACEWith A, ∀ k, 1 ≤ k → padded H k ∈ PSPACEWith A ∧
    ∀ᶠ n in atTop, ¬InSize (gatesWith A (n ^ k)) (atLength (padded H k) n) (n ^ k) := by
  obtain ⟨H, level, spec⟩ := (pIn_accepted (A := A) (e := (enc : List Bool × ℕ → Tree))
    (ptime_descriptionLength PTime.self.snd) PTime.self.fst).exists_lang
  refine ⟨H, alternating_subset_PSPACEWith A 3 level, fun k pos =>
    ⟨alternating_subset_PSPACEWith A 3 ((padded_reduces H k).mem level), ?_⟩⟩
  filter_upwards [eventually_room k, eventually_ge_atTop 1] with n room long circuit
  have inputs : n ≤ n ^ k := Nat.le_self_pow (by omega) n
  refine not_inSize inputs (long.trans inputs) room (fun x => ?_) circuit
  rw [spec (List.ofFn x, n ^ k)]
  simp only [atLength, decide_eq_true_iff]
  simp [padded, encode]

theorem not_mem_SIZEWith {A L : Lang} {s : ℕ → ℕ}
    (hard : ∀ᶠ n in atTop, ¬InSize (gatesWith A (s n)) (atLength L n) (s n)) : L ∉ SIZEWith A s :=
  fun small => (hard.and small).exists.elim fun _ h => h.1 h.2

end MALowerBound
