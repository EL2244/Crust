import Bridges.ThreeXors.Circuits
import Shared.Cryptography.Definitions.Encryption

/-! # An encryption scheme of Three XORs, at one length

Its decryption returns two bits, and the shared one returns an `Option`. Translating the answers triples the size of an
attacker. -/

noncomputable section
namespace Bridges
open Complexity Cryptography
open ThreeXors (Scheme append)

/-- The two bits (accept, message), as a message or a rejection. -/
def answer (y : Str (1 + 1)) : Option F2 := if y 0 = 1 then some (y 1) else none

theorem bit_answer (j : Idx (Option F2)) :
    ∃ (op : F2 → F2 → F2) (a b : Fin (1 + 1)), ∀ y, bit j (answer y) = op (y a) (y b) :=
  ⟨fun a b => bit j (if a = 1 then some b else none), 0, 1, fun _ => rfl⟩

/-- The same scheme. Its secret key is the coins of key generation. -/
def toEncryption (E : Scheme) : Encryption (Str E.keyLen) (Str E.coins) F2 (Str E.ctLen) where
  gen := law fun ρ : Str E.coins => (E.key ρ, ρ)
  enc pk m := law (α := Str E.ctLen) fun r : Str E.encCoins => E.enc (append (append pk fun _ => m) r)
  dec ρ c := answer (E.dec (append ρ c))

variable {E : Scheme} {S T : ℕ}

theorem correctForMostKeys_of_cca (h : E.CCA T) : (toEncryption E).CorrectForMostKeys (1 / T) := by
  have rare := ((describes_bits E.coins).prob_le_iff _ _).1 h.1
  push_cast at rare
  refine le_trans (Law.pr_mono (unif (Str E.coins)) fun ρ ⟨m, errs⟩ => ?_) rare
  by_contra right
  refine errs (Law.pr_eq_zero_iff.2 fun c hc wrong => wrong ?_)
  obtain ⟨r, rfl⟩ := mem_support_law.1 hc
  have dec : E.dec (append ρ (E.ct (fun _ => m) ρ r)) = append (fun _ => 1) fun _ => m :=
    not_not.1 fun h => right ⟨_, _, h⟩
  exact (congrArg answer dec).trans rfl

theorem cca_of_cca (h : E.CCA T) (hT : 3 * S ≤ T) : (toEncryption E).CCA S (1 / T) := by
  intro σ choose guess hchoose hguess
  have first := hasOracleCircuit (input := fun x : Str E.keyLen => x)
    (output := fun p : (F2 → F2) × Str σ => Sum.elim (fun q : Fin 2 × Fin 1 => p.1 q.1) p.2) hchoose .id
    (.pi fun | .inl q => (IsProj.apply (show F2 from q.1)).comp IsProj.id.fst
             | .inr j => (IsProj.apply j).comp IsProj.id.snd) bit_answer hT
  have second := hasOracleCircuit
    (input := fun x : Fin σ ⊕ Fin E.ctLen → F2 => (fun j => x (.inl j), fun j => x (.inr j)))
    (output := fun b (_ : Unit) => b) hguess (by fun_prop) (by fun_prop) bit_answer hT
  have reject (p : Prop) (d d' : Decidable p) (y : Str (1 + 1)) :
      @ite _ p d none (answer y) = answer (@ite _ p d' (fun _ => 0) y) := by split_ifs <;> rfl
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_) ((close_iff _ _ _).1 (h.2 σ _ _ first second)) <;>
  · refine Eq.trans ?_ (((describes_bits E.coins).pairs (describes_bits E.encCoins)).prob_eq _).symm
    refine congrArg (unif (Str E.coins)).ex (funext fun ρ => Law.pr_congr (unif (Str E.encCoins)) fun r => ?_)
    exact iff_of_eq (congrArg (fun O => guess O _ = 1) (funext fun q => reject _ _ _ (E.dec (append ρ q))))

end Bridges
