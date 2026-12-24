import Vrf.Vole.Proof.CompleteCipher
import Vrf.Vole.Proof.CompleteFigures
/-! # Completeness of the proof system

The claims of Statement/Complete.lean, each with its proof. -/
namespace Vrf.Vole
example : Accepted := accepted
example : CipherComplete := cipherComplete
example : StallFigures := stallFigures
example : LeanFigure := leanFigure
example : HashedStuck := hashedStuck
variable (G : Gadget) (Head Tail Pad Seed Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] (dm ln : ℕ)
example : LeanCorrect G Head Tail Pad Com dm ln := leanCorrect _ _ _ _ _ _ _
example : WholeCorrect G Tail Pad Seed Com dm ln := wholeCorrect _ _ _ _ _ _ _
example : LeanComplete G Head Tail Pad Com dm ln := leanComplete _ _ _ _ _ _ _
example : WholeComplete G Tail Pad Seed Com dm ln := wholeComplete _ _ _ _ _ _ _
theorem leanAccepts : LeanAccepts G Head Tail Pad Com dm ln := fun _ _ _ _ _ hS hR hC => accepted _ _ _ _ _ _ hS hR
  (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial) (hashed_plain hC.facts.1)
theorem wholeAccepts : WholeAccepts G Tail Pad Seed Com dm ln := fun _ _ _ _ _ _ _ _ hS hR hC => accepted _ _ _ _ _ _ hS hR
  (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _) (hashed_plain hC.facts.1)
theorem cipherAccepts : CipherAccepts := fun _ hS hR => accepted _ _ _ _ _ _ hS hR Cipher.ops_correct Cipher.ops_plain
theorem cipherFigure : CipherFigure := fun P b d h1 h2 h3 h4 hc ht => by
  rw [hc, ht, Nat.cast_pow 2 b, Nat.cast_ofNat]
  calc _ ≤ (2 ^ 256 : ℝ) * (1 / 2 ^ 1300) := mul_le_mul_of_nonneg_left (stallFigures b d h1 h2 h3 h4).2 (by positivity)
    _ = _ := by rw [show 1300 = 256 + 1044 from rfl, pow_add]; field_simp
end Vrf.Vole
