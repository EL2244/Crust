import Vrf.Vole.Endings.Proof.Complete
import Vrf.Vole.Statement.CipherTwo
import Vrf.Vole.Proof.CompleteCipher
/-! # Completeness for each ending -/
noncomputable section
namespace Vrf.Vole
open Classical Common
theorem leanEndComplete : LeanEndComplete := fun _ μ _ _ _ _ ok hS hR hU hK =>
  μ.complete (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial)
    (fun _ _ _ => quiet_allD fun _ => quiet_growTree (fun _ _ _ => by split <;> first | exact .call_zero rfl _ | trivial) ..)
    ok hS hR hU hK _ _ _
theorem wholeEndComplete : WholeEndComplete := fun _ μ _ _ _ _ ok hS hR hU hK =>
  μ.complete (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _)
    (fun _ _ _ => quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ =>
      quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ => trivial) ok hS hR hU hK _ _ _
theorem endValid : EndValid := fun _ _ μ => μ.valid
theorem endStuck : EndStuck := ⟨fun _ μ => μ.stuck .., fun _ μ => μ.stuck ..⟩
theorem Cipher.two_plain (P : Cipher.Params) : (Cipher.opsTwo P).Plain :=
  { Cipher.ops_plain (P := P) with chain := { Cipher.chain_plain (P := P) with chi _ := trivial, third _ _ _ := trivial } }
theorem cipherTwoAccepts : CipherTwoAccepts := fun P h _ hS hR =>
  accepted _ _ _ _ _ _ hS (show P.R.Graded (P.dm + 1) from h ▸ hR) Cipher.ops_correct (Cipher.two_plain P)
theorem cipherTwoComplete : CipherTwoComplete := fun P _ _ _ _ F once t h _ hS hR hU hK ht _ _ E B =>
  Cipher.incomplete_with (χ := fun _ => pure 0) (th := fun h _ _ => pure h) (Cipher.two_plain P) F once t hS (h ▸ hR) hU hK E B
    (Even.pow_nonneg ⟨2 ^ 31, by norm_num⟩ _) (Cipher.Φ_start (List.nodup_finRange _) List.length_finRange ht)
end Vrf.Vole
