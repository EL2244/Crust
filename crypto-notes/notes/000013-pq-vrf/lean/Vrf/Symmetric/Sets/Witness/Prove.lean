import Vrf.Symmetric.Sets.Proof.Crate
import Vrf.Symmetric.Secret.Witness.Bridges
import Vrf.Symmetric.AnyKey.Main
/-! # The prover under each set, and the calls of a verifier -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding beside right
/-- A request that names the set s is answered by the crate's prover for s, and the proof carries the name. Under a new key that
proof is missing, refused or accepted with another output with chance at most 2^-1044. A verifier makes 10^5 to 2^23 calls. -/
def Proves : Prop := (∀ (In : Type) (bytes : In → Bytes) (s : Size), (∀ pk k x, (anyScheme bytes).prove pk k x s =
    (fun r => ((r.1.1.map (s, ·), r.1.2), r.2)) <$> ((scheme s bytes).prove pk k x ()).via (trim s)) ∧
    (bytes.Injective → ∀ x, (anyScheme bytes).gapAt wideWorld x s ≤ 1 / 2 ^ 1044)) ∧
  ∀ In : Type, 10 ^ 5 ≤ nvAll In ∧ nvAll In ≤ 2 ^ 23
theorem gapAt_le {Q : Type} {R : Q → Type} {S : Scheme Q R} {E : Env Q R} {δ : ℝ} (h : Correct S E δ) (x a) : S.gapAt E x a ≤ δ := by
  refine le_of_eq_of_le (congrArg E.Pr ?_) (h.gaps (S.lasting 1) (fun _ _ => True) fun _ => pure (⟨0, one_pos⟩, x, a))
  have one : each 1 (fun _ => S.keygen) = (fun a _ => a) <$> S.keygen :=
    congrArg S.keygen.bind (funext fun a => congrArg Prog.ret (funext fun i : Fin 1 => by rw [Subsingleton.elim i 0]; rfl))
  rw [Writing.game_run, bind_map_left]
  erw [one, bind_map_left]
  exact bind_congr fun k => ((congrArg (· <$> _) (funext fun _ => true_and _)).trans (id_map _)).symm
theorem fails_any {In : Type} (bytes : In → Bytes) (s : Size) (b pk k x) :
    (anyScheme bytes).fails b pk k x s = ((scheme s bytes).fails b pk k x ()).via (trim s) := by
  rw [Scheme.fails, Scheme.fails, via_bind, (sameKeys In bytes s).2]
  refine bind_congr fun y => ?_
  rw [via_bind]
  refine (bind_map_left ..).trans (bind_congr fun ⟨⟨π, _⟩, _⟩ => ?_)
  cases π
  exacts [rfl, (via_map ..).symm]
theorem proves : Proves := by
  refine ⟨fun In bytes s => ⟨fun _ _ _ => rfl, fun hb x => ?_⟩, fun In => ⟨?_, Finset.sup_le fun s _ => ?_⟩⟩
  · refine (via_widen s).le (Quantum.Lifting.tabled_random ..) fun g =>
      le_of_eq_of_le (congrArg (Env.Pr _) ?_) (gapAt_le (AnyKey.onBytes s In bytes hb).2.2.2 x ())
    rw [← undo s g ((scheme s bytes).keygen >>= _), via_bind (trim s), (sameKeys In bytes s).1]
    exact congrArg _ (bind_congr fun k => fails_any ..)
  · exact (crate_sizes In (setting .fast) (setting_crate _)).2.1.trans (Finset.le_sup (f := fun s => Cipher.nvHide (P s In)) (Finset.mem_univ _))
  · exact nvHide_le In (setting s) (setting_crate s)
end Vrf.Symmetric.Coded
