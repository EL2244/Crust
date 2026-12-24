import Vrf.Ring.Quantum.MainAnyKey
import Vrf.Ring.Quantum.MainIdeal
import Vrf.Ring.Quantum.MainTrees
import Vrf.Ring.Quantum.Witness.AnyKey
import Vrf.Ring.Quantum.Witness.Tables
/-! # Theorems read back at named objects, with their counts and constants spelled out -/
noncomputable section
namespace Vrf.Ring.Owned.Witness
open Common Classical Vrf.Ideal Vrf.Qrom Vrf.Ring.Witness Scheme
open Vrf.Core (work)

/-- Both bounds on telling, at the maps of the Ascon mode, with 2^29 members and 2^65 values. -/
theorem tell_reads (A : Type) [Fintype A] (a₀ : A) (D : Teller _ (fun _ : ℕ => Bool) (2 ^ 29) KeyBits A Block Prop) (q d h v : ℕ)
    (c : D.Fits counted 1 q d h v) (o : Law.Calls (Tell.off a₀) D (2 ^ 65)) :
    let t := tell (mode (W₀ := .none) inMap outMap) (.random fun _ => unif Bool) D
    t ≤ √(8 * work q (max d (2 ^ 65 + 1)) h / 2 ^ 128) + 1 / 2 ^ 60 ∧
    t ≤ 2 * √(2 * (1 / 2 ^ 128) * q * d) + √(8 * (1 / 2 ^ 128) * q * (2 ^ 65 + 1)) + 2 * (1 / 2 ^ 128) * h + 1 / 2 ^ 60 := by
  have := idealTellPage _ _ _ _ _ _ _ _ (.random fun _ : ℕ => unif Bool) mapsSized.1 (Core.Proof.whole_tabled (Core.Proof.whole_random _) _)
    mapsSized.2 _ a₀ D q d h v _ le_rfl le_rfl c o
  unfold splitCost at this; exact_mod_cast this
/-- Bias by choice of key, before a verifier that accepts all. With no call of its own the bound is 1/2, which hits_pin meets. -/
theorem hits_reads (lax : Prop) (A) (q d h : ℕ) (c : Counted all second 1 q d h (A ())) :
    (ring same False lax).hits (world ..) (fun _ => {true}) A ≤ work q d (h + 1) * (1 / 2) ∧ work 0 0 (0 + 1) * (1 / 2) = 1 / 2 :=
  ⟨qHits _ _ _ _ _ _ _ (anyList same False lax) (mute ..) _ _ A q d h (kit same lax).tabled (by norm_num)
    (fun _ => by simp [Core.mass]) c, by simp [work]⟩
/-- The lister of framing under a root names n lists beside the claim's. If the function, the public data, the witness, the root and
the path take 1, 2, 3, 4 and 5 calls, its routines have 4 calls and it adds 11 for each request. -/
theorem root_reads {W : Ideal.World} {K X M V Y : Type} [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
    {S : Scheme W K X M V} (L : S.Listed) (T : S.Told) (E₀ : Env S.Z S.RZ) (U : ℕ) (c : S.St × S.Pf) (A : L.Player Y U _) (q d h n : ℕ)
    (l : T.Lifts) (t : Quantum.Tabled E₀ all) (s : Sends Sum.isLeft A n) :
    (∀ E : Env _ _, ∀ r ∈ (E.law (L.twinQ T A)).support, r.2.length ≤ n) ∧ ∀ o, S.Plain → S.Costs o 1 2 3 4 →
      (∀ l v, (L.path l v).prog.Calls o 5) → Played Sum.isLeft (onBase o) 1 q d h A →
      Counted all (Sum.elim o fun _ => false) 4 q d (n * 11 + 4 * h) (L.twinQ T A) :=
  let r := (Masks.frameRoot W K X M V Y S L T E₀ U c A q d h n l t s).2; ⟨r.1, fun o => r.2 o 1 2 3 4 5⟩
end Vrf.Ring.Owned.Witness
