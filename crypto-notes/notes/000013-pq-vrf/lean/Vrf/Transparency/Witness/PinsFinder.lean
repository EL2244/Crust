import Vrf.Transparency.Main.Cascade
import Vrf.Transparency.Main.Changes
import Vrf.Transparency.Main.Histories
import Vrf.Transparency.Main.Simulator
import Vrf.Transparency.Main.Trees
/-! # Each finder prints only breaks that hold, and a break is a break -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk
theorem found {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → List β) (holds : β → Prop) :
    Leaves (fun r => ∀ b ∈ r, holds b) ((fun a => (f a).find? holds) <$> p) :=
  Hop.leaves_map _ fun _ _ h => of_decide_eq_true (List.find?_some (p := fun b => decide (holds b)) h)
section
variable {G X Y S W Z P K α Br : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
theorem finder_holds (B : World RG V α) (l) (sus : α → List W → List Br) (holds) :
    Leaves (fun r => ∀ b ∈ r, holds b) (finder Γ B l sus holds) := found ..
theorem earlyFinder_holds (pok) (B : World (Two RG fun _ : X => Y) V α) (l) (sus : α → List W → List Br) (holds) :
    Leaves (fun r => ∀ b ∈ r, holds b) (earlyFinder Γ pok B l sus holds) := found ..
end
theorem agreement_holds {G₀ G U Y Key Pub Pk D N Z P K : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
    (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (T : Merkle.Tree Pk Y D N) (Γ : System L.rel V P K) (B : World R V _)
    (B' : World R V _) :
    Leaves (fun r => ∀ b ∈ r, Agreement.Holds L pub T b) (Agreement.Twice.finder L pub T Γ B) ∧
    Leaves (fun r => ∀ b ∈ r, Agreement.Holds L pub T b) (Agreement.Run.finder L pub T Γ B') := ⟨found .., found ..⟩
theorem anchored_holds {X Key S F Sh C Sd A P K Z G N : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
    (c : Anchored.Cipher Key F Sh) (H : Anchored.Hash X S F C Sd) (T : Merkle.Tree (Anchored.Pk S F) F F N)
    (Γ : System (c.rel (S := S)) V P K) (B : World (Anchored.Others R S F C A Sd) V (Anchored.Fork X Key S F Sh C A P n))
    (B' : World (Anchored.Others R S F C A Sd) V (Anchored.Rooted X Key S F Sh C A P N n)) :
    Leaves (fun r => ∀ b ∈ r, b.Holds c H) (Anchored.finder c H Γ B) ∧
    Leaves (fun r => ∀ b ∈ r, Sum.elim (·.Holds c H) T.Holds b) (Anchored.Rooted.finder c H T Γ B') := ⟨found .., found ..⟩
theorem cascade_holds {Q D N : Type} {R : Q → Type} (S : Core.Verifier Q R) (H : Cascade.Point S → S.In)
    (T : Merkle.Tree (List S.PK) S.In D N) (B) : Leaves (fun r => ∀ b ∈ r, Cascade.Holds H T b) (Cascade.finder H T B) ∧
    ∀ a b, Cascade.Holds H T (.inl (a, b)) ↔ a ≠ b ∧ H a = H b := ⟨found .., fun _ _ => .rfl⟩
theorem pointers_holds {Q Pk Salt C D N : Type} {R : Q → Type} (S : Core.Verifier Q R) (H : Pointers.Hash Pk S.In Salt C S.Out D)
    (T : Merkle.Tree Pk S.Out D N) (B) : Leaves (fun r => ∀ b ∈ r, Pointers.Holds H T b) (Pointers.finder S H T B) := found ..
theorem extract_holds {G₀ G X U Y Key Pub Pk D N Z P K σ : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
    (s : Extract.Setup R₀ X U Y Key Pub Pk N) (B : World (Extract.Hashes R X U Pk Y D N) V (Extract.Published Pk N P × σ)) (B')
    (Γ : System s.L.rel V P K) :
    Leaves (fun r => ∀ b ∈ r, b.2.1 ≠ b.2.2 ∧ s.L.opens (s.pub b.1) b.2.1 ∧ s.L.opens (s.pub b.1) b.2.2) (Extract.finder s B B' Γ) :=
  Hop.leaves_map _ fun _ _ h => by
    obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa using List.find?_some e
/-- Where keys bind, nobody names two keys. -/
theorem twoKeys_zero {Q Z : Type} {R : Q → Type} {V : Z → Type} (S : Theft.Labelling R V) (μ) (B)
    (h : ∀ g k k' o, S.fits g k o → S.fits g k' o → k = k') : Theft.twoKeys S μ B = 0 := by
  simp only [Theft.twoKeys, ← mean_ind_true, mean_bind, mean_map]
  rw [mean_congr (g' := fun _ => 0) _ fun g _ =>
    (mean_congr _ fun r _ => ind_neg fun w => w.1 (h _ _ _ _ w.2.1 w.2.2)).trans (mean_const ..)]
  simp
end Vrf.Transparency
