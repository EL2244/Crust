import Vrf.Transparency.Main.Cascade
import Vrf.Transparency.Main.Trees
import Vrf.Transparency.Main.Salted
import Vrf.Transparency.Main.HiddenCounts
import Vrf.Transparency.Main.NoSimulator
/-! # Pins: theorems beside oracles, counts, and what the salted server hashes -/
set_option exponentiation.threshold 600
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Nizk Vrf.Core
/-- The cascade's and the pointers' soundness hold for a VRF whose verifier calls a random oracle. -/
theorem stays_oracles {D N Pk Salt C : Type} (S : Verifier ℕ fun _ => Bool) (E : Env ℕ fun _ => Bool) (hE : Quantum.Tabled E fun _ => true) :
    (∀ H (T : Merkle.Tree _ _ D N) B c₀, T.Apart → Cascade.forks (S := S) H T E B ≤
      S.forks E (Cascade.twoProofs H B c₀) + E.Pr ((·.isSome) <$> Cascade.finder H T B)) ∧
    ∀ (key : Pk → S.PK) (H : Pointers.Hash Pk S.In Salt C S.Out D) (T : Merkle.Tree _ _ D N) B, T.Apart → Pointers.forks S E key H T B ≤
      S.forks E (Pointers.twoProofs S key B) + E.Pr ((·.isSome) <$> Pointers.finder S H T B) :=
  ⟨fun H T B c₀ a => (Cascade.stays _ _ _ _ S H T E B c₀).1 a hE, fun key H T B => (Pointers.labelled _ _ _ _ _ _ _ S E key H T B).1⟩
/-- So does the cascade's privacy. -/
theorem privacy_oracles {J : Type} (S : Scheme ℕ fun _ => Bool) (N : ℕ) [NeZero N] (asked) (tag : Fin N → S.PK → J) (μ) (A : Cascade.Attacker S N J)
    (E : Env ℕ fun _ => Bool) (γ : ℝ) (h q : ℕ) (hE : Quantum.Tabled E fun _ => true) (p : ∀ pk k x, NoDraw (S.eval pk k x)) (s : Spread μ γ)
    (a : ∀ k, Law.Calls (· matches .hash _) (A k) h) (b : ∀ k b, Law.Calls (Cascade.hashes asked) (Cascade.run asked tag k b A) q) :
    let one := S.system (S.lasting 1 false asked)
    |Cascade.real asked tag μ false A E - Cascade.real asked tag μ true A E| ≤ ∑ b, (∑ t, one.chance E (one.predicts h)
      (Cascade.predictor asked tag μ b A t) + Cascade.gap asked tag μ b A E) + q ^ 2 * γ + Cascade.clash asked tag E :=
  Cascade.privacy _ _ _ S N asked tag μ A E γ h q hE p s (fun k => by convert a k using 2 with c; cases c <;> rfl) b
/-- The finder's counts. -/
theorem finderCosts_pin {G S W Z P K α β δ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
    (B : World RG V α) (size m) (X : Trier RG V S W P K β) (f : World RG V δ) (n q p g np nv ns o k) (h : FinderCosts Γ B size m X f n)
    (a : Law.Calls Sum.isRight B q) (b : Leaves (size · ≤ p) B) (l : Γ.Lawful g np nv ns) (c : Law.Calls (Sum.elim o fun _ => false) B k) :
    Law.Calls Sum.isRight f (q + nv * (p + m)) ∧ Law.Calls (Sum.elim o fun _ => false) f (k + n) :=
  ⟨(h q p a b).2.2.1 _ _ _ _ l, (h q p a b).2.2.2 o k c⟩
open Anchored in
/-- The calls of Theorem 4's distinguishers, family by family. -/
theorem hiddenCounts_pin {X Key S F Sh C Sd Z P K : Type} [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] {V : Z → Type} {N : ℕ} [NeZero N] (c : Cipher Key F Sh)
    (Γ : System (c.rel (S := S)) V P K) (dig le cutA cut first hidden b) (g np nv ns a u l s : ℕ) (q) (A : Anchored.Attacker X Key S F Sh C P Sd V N)
    (law : Γ.Lawful g np nv ns) (h₁ : ∀ r, r.length ≤ a → (cutA r).length ≤ s) (h₂ : ∀ r, r.length ≤ a → (cut r).length ≤ s)
    (h : A.Makes a u l q) (i : ℕ) : let D := sealerAll c Γ i (Anchored.run c dig le cutA cut first hidden b A)
    let k f m := Law.Calls (fun | .inl x => family x = f | _ => false) D (q f + m)
    k .keys (2 * N) ∧ k .points (a * N) ∧ k .challenges (N - 1) ∧ k .args (2 * l + 7 * a * N) ∧
      k .proofs ((u + l + (N - 1) * (3 * s + 2)) * max np ns) := by
  have w f := ((hiddenCounts X Key S F Sh C Sd Z P K V N c Γ (fun _ => Classical.ofNonempty) dig le cutA cut first hidden b g np nv ns a u l s q A law h₁ h₂ h).2.1 i f).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [convert w .keys using 2; convert w .points using 2; convert w .challenges using 2;
    convert w .args using 2; convert w .proofs using 2] <;> (rename_i x; cases x <;> rfl)
/-- On tables, the salted server publishes the record and the label that the client of Statement/Pointers.lean computes. -/
theorem salted_hashes {X Salt C Y D : Type} [Fintype Salt] [Nonempty Salt] (g : (z : _) → Salted.Oracles X Salt C Y D z) (x : X) (c : C)
    (s : X → List (Salt × C)) :
    let H : Pointers.Hash Unit X Salt C Y D := ⟨fun z => g (.inl (.inl z.2)), fun z => g (.inl (.inr z.2))⟩
    fixed g (Prod.fst <$> Salted.server (.put (x, c)) s) = (unif Salt).map fun a =>
      ((s x).getLast?.elim (g (.inr x)) fun b => H.next ((), b.1, x, (s x).length - 1), H.record ((), a, x, (s x).length, c)) := by
  simp only [Salted.server, Salted.label]
  cases (s x).getLast? <;> rfl
open Theft in
/-- Lemma 2 for an ideal permutation in numbers. -/
theorem noSimulator_figure (K Seed X F : Type) [Field F] [Fintype F] [AddCommGroup K] [Fintype K] (inn out : K →+ F)
    (A : Theft.Server (alternating K Seed X (R := fun _ : Bool × F => F) fun g => Ideal.keyed inn out (permOf g))) (x)
    (h : A.Simulates x (2 ^ 126) (2 ^ 126)) (s : Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out) :
    A.passes x (idealP F) ≤ 1 / 2 + 1 / 2 ^ 56 := by
  have := noSimulator K Seed X F inn out A x _ _ h (by norm_num)
  rcases s with s | s
  · exact (this.1 s).trans (by norm_num)
  · exact (this.2 s).trans (by norm_num)
end Vrf.Transparency.Witness
