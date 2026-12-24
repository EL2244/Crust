import AnyHardCode.Protocol.FairCoins
import AnyHardCode.Protocol.Parallel

/-! # Uniform protocols in parallel are uniform -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Parallel

variable {I J : Type} [Coded I] [Coded J] {Ω : I → Type} [∀ x, Coded (Ω x)] {P : J → BitAgreement} {R L W t : I → ℕ}

/-- Alice draws `ω`, the parties run `P` on the inputs `input ω k`, and they add the keys. -/
theorem IsUniform.exists_parallel (hP : IsUniform P) (hΩ : Bounded enc Ω) {setup : ∀ x, Law (Ω x)}
    (draw : PApprox enc setup) (input : ∀ x, Ω x → Fin (R x) → J)
    (computed : PTime (ext enc fun x => Ω x × Fin (R x)) fun p => input p.1 p.2.1 p.2.2) (hR : PTime enc R)
    (hL : PTime enc L) (hW : PTime enc W) (ht : PTime enc t) (choice : ∀ x (ω : Ω x), codeLength ω ≤ W x)
    (parts : ∀ x ω k, (P (input x ω k)).messages ≤ L x ∧ SendsAtMost (P (input x ω k)) (W x)) :
    ∃ Q : I → BitAgreement, IsUniform Q ∧ ∀ x, (Q x).messages = L x + 2 ∧
      SendsAtMost (Q x) (4 * ((R x + 1) * (W x + 6 * L x + 10)) + 2 * (L x + 2) + 1 : ℕ) ∧
      Close (1 / 2 ^ t x) (sessions (Q x))
        ((combined (setup x) (fun ω k => P (input x ω k)) (L x)).map Session.written) := by
  obtain ⟨ρ, hρ, close⟩ := draw.exists_sample (ht.addNat (.const 1))
  have short := hΩ.prod (Listed.fin hR).bounded
  obtain ⟨r, f, hr, hf, alice⟩ := PSample.common (Z := fun _ _ => Word) (f := fun x p => (P (input x p.1 p.2)).secretA)
    (hP.secretA.call computed) short
  obtain ⟨s, g, hs, hg, bob⟩ := PSample.common (Z := fun _ _ => Word) (f := fun x p => (P (input x p.1 p.2)).secretB)
    (hP.secretB.call computed) short
  have parties : EfficientParties fun x => protocol (ρ x) (fun ω k => P (input x ω k)) (L x) (f x) (g x) := by
    have call {Y : Type} [Coded Y] (h : J → Word → List Word → Y) (time : Efficient fun j => Function.uncurry (h j)) :
        PTime (ext (enc : I → Tree) fun _ => J × Word × List Word) fun p => h p.2.1 p.2.2.1 p.2.2.2 :=
      (efficient_iff.1 time).pull (fun p : Σ _ : I, J × Word × List Word => ⟨p.2.1, p.2.2⟩) PTree.self.snd
    have sayA := call (fun j => (P j).sayA) hP.sayA
    have sayB := call (fun j => (P j).sayB) hP.sayB
    have keyA := call (fun j => (P j).keyA) hP.keyA
    have keyB := call (fun j => (P j).keyB) hP.keyB
    have messages := hP.messages.onVar (enc : I → Tree)
    clear call
    constructor <;> dsimp only [protocol, say, key] <;> polytime
  choose Q uniform messages bits written using
    parties.exists_bitAgreement (W := fun x => (R x + 1) * (W x + 6 * L x + 10)) (by polytime)
  refine ⟨Q, uniform, fun x => ⟨messages x, bits x, ?_⟩⟩
  refine (written x _ (1 / 2 ^ (t x + 1)) ?_ (length_combined _ _ _ (choice x) fun ω k => (parts x ω k).2)).mono
    (le_of_eq (by ring))
  rw [sessions_protocol _ _ _ _ _ (fun ω k => (parts x ω k).1) (fun ω k => alice x (ω, k)) fun ω k => bob x (ω, k)]
  exact (close x).bind_left _

/-- The case of one protocol. The error and the advantage are their means over `ω`. Here `wrap` puts Alice's first message in
front of a transcript. -/
theorem IsUniform.exists_after_choice {P : (Σ x, Ω x) → BitAgreement} (hP : IsUniform P) (hΩ : Bounded enc Ω)
    {setup : ∀ x, Law (Ω x)} (draw : PApprox enc setup) (hL : PTime enc L) (hW : PTime enc W) (ht : PTime enc t)
    (choice : ∀ x (ω : Ω x), codeLength ω ≤ W x) (few : ∀ p, (P p).messages ≤ L p.1) (short : ∀ p, SendsAtMost (P p) (W p.1)) :
    ∃ (Q : I → BitAgreement) (wrap : (Σ x, Ω x) → List Word → List Word), IsUniform Q ∧
      PTime (ext (ext enc Ω) fun _ => List Word) (fun p => wrap p.1 p.2) ∧ ∀ x, (Q x).messages = L x + 2 ∧
        SendsAtMost (Q x) (85 * (W x + L x + 1) : ℕ) ∧
        (Q x).error ≤ ((setup x).ex fun ω => (P ⟨x, ω⟩).error) + 1 / 2 ^ t x ∧
        ∀ E : Eve, E.advantage (Q x) ≤ ((setup x).ex fun ω => Eve.advantage (E ∘ wrap ⟨x, ω⟩) (P ⟨x, ω⟩)) + 1 / 2 ^ t x := by
  choose Q uniform messages bits close using hP.exists_parallel (R := fun _ => 1) hΩ draw (fun x ω _ => ⟨x, ω⟩) (by polytime)
    (.const 1) hL hW ht choice fun x ω _ => ⟨few ⟨x, ω⟩, short ⟨x, ω⟩⟩
  simp only [combined_one] at close
  refine ⟨Q, fun p w => (interleave p.2 (fun _ : Fin 1 => w) (L p.1)).map encode, uniform, by polytime, fun x =>
    ⟨messages x, (bits x).mono (Nat.cast_le.2 (by omega)), error_le_of_close (close x), fun E => ?_⟩⟩
  simp only [Eve.advantage_eq _ (P _), Law.ex_sub, Law.ex_const]
  exact E.advantage_le_of_close (close x)

end AnyHardCode
