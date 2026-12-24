import Vrf.Qrom.Samples
import Vrf.Qrom.Witness.DampSparse
import Vrf.Qrom.Damp
import Vrf.Qrom.Played
/-! # The damping and sample lemmas and layers: the claims with inputs and oracles below, in plain numbers -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Quantum

/-- The sample lemma for attackers with an input, beside random oracles or a fixed table that routines read after the sample. -/
def SamplesBelow : Prop := ∀ (I G X Y : Type) (RG : G → Type) [Fintype X] [Fintype Y] (ν : PMF Y)
  (B : Attacker I (G ⊕ X) (Samples.Both RG X Y) Prop) (k q d h n r : ℕ) i, B.Meets Sum.isLeft (Samples.Lead all k) q d h →
  (∀ i, Samples.Reads (B.tree i) n) → n ≤ r → let C := Samples.simulator B n ((r - n) / (2 * n)) r False
  C.Meets all (Law.Plain all · k) q d h ∧ ∀ E : Env G RG, (∃ ρ, E = .random ρ) ∨ (∃ g, E = .fixed g) →
    |Core.mass (E.law (aside (fun _ => ν) (B.shadow i))) {True} -
      Core.mass (E.law (sample (Samples.iid (Fin r) ν) >>= fun s => C.shadow (i, s))) {True}| ≤ 12 * n ^ 2 / r
open Damp Damp.Witness Puncture Phases Textbook in
/-- Both bounds of Damping and the bound of Functions, for each pair of functions with bit values and each attacker that adds by XOR. -/
def DampPlain : Prop := ∀ (X : Type) (D : Textbook.Pair Unit X Bool) (A : Alg Unit X Bool Bool) (q d n J : ℕ), Queries A q d n → Holds D A q d n J →
  Xor A → apartBy D A ≤ min ((2 + Real.log d) * √(found D A d J (some true)) + found D A d J (some false))
    ((2 + Real.log d) * √(found D A d J none)) ∧
  ∀ P, |D.pr true A.shadow P - D.pr false A.shadow P| ≤ (2 + Real.log d) * √(chance _ .closed ()
    (finder (game D false Bool) A (game D true Bool).host all d J) fun r => ∃ y ∈ r, D.F true y.2.2 y.2.1 ≠ D.F false y.2.2 y.2.1)
/-- The layer that masks each answer by a private oracle keeps all four counts of a player with any input. -/
def LayerKeeps : Prop := ∀ (I X α : Type) [Nonempty α] (p : I → Prog X (fun _ => Bool) α) (j q d h : ℕ), Played all all j q d h p →
  let L : Layer I (fun _ : X => Bool) α I (fun _ : X => Bool) α := ⟨Unit, X, fun _ => Bool, fun _ => unif Bool, fun i => .ret (i, ()),
    fun x s => .ask (.inl x) fun u => .ask (.inr x) fun v => .ret (xor u v, s), fun a _ => .ret a⟩
  Played all all j q d h (L.run p)
def BelowClaim : Prop := SamplesBelow ∧ DampPlain ∧ LayerKeeps

theorem samplesBelow : SamplesBelow := fun I G X Y RG _ _ ν B k q d h n r i u rd le => by
  have u' : B.Meets (Sum.elim all fun _ => false) (Samples.Lead all k) q d h := by convert u using 1; funext x; cases x <;> rfl
  refine ⟨Samples.main.2.2.1 _ _ _ _ _ _ B all all k q d h n u' rd _ r _ ?_, fun E hE => ?_⟩
  · have := Nat.mul_div_le (r - n) (2 * n); omega
  · have t : Tabled E all := by
      rcases hE with ⟨ρ, rfl⟩ | ⟨g, rfl⟩
      exacts [Lifting.tabled_random _ _, Lifting.tabled_fixed _ _]
    exact ((Samples.main.2.1 _ _ _ _ _ _ B all all k q d h n u' rd ν r False i E le).2 t {True}).2.trans_eq (by ring)
theorem dampPlain : DampPlain := fun _ D A q d n J u ⟨f, t, l⟩ x =>
  ⟨le_min_iff.2 (Damp.main.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ f _ J _ t x l), fun P => Damp.main.2.2.2.2.2.2.1 _ _ _ _ A q d n D J P u x l⟩
theorem layerKeeps : LayerKeeps := fun I X α _ p j q d h u => by
  have own {o : X ⊕ X → Bool} {host} (p : Prog X (fun _ => Bool) α) : Law.Own (R' := Two (fun _ => Bool) fun _ => Bool) all o host p () 0 := by
    induction p with
    | ret => trivial
    | draw q k ih => exact fun c _ => ih c
    | ask x k ih => exact (if_pos rfl).mpr ih
  intro L
  simpa using playing.2.2.2.1 I I X X α α _ _ p L all all all all j q d h 1 0 0 0 u (.inr fun _ _ => inferInstance)
    (fun x s _ => ⟨.ask (.inl x) fun u => .ask (.inr x) fun v => .ret (xor u v), ⟨rfl, le_rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩, rfl⟩)
    (fun i => own (p i)) fun _ _ => trivial
theorem belowClaim : BelowClaim := ⟨samplesBelow, dampPlain, layerKeeps⟩
end Vrf.Qrom.Witness
