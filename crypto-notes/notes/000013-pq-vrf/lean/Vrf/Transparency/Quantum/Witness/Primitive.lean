import Vrf.Transparency.Quantum.Proof.Primitive.Hidden
import Vrf.Transparency.Quantum.Proof.Primitive.Histories
import Vrf.Transparency.Quantum.Witness.Privacy
import Vrf.Math.UnifHom
/-! # Witnesses, pins and a control for the claims with an ideal primitive -/
noncomputable section
namespace Vrf.Transparency.Post.Primitive
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype
attribute [-simp] Threshold.Witness.Pg.pure_eq Threshold.Witness.call_bind Threshold.Witness.sample_bind

/-- Calls to the primitive are answered from the table, and all other calls are passed on. -/
def Fixes : Prop := ∀ (C Q G X U Y Key Pub Z P S : Type) (CA : C → Type) (A : Q → Type) (R : G → Type) (V : Z → Type) (N : ℕ)
    (g : (c : C) → CA c) (c : C) (x : Q) (z : Z) (y : X) (s : S) (j : Fin N),
  fix (A := A) g (call (Sum.inl c)) = pure (g c) ∧ fix (A := A) g (call (Sum.inr x)) = call x ∧
  (let F := Front R X U Y Key Pub (Two CA V) P S N
   fixFront g (call (Back.pass (Sum.inr (Sum.inl c))) : F _) = pure (g c) ∧
   fixFront g (call (Back.pass (Sum.inr (Sum.inr z))) : F _) = call (Back.pass (Sum.inr z)) ∧
   fixFront g (call (Back.label j true y) : F _) = call (Back.label j true y) ∧
   fixFront g (call (Back.prove s j j false) : F _) = call (Back.prove s j j false)) ∧
  ∀ v : CA c, let A (q : Call ((G ⊕ X) ⊕ C ⊕ Z) X N) (f) : Attacker R X U Y Key Pub (Two CA V) P N := f <$> call q
   fixAttacker g (A (.pass (.inr (.inl c))) (· = v)) = pure (g c = v) ∧
   fixAttacker g (A (.challenge y y) (· = none)) = (· = none) <$> call (Call.challenge y y) ∧
   fixAttacker g (A (.steal j) (· = none)) = (· = none) <$> call (Call.steal j)
theorem fixes : Fixes := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩

section
variable {B : Type} [AddCommGroup B] (p : Block.Padding Bool B)
/-- It takes the challenge, and compares it with one call of the cipher. -/
def probe : Attacker (fun _ : Unit => B) Bool B B Unit (Block.Pub Unit B) (Two (fun _ : Unit × Bool × B => B) fun _ : Empty => Unit) Bool 1 :=
  .ask (.challenge false true) fun y => .ask (.pass (.inr (.inl ((), true, p.pad true)))) fun v => .ret (y = some v)
end
/-- **The premises hold together, and calls to the primitive count.** Fixed proofs hide with no error. An attacker with one call meets
the budget and no smaller one, and it wins against a cipher with one key. -/
def OneKey : Prop := ∀ (B : Type) [AddCommGroup B] [Fintype B] (p : Block.Padding Bool B) (keep : Bool),
  let Γ (E : Unit → Equiv.Perm B) := Toy.mute (Block.labelling (S := Unit) E p).rel fun _ : Empty => Unit
  (∀ E, Hides (Γ E) (Small.fixed _ _ _) .closed keep fun _ _ _ _ => 0) ∧ Spends (fun l => [l]) (probe p) 0 0 1 0 0 1 0 ∧
  (∀ q d h, ¬ Spends (fun l => [l]) (probe p) q d h 0 0 0 0) ∧
  |Block.ideally fun E => advantage _ (Γ E) (world (.fixed fun _ => 0) (fun x => .pure (p.pad x)) .closed) keep (fun l => [l])
    (fixAttacker (fun z => both (E z.1) z.2) (probe p))| = 1
theorem oneKey : OneKey := by
  intro B _ _ p keep Γ
  have run' b : run (fun l => [l]) b (probe p) = .ask (.pub 0 false) fun _ => .ask (.label 0 false b) fun y =>
      .ask (.pass (.inr (.inl ((), true, p.pad true)))) fun v => .ret (some y = some v, some 0) := by
    cases b <;> simp [run, probe, Transparency.front, Prog.serve, call, bind, Prog.bind, pure, Functor.map]
  refine ⟨fun E => Small.gaps.1 _ _ _ _ _ _ _, ⟨(Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, ?_, ?_, fun b => ?_, fun b => ?_⟩,
    fun q d h s => ?_, ?_⟩
  iterate 3 simp [probe, Law.Calls, all]
  iterate 2 simp [run', Law.Calls, onLabel, onProve]
  · have := s.labels true; rw [run'] at this
    exact absurd (this.2 ⟨(), 0, 0, 0⟩).1 (by simp [onLabel])
  · have one (E : Unit → Equiv.Perm B) : advantage _ (Γ E) (world (.fixed fun _ => 0) (fun x => .pure (p.pad x)) .closed) keep (fun l => [l])
        (fixAttacker (fun z => both (E z.1) z.2) (probe p)) = -1 := by
      have e b : (Block.labelling E p).real (Γ E) (Prod.fst <$> stored keep (run (fun l => [l]) b (fixAttacker (fun z => both (E z.1) z.2) (probe p)))) =
          .draw (unif Unit) fun _ => .draw (unif Unit) fun _ => .ask (.inl (.inl ())) fun β : B => .ask (.inl (.inr b)) fun u : B =>
            .ret (some (E () (u + β)) = some (E () (p.pad true))) := by
        rw [← fixFront_run, run']; cases keep <;> rfl
      simp only [advantage, e, pr_world]
      simp [Early.out, lawWith, flat, Env.fixed, Env.closed, p.inj.eq_iff]
    simp only [one]; rw [show Block.ideally (fun _ : Unit → Equiv.Perm B => (-1 : ℝ)) = -1 from @avg_const _ (_) _ _]; simp

/-- The premises on sizes hold for the page's maps on Ascon's state, with the first two words as an entry's key. The server's
calls are answered as above, and an attacker with one registration and one call meets the budget. -/
def Sizes : Prop := (∀ (F : Type) [Field F] [Fintype F] (e : Ascon.State (ZMod 2) ≃+ F),
    Ideal.Sized 128 (e.toAddMonoidHom.comp Ideal.inShort) (e.toAddMonoidHom.comp Ideal.outShort) ∧
    (unif F).map (fun x => (e.symm x 1, e.symm x 2)) = unif (Ascon.Key (ZMod 2))) ∧
  ∀ (X K S F Sh C P Sd Z : Type) [Field F] (V : Z → Type) (x : X) (c : C) (g : Bool × F → F) (u : F),
    let A : Anchored.Attacker X K S F Sh C P Sd (Two (fun _ : Bool × F => F) V) 2 :=
      .ask (.put true x x c 0) fun y => .ask (.pass (.inr (.inl (true, u)))) fun v => .ret (y.map (·.1) = some v)
    Orders A 1 0 0 ∧ ¬ Orders A 0 0 0 ∧ Asks all 0 0 1 A ∧
    fixHidden g A = .ask (.put true x x c 0) fun y => .ret (y.map (·.1) = some (g (true, u)))
theorem sizes : Sizes := by
  refine ⟨fun F _ _ e => ⟨(ascon_sized.1 F e).1, ?_⟩, fun X K S F Sh C P Sd Z _ V x c g u => ⟨?_, fun o => by simpa using o.1.1,
    (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, rfl⟩⟩
  · exact Math.unif_map_hom (.mk' (fun x : F => ((e.symm x 1, e.symm x 2) : Ascon.Key (ZMod 2))) fun a b => by simp)
      fun k => ⟨e ![0, k.1, k.2, 0, 0], by simp⟩
  · simp [Orders, Law.Calls]
  · simp [Law.Calls, all]
end Vrf.Transparency.Post.Primitive
