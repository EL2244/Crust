import Common.Threshold.Proof.AverageFrom
import Common.Threshold.Proof.Fixed
import Games.N000001.QuantumBack
import Games.N000001.Signature
/-! The two quantum models give the same chances in the games of note 000001 under its random oracle, for any domain. -/
open Sylvanite Sylvanite.Quantum Common Common.Threshold Common.Threshold.Witness Classical
namespace Games.N000001
variable {Q Y I J W α : Type} {R : Q → Type} {RY : Y → Type} [∀ q, Countable (R q)] (ν : ∀ q, PMF (R q))

omit [∀ q, Countable (R q)] in
theorem fixed_serve (H : ∀ q, R q) (g : ∀ y, W → Common.Prog Q R (RY y × W)) (p : Common.Prog Y RY α) (w : W) :
    fixed H (p.serve g w) = lawWith (fun y w => fixed H (g y w)) p w := by
  induction p generalizing w with
  | ret => rfl
  | draw p k ih => exact congrArg (PMF.bind p) (funext fun b => ih b w)
  | ask y k ih => exact (fixed_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ih _ _))

/-- Two adversaries with the same law under a challenger, for each value of the oracle, win as often under the random oracle. -/
theorem served {p p' : J → Common.Prog Y RY α} (first : Common.Prog Q R J) (g : J → ∀ y, W → Common.Prog Q R (RY y × W)) (w : J → W)
    (K : J → α × W → Common.Prog Q R Prop)
    (e : ∀ H j, lawWith (fun y w => fixed H (g j y w)) (p j) (w j) = lawWith (fun y w => fixed H (g j y w)) (p' j) (w j)) :
    (Env.random ν).Pr (first >>= fun j => (p j).serve (g j) (w j) >>= K j) =
      (Env.random ν).Pr (first >>= fun j => (p' j).serve (g j) (w j) >>= K j) := by
  have l (c : Common.Prog Q R Prop) : (Env.random ν).law c = lazy ν c (Log.get []) := by rw [law_eq, law_random, lazy_eq]; rfl
  simp only [Env.Pr, l]
  congr 1
  apply le_antisymm <;> exact lazy_le_lazy _ _ _ _ fun H => by simp only [fixed_bind, fixed_serve, e, le_refl]

variable {M : Reg Q} [∀ q, Nonempty (R q)]

/-- EUF-CMA: a quantum forger of note 000005 and the adversary of note 000001 that plays it. -/
theorem euf_quantum (Γ : SigScheme Q R) (c : Γ.PK → Quantum.Prog R M (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Bytes × Γ.Sig)) :
    Γ.euf (.random ν) (attacker (fun q => call (.inl q)) c).shadow =
      Γ.euf (.random ν) fun pk => down (den (fun q => up (call (.inl q))) (c pk)) :=
  served ν Γ.keygen (fun k => Γ.oracle k.2) (fun _ => []) _ fun H k => by
    refine (attacker_law _ c k.1 _ (fun _ => H) (fun s q _ => ?_) _).trans (by rw [lawWith_eq, up_down])
    exact PMF.pure_bind (H q, s) fun o => PMF.pure (o.1, o.2)

/-- The threshold game, for each scheme, model, corrupt set and goal. -/
theorem threshold_quantum {τ : Types} {S : Threshold.Scheme τ Q R} (m : Model S) (C win)
    (c : _ → Quantum.Prog R M (Move S) Move.Reply α) :
    m.adv (.random ν) C win (attacker (fun q => call (.oracle q)) c).shadow =
      m.adv (.random ν) C win fun i => down (den (fun q => up (call (.oracle q))) (c i)) := by
  simp only [Model.adv, Model.game, Model.play, LawfulMonad.bind_assoc]
  exact served ν S.setup (fun _ => m.answer) (fun k => ⟨⟨k.1, C.toList.map .corrupt⟩, k.2.1, k.2.2⟩) (fun _ o => win o.1 o.2) fun H k => by
    refine (attacker_law _ c _ _ (fun _ => H) (fun s q _ => ?_) _).trans (by rw [lawWith_eq, up_down])
    exact PMF.pure_bind (H q, s) fun o => PMF.pure (o.1, o.2)

omit [∀ q, Nonempty (R q)] in
/-- Back: an adversary of note 000001 whose slots read a finite set `D` of oracle points, as a forger of note 000005. -/
theorem euf_program (Γ : SigScheme Q R) [∀ y, Nonempty (Two R (fun _ : Bytes => Option Γ.Sig) y)] {o q d n} (D : Finset (Q ⊕ Bytes))
    (hD : ∀ y ∈ D, y.isLeft) (A : _root_.Quantum.Attacker Γ.PK (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Bytes × Γ.Sig))
    (hA : A.Meets o (Within D o) q d n) :
    Γ.euf (.random ν) A.shadow = Γ.euf (.random ν) fun pk => down (den Comp.ask (program D ⟨A.start, hA.1⟩ (A.tree pk))) :=
  served ν Γ.keygen (fun k => Γ.oracle k.2) (fun _ => []) _ fun H k => by
    refine (program_law A D hA k.1 _ (fun _ => fun | .inl q => H q | .inr _ => none) (fun s y hy => ?_) _).trans (by rw [lawWith_eq, up_down]; congr!)
    cases y
    exacts [rfl, nomatch hD _ hy]

end Games.N000001
