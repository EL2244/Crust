import Vrf.Ring.Quantum.Statement.ForgeRoot
/-! # Pins for the wrappers around the games of soundness and extraction, and around budgets -/
noncomputable section
namespace Vrf.Ring.QPins
open Common Classical Vrf.Ideal Vrf.Nizk Vrf.Qrom Vrf.Ring.Scheme
variable {W : Ideal.World} {K X M V Y G : Type} {RG : G → Type} {S : Scheme W K X M V} (T : S.Told) (O : S.Opener) (E : Env G RG) (E₀ : Env S.Z S.RZ)
/-- Pin: the four games run the attacker and the verifier on the same oracles, and judge by the relation with the true public data. -/
theorem sound_pins (B : S.Wide RG (S.St × S.Pf)) (C : S.Wide RG (List (S.St × S.Pf))) (D : S.Wants RG Unit (S.St × S.Pf)) :
    let P := (Core.beside (Core.beside W.env E) E₀).Pr; let full (s : S.St) : S.Wide RG (S.St × S.C) := (s, ·) <$> up (up (S.inst s).prog)
    let told (win : S.St × S.C → S.Pf → S.Wide RG Prop) := P (D.serve T.bare (T.start, []) >>= fun r => full r.1.1 >>= fun x =>
      own ((S.Γ.verify x r.1.2).via (T.ask (fun _ => none) r.2.1)) >>= fun ok => (fun w => ok = true ∧ r.1.1 ∉ r.2.2 ∧ w) <$> win x r.1.2)
    S.lies E E₀ B = S.Γ.sound (Core.beside (Core.beside W.env E) E₀) (B >>= fun x => (·, x.2) <$> full x.1) ∧
    O.missed E E₀ C = P (C >>= fun l => Core.anyOf l fun x => full x.1 >>= fun y => own (S.Γ.verify y x.2) >>= fun ok =>
      (fun w => ok = true ∧ ¬ ∃ w' ∈ w, S.rel y w') <$> own ((O.extract y x.2).via O.expand)) ∧
    T.lies E E₀ D = told (fun x _ => pure (¬ ∃ w, S.rel x w)) ∧
    T.missed O E E₀ D = P (D.serve T.bare (T.start, []) >>= fun r => full r.1.1 >>= fun x =>
      own ((S.Γ.verify x r.1.2).via (T.ask (fun _ => none) r.2.1)) >>= fun ok =>
        (fun w => ok = true ∧ r.1.1 ∉ r.2.2 ∧ ¬ ∃ w' ∈ w, S.rel x w') <$> own ((O.extract x r.1.2).via O.expand)) := ⟨rfl, rfl, rfl, rfl⟩
/-- Pin: the budgets of listers and askers, and the environment of the shared games. -/
theorem budget_pins [Fintype Y] [Nonempty Y] {A I α : Type} (B : Prog (W.Z ⊕ G) (Two W.R RG) (List (A × V))) (D : S.Wants RG I α) (o j q d h n) :
    (Lists B o j q d h n ↔ Counted all (Sum.elim o fun _ => false) j q d h B ∧ Leaves (·.length ≤ n) B) ∧
    (D.Fits S q d h n ↔ Counted (fun | .prove .. => false | _ => true) (fun | .hash _ => true | _ => false) 1 q d h D ∧
      Law.Calls (fun | .prove .. => true | _ => false) D n) ∧
    S.upon E₀ Y = Core.beside (Core.beside W.env E₀) (.random fun _ => unif Y) := by
  refine ⟨.rfl, ?_, rfl⟩
  rw [Wants.Fits]; congr! 2 <;> funext c <;> cases c <;> rfl
/-- Pin: the budgets of the forged claim and of the lister of rings, clause by clause. -/
theorem forged_pin [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] (L : S.Listed) {U : ℕ} (A : L.Player Y U (L.vrf Y).Claim) (q d h n) :
    let B := (L.ideal T (L.provedOn A)).via toSide
    L.Forged T A q d h n ↔ Leaves (·.length ≤ 1) (L.forged T A) ∧ (∀ E : Env _ _, ∀ r ∈ (E.law B).support, r.2.length ≤ n) ∧
      (∀ k, (∀ x u, Law.Calls all (T.simulate x u) k) → Played Sum.isLeft onHash 1 q d h A →
        Counted all onProof 1 q d (h + n * k) (L.forged T A) ∧ Counted all onProof 1 q d (h + n * k) (L.ideal T (L.provedOn A))) ∧
      ∀ o f i w r t, S.Costs o f i w r → (∀ l v, (L.path l v).prog.Calls o t) → Played Sum.isLeft (onBase o) 1 q d h A →
        Counted all (onWorld o) 1 q d (h + n * (r + t + i)) (L.forged T A) ∧
        Counted all (Sum.elim o fun _ => false) 1 q d (h + n * (r + t + i)) B := .rfl
end Vrf.Ring.QPins
