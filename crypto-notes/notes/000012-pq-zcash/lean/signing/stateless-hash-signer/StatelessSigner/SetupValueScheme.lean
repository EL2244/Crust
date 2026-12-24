import StatelessSigner.SetupValueBounds
import StatelessSigner.CompressingParse
/-! The scheme with a setup value: H and the forger read ρ, the key derivation does not. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.Par
variable {Γ Val Out Y U Seed K P O M R C Ρ : Type} [Inhabited Γ] [Inhabited Val]
section
variable {π : Par Γ Val Out Y} {W : π.WideC} (w : Widths W) (B11 : Seed → K × K × P) (B9 : K → π.SecF → Val)
  (B12 : K → O × M → R) (H : Ρ → P → π.AdF → List Val → Out) (H8 : Ρ → P → R → Out → M → Out)
  (A : Ρ → ForgerC π U Seed K P O M R C) (n : ℕ) (z : Γ)
noncomputable def atC (ρ : Ρ) := setupC W (w.fns B11 B9 B12 (H ρ) (H8 ρ)) { A ρ with n := n } z
noncomputable def stdC (ρ0 : Ρ) : MarkingChances.WithParam (atC w B11 B9 B12 H H8 A n z ρ0) Ρ where
  H ρ := (atC w B11 B9 B12 H H8 A n z ρ).H
  H8 ρ := (atC w B11 B9 B12 H H8 A n z ρ).H8
  vf ρ := (atC w B11 B9 B12 H H8 A n z ρ).vf
  trc ρ := (atC w B11 B9 B12 H H8 A n z ρ).trc
  last ρ := (atC w B11 B9 B12 H H8 A n z ρ).last
  descent ρ := (atC w B11 B9 B12 H H8 A n z ρ).descent
  adv ρ := (atC w B11 B9 B12 H H8 A n z ρ).adv
  out ρ := (atC w B11 B9 B12 H H8 A n z ρ).out
variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R]
  [Fintype Val] [Fintype C] [Inhabited P] [Inhabited R] [Nonempty Seed] [Nonempty K] [Nonempty C]
  [Fintype Ρ] [Nonempty Ρ]
/-- hit_chance_std for the scheme with any widths; collisions are judged on width 0. -/
theorem hit_chance_std (ρ0 : Ρ) :
    let L := stdC w B11 B9 B12 H H8 A n z ρ0
    𝔼 ρ, pr (atC w B11 B9 B12 H H8 A n z ρ).HitT ≤
        L.tcrR (w.keep 0) (fun τ x => (w.fns B11 B9 B12 (H ρ0) (H8 ρ0)).wfm τ.1 x)
          + MarkingChances.WithParam.rep (atC w B11 B9 B12 H H8 A n z ρ0) ∧
      L.red.Valid (Fintype.card (U × π.TwC z)) :=
  ⟨(stdC w B11 B9 B12 H H8 A n z ρ0).hit_le _ fun ρ => wfC W (w.fns B11 B9 B12 (H ρ) (H8 ρ)) (A ρ) z,
    MarkingChances.WithParam.red_valid _⟩
end
end HashSigs.Par
