import Games.N000001.Strong
import Games.VCVio.N000001
/-! Signers that keep state, and the committees of note 000001, in VCVio's experiment. -/
open Common hiding laws
open OracleComp OracleSpec Sylvanite References.Oracle Common.Threshold Classical
namespace Games.VCVio
variable {Q M PK SK S σ : Type} {R : Q → Type}

/-- A scheme of the layer as one of VCVio. -/
def ofScheme (X : Scheme Q R M PK SK S) : SignatureAlg (OracleComp (laws + hs R)) M PK SK S :=
  ⟨ofComp X.keygen, fun pk sk m => ofComp (X.sign pk sk m), fun pk m s => ofComp (X.verify pk m s)⟩

/-- The oracle `h` and the cell. -/
noncomputable def withCell (h : ∀ q, σ → PMF (R q × σ)) : ∀ q : Q ⊕ SK, Option SK × σ → PMF (Celled R SK q × Option SK × σ)
  | .inl q, s => (h q s.2).map fun o => (o.1, s.1, o.2)
  | .inr k, s => PMF.pure (s.1, some k, s.2)

/-- A forger that does not ask the cell. -/
def outside (SK : Type) (A : Forger Q R M PK S) (pk : PK) : OracleComp (laws + hs (Celled R SK) + (M →ₒ S)) (M × S) :=
  N000001.ofCaller ((A pk).subst (withSigner M S (outer SK)))

variable (X : Stateful Q R M PK SK S) (h : ∀ q, σ → PMF (R q × σ)) (s : σ) (A : Forger Q R M PK S)

theorem run_cell (fresh) : ((X.celled.forge fresh fun pk => (A pk).subst (withSigner M S (outer SK))).run (withCell h) (none, s)).map Prod.fst =
    ((X.forge fresh A).run h s).map Prod.fst := by
  rw [← X.forge_celled, run_bind, run_sim, show (fun q (u : Option SK × σ) => ((cell q u.1).run h u.2).map fun o => (o.1.1, o.1.2, o.2)) = withCell h from ?_]
  · simp [Comp.run, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, ← PMF.bind_pure_comp]
  · funext q u
    cases q <;> simp [cell, withCell, Comp.run, PMF.pure_map, ← PMF.bind_pure_comp, Function.comp_def]

/-- EUF-CMA and SUF-CMA of a signer with a state are VCVio's experiments for the scheme with the cell. -/
theorem stateful_eq :
    SignatureAlg.unforgeableAdv.advantage (sigAlg := ofScheme X.celled) (drawn (withCell h) (none, s)) ⟨outside SK A⟩ = ((X.euf A).run h s).map Prod.fst true ∧
    SignatureAlg.strongUnforgeableAdv.advantage (sigAlg := ofScheme X.celled) (drawn (withCell h) (none, s)) ⟨outside SK A⟩ =
      ((X.suf A).run h s).map Prod.fst true := by
  rw [euf_eq _ (runs_drawn _ _), suf_eq _ (runs_drawn _ _)]
  simp only [scheme, ofScheme, comp_laws, outside, N000001.caller_ofCaller]
  exact ⟨congrArg (· true) (run_cell X h s A _), congrArg (· true) (run_cell X h s A _)⟩

/-- A bound in the threshold game of note 000001 is a bound on VCVio's experiment for the committee behind each honest network. -/
theorem committee_le {τ : Types} {T : Threshold.Scheme τ Q R} {N : N000001.Network T} {M : Model T} (C) (hN : N.Honest) (hM : N000001.Bears M) (level s₀ A) :
    ∀ win ∈ [M.unapproved level, M.unanswered level, M.unreleased level],
      (SignatureAlg.unforgeableAdv.advantage (sigAlg := ofScheme (N.scheme M C).celled) (drawn (withCell h) (none, s)) ⟨outside _ A⟩).toReal ≤
        M.adv ⟨σ, .pure s, h⟩ C win (N.plays s₀ A) := fun win hw => by
  rw [(stateful_eq ..).1]
  exact le_of_eq_of_le (by simp only [N000001.law, PMF.pure_bind]) (N000001.committee_le C hN hM _ level s₀ A win hw)

/-- With one party and marks that tell signatures apart, the strong goal is VCVio's experiment for strong forgery. -/
theorem strong_eq {Y} (Γ : SigScheme Q R) {μ : Γ.Sig → Y} (hμ : μ.Injective) (f level B) :
    (Model.static f).adv ⟨σ, .pure s, h⟩ ∅ ((Model.static f).strong (N000001.Strong.marking μ) level) (N000001.Strong.plays μ B) =
      (SignatureAlg.strongUnforgeableAdv.advantage (sigAlg := N000001.alg Γ) (drawn h s) ⟨fun pk => N000001.ofCaller (N000001.forger B pk)⟩).toReal :=
  (N000001.Strong.strong_eq f _ level hμ B).trans (N000001.suf_eq ..)

end Games.VCVio
