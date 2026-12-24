import Games.N000012.Trials
import Games.VCVio.Rolled
/-! Note 000012's lattice signatures with shifted keys in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.N000012.Trials Classical
open EitherOrderSigning hiding hs
namespace Games.VCVio.N000012
variable {Sg : Sig} {n : ℕ} (label : Fin n × Sg.Mu → Sg.Kl) (reply : Sg.O → Option (Sg.Wc × Sg.X)) {V : Sg.Y → Sg.Wc → Sg.X → Sg.Ct → Prop} (L : ℕ)

theorem trials_exist : ∃ X : SignatureAlg (OracleComp (unifSpec + hs fun _ : Sg.Pt => Sg.Ct)) _ _ _ _,
    (VCVio.scheme fair X).Same (N000012.Trials.scheme label reply V L) := exists_alg (scheme_rolls ..)

/-- The game of trials contains VCVio's experiment under its random oracle. -/
theorem trials [∀ t : (hs fun _ : Sg.Pt => Sg.Ct).Domain, SampleableType ((hs fun _ : Sg.Pt => Sg.Ct).Range t)]
    (hV : ∀ t w v c, V t w v c → Sol t w v c) (σ₀) {X} (hX : (VCVio.scheme fair X).Same (N000012.Trials.scheme label reply V L))
    (A : X.unforgeableAdv) {Q s} (hQ : ∀ t, Hashes (A.main t) Q) (hs' : ∀ t, Signs (A.main t) s) :
    ∃ d : _ → _, Fixes (fun t => dice (forger (A.main t))) d ∧ let B := fun t => adversary label reply L σ₀ (d t)
      (∀ t, (B t).Le Q (L * s) 0) ∧ (A.advantage (stateful (hs _).randomOracle ∅)).toReal ≤ gameT B := by
  rw [euf_rom hX]
  exact contains label reply L hV σ₀ _ (fun t => (hashes_iff ..).1 (hQ t)) fun t => (signs_iff ..).1 (hs' t)

end Games.VCVio.N000012
