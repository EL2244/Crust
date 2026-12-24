import Games.N000012.Walks
import Games.VCVio.Rolled
/-! Note 000012's walk signatures and ladder hypertrees in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.N000012
open Walk (pr)
namespace Games.VCVio.N000012
/-- VCVio's runtime; there is no oracle to answer. -/
noncomputable abbrev model := stateful (hs Void).randomOracle ∅

section
open Walk
variable {α X X' Lab Pid Rnd Msg : Type} {N C U : ℕ} (S : Walk.Scheme α X X' Lab Pid Rnd Msg N C)
  [Fintype α] [DecidableEq α] [Fintype X] [Fintype Pid] [Fintype Rnd] [Fintype Msg] [DecidableEq Msg] [Nonempty Pid] [Nonempty Rnd] [Nonempty X]

theorem walks_exist : ∃ Z : SignatureAlg (OracleComp (unifSpec + hs Void)) _ _ _ _, (scheme fair Z).Same (Walks.scheme S U) :=
  exists_alg (tabled_rolls ..)

/-- Theorem 5 on walk signatures bounds VCVio's advantage. -/
theorem walks [NeZero U] (hh : S.h ≤ N) (D : Fin N → α) (s₀ q) {Z} (hZ : (scheme fair Z).Same (Walks.scheme S U)) (A : Z.unforgeableAdv)
    (hA : ∀ pk, Signs (A.main pk) q) : ∃ d : _ → _, Fixes (fun pk => dice (forger (A.main pk))) d ∧
      let B : Scheme.Forger α X' Lab Pid Rnd Msg N C U := fun pid l => strategy s₀ (d (Walks.keys pid l))
      A.advantage model ≤ ENNReal.ofReal (
        pr (fun s : Scheme.Tables α X Pid Rnd Msg N U => S.Cover s.1 s.2.1 s.2.2 q (S.toCover B))
        + 2 * pr (fun s : Scheme.Tables α X Pid Rnd Msg N U => S.Found s.1 s.2.1 s.2.2 (S.toFinder B D))
        + (U : ℝ) ^ 2 / (2 * (Fintype.card Pid * Fintype.card X))) := by
  rw [euf_rom hZ]; exact Walks.bound S hh D s₀ q _ fun pk => (signs_iff ..).1 (hA pk)
end

section
open CodedHypertree
variable {n : ℕ} {K L X O Rnd Msg : Type} [Field K] {C U : ℕ} [NeZero C] (S : CodedHypertree.Scheme n K L X O Rnd Msg C U)
  [Fintype X] [Fintype Rnd] [Fintype Msg] [DecidableEq Msg] [Nonempty Rnd] [Nonempty X]

theorem ladders_exist : ∃ Z : SignatureAlg (OracleComp (unifSpec + hs Void)) _ _ _ _, (scheme fair Z).Same (Ladders.scheme S) :=
  exists_alg (tabled_rolls ..)

/-- Theorem 7 on ladder hypertrees bounds VCVio's advantage. -/
theorem ladders (hP : Shape S.P) (s₀ q) {Z} (hZ : (scheme fair Z).Same (Ladders.scheme S)) (A : Z.unforgeableAdv)
    (hA : ∀ pk, Signs (A.main pk) q) : ∃ d : _ → _, Fixes (fun pk => dice (forger (A.main pk))) d ∧
      let B : Scheme.Forger n K L X Rnd Msg C U := fun up => Ladders.releases (strategy s₀ (d fun u => (up u (head S.P 0 [])).1))
      A.advantage model ≤ ENNReal.ofReal (pr (fun s : S.Tables => S.Cover s.1 s.2 q (S.toCover B))
        + 2 * pr (fun s : S.Tables => S.Found s.1 s.2 (S.toFinder B)) + pr fun s : S.Tables => S.HasLonely s.2) := by
  rw [euf_rom hZ]; exact Ladders.bound S hP s₀ q _ fun pk => (signs_iff ..).1 (hA pk)
end

end Games.VCVio.N000012
