import LinearClosure
import NonInteractiveRoots
import PolyMultipliers.GrindingFormat
/-! sharp_noninteractive with the final sumchecks, the locality hypothesis proved and a concrete format. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets
/-- The last level with its final sumchecks, made non-interactive in a format that is shown to meet the grinding
bound. The claim may read the earlier trees only at the positions `seen`. -/
theorem sharp_argument {K F Pos O Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    [Fintype K] [Fintype F] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)
    {Pa Col At Lab Inp : Type} [Fintype Lab] [Fintype Inp] [Inhabited Col] {m n b : ℕ} {past : IOP Pa}
    {idx : Pa → ℕ} (hidx : past.Count idx 0) {π : Pa → Proto O}
    {cl : Pa → (ℕ → At → Col) → O → Linear F Λ.w Λ.l n} {seen : Pa → O → List (ℕ × At)}
    (loc : ∀ a o U U', (∀ q ∈ seen a o, U q.1 q.2 = U' q.1 q.2) → cl a U o = cl a U' o)
    {ext : Pa × List (At → Col) → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
    {Rel : Pa × List (At → Col) → Wit → Prop} {Off : Set (Dom → K)} {ε₁ εζ εq : ℝ≥0}
    {A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit} {pr : Projection K Λ.H} {As : ℕ}
    (h : (concreteLevel' Λ (past.full []) (fun a => π a.1) (fun a o => (cl a.1 (a.2.getD · default) o).claim)
      ext Off ε₁ εζ εq (fun a p => p.final m (cl a.1 (a.2.getD · default) p.o)) A pr As).Knowledge Rel)
    (off : Col → K) (row : Col → Fin Λ.w → K) (hOff : ∀ cols : Dom → Col, off ∘ cols ∈ Off)
    (pos : Dom → At) (ε : ℝ≥0) (root : (ℕ → ℕ) → Lab) (path : At → List Bool)
    (tag : Inp → Query Col Lab (ℕ → ℕ)) {q : ℕ} (adv : Alg Inp (Lab × Fin (2 ^ b)) (Argument _ (ℕ → ℕ) Col Lab At)) :
    let view := fun (tr : Pa × Λ.View O × _) (U : ℕ → At → Col) => {tr.2.1 with
      U₀ := fun x => off (U (idx tr.1) (pos x)), U := fun i x => row (U (idx tr.1) (pos x)) i}
    let game := adv.bind (verify root ⟨Λ.iop past π ε₁ εζ εq fun _ _ => sumcheck 2 (m + n),
        Grinding.format Lab ε b _ 0, []⟩ tag path
      (fun tr => seen tr.1 tr.2.1.o ++ List.ofFn fun j => (idx tr.1, pos (tr.2.1.x j))) fun tr U =>
        let c := cl tr.1 (fun j => if j < idx tr.1 then U j else default) tr.2.1.o
        tr.2.1.clear c.claim ∧ (view tr U).ends c tr.2.2)
    game.prog.Bound q → Pr (fun H : Inp → Lab × Fin (2 ^ b) => ∃ roots tr, game.out H = some (roots, tr) ∧
      let Us := roots.map (descent (game.prog.run tag H []) path)
      ¬ ∃ w ∈ out Λ A pr As (ext (tr.1, Us.dropLast)) (view tr (Us.getD · default)),
        Rel (tr.1, Us.dropLast) w) ≤ q * ε + 3 * q ^ 2 / (2 * Fintype.card Lab) := by
  refine sharp_noninteractive Λ (cl := fun a U o => (cl a U o).claim) (later := fun _ _ => sumcheck 2 (m + n))
    (fin := fun a U p o => p.ends (cl a U p.o) o) hidx h off row hOff pos _ ε.2
    (Grinding.format_ground ε _ 0) root path tag _ adv fun tr U U' e => ?_
  have e1 := loc tr.1 tr.2.1.o (fun j => if j < idx tr.1 then U j else default)
    (fun j => if j < idx tr.1 then U' j else default) fun q hq => by
      split_ifs
      exacts [e q (List.mem_append_left _ hq), rfl]
  have e2 : ∀ j, U (idx tr.1) (pos (tr.2.1.x j)) = U' (idx tr.1) (pos (tr.2.1.x j)) := fun j =>
    e (_, _) (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
  simp only [Level.View.clear, Level.View.ends, Level.View.summand, Level.View.target, e1, e2, imp_self]
#print axioms sharp_argument
end ShortAgreementSets
