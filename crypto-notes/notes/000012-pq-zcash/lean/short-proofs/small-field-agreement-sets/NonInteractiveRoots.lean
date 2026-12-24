import FullLevelSoundness
import PolyMultipliers.LevelCertificateRows
/-! The non-interactive argument with several roots: `familyLast_noninteractive` with the extractor for short sets.
h is the conclusion of familyLast_sharp. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets
theorem sharp_noninteractive {K F Pos O Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    [Fintype K] [Fintype F] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)
    {Pa O' Col At Lab Ext Str Inp : Type} [Fintype Lab] [Fintype Ext]
    [Fintype Inp] [Inhabited Col] {past : IOP Pa} {idx : Pa → ℕ} (hidx : past.Count idx 0)
    {π : Pa → Proto O} {cl : Pa → (ℕ → At → Col) → O → Claim F Λ.w Λ.l}
    {later : Pa → Λ.View O → Proto O'} {fin : Pa → (ℕ → At → Col) → Λ.View O → O' → Prop}
    {ext : Pa × List (At → Col) → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
    {Rel : Pa × List (At → Col) → Wit → Prop} {Off : Set (Dom → K)} {ε₁ εζ εq : ℝ≥0}
    {A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit} {pr : Projection K Λ.H} {As : ℕ}
    (h : (concreteLevel' Λ (past.full []) (fun a => π a.1) (fun a => cl a.1 (a.2.getD · default)) ext Off
      ε₁ εζ εq (fun a p => (later a.1 {p with U₀ := 0, U := 0}).bind fun o' =>
        .done (fin a.1 (a.2.getD · default) p o')) A pr As).Knowledge Rel)
    (off : Col → K) (row : Col → Fin Λ.w → K) (hOff : ∀ cols : Dom → Col, off ∘ cols ∈ Off)
    (pos : Dom → At) (fmt : (Λ.iop past π ε₁ εζ εq later).clear.Format Str (Lab × Ext)) {ε : ℝ}
    (hε : 0 ≤ ε) (hg : Proto.Ground ε _ fmt) (root : Str → Lab) (path : At → List Bool)
    (tag : Inp → Query Col Lab Str) (reads : Pa × Λ.View O × O' → List (ℕ × At)) {n : ℕ}
    (adv : Alg Inp (Lab × Ext) (Argument _ Str Col Lab At)) :
    let view := fun (tr : Pa × Λ.View O × O') (U : ℕ → At → Col) => {tr.2.1 with
      U₀ := fun x => off (U (idx tr.1) (pos x)), U := fun i x => row (U (idx tr.1) (pos x)) i}
    let old := fun (a : Pa) (U : ℕ → At → Col) j => if j < idx a then U j else default
    let acc := fun tr U => (view tr U).clear (cl tr.1 (old tr.1 U) tr.2.1.o) ∧
      fin tr.1 (old tr.1 U) (view tr U) tr.2.2
    let game := adv.bind (verify root ⟨_, fmt, []⟩ tag path reads acc)
    (∀ tr U U', (∀ q ∈ reads tr, U q.1 q.2 = U' q.1 q.2) → acc tr U → acc tr U') →
    game.prog.Bound n → Pr (fun H : Inp → Lab × Ext => ∃ roots tr, game.out H = some (roots, tr) ∧
      let Us := roots.map (descent (game.prog.run tag H []) path)
      ¬ ∃ w ∈ out Λ A pr As (ext (tr.1, Us.dropLast)) (view tr (Us.getD · default)),
        Rel (tr.1, Us.dropLast) w) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  intro view old acc game loc hb
  have h0 := IOP.Count.rbr (Us := []) hidx ((Proto.rbr_bind _ _).1 h)
  refine program_knowledge (π := Λ.iop past π ε₁ εζ εq later) (acc := acc) (good := fun tr Us =>
    ∃ w ∈ out Λ A pr As (ext (tr.1, Us.dropLast)) (view tr (Us.getD · default)),
      Rel (tr.1, Us.dropLast) w) loc ?_ fmt hε hg root path tag adv hb
  rw [Level.iop, rbr_last]
  refine h0.mono ?_
  rintro ⟨a, Us⟩ ⟨h1, h2⟩ U
  replace h1 : Us.length = idx a := h1
  have e1 : (Us ++ [U]).getD (idx a) default = U := by rw [← h1]; simp
  have e2 : old a ((Us ++ [U]).getD · default) = (Us.getD · default) := funext fun j => by
    simp only [old, ← h1]
    split_ifs with hj
    · exact List.getD_append _ _ _ _ hj
    · exact (List.getD_eq_default _ _ (not_lt.1 hj)).symm
  have := (Proto.rbr_bind _ _).1 h2 (⟨_, hOff fun x => U (pos x)⟩, fun i x => row (U (pos x)) i)
  obtain ⟨bad, b1, b2⟩ := this
  refine ⟨bad, b1, fun ans hb => (Proto.rbr_bind _ _).2 fun g => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 (b2 ans hb g)).mono fun o ho h => ?_)⟩
  obtain ⟨bad, b1, b2⟩ := ho h
  refine ⟨bad, b1, fun ζ hb g₂ => ?_⟩
  obtain ⟨bad, b1, b2⟩ := b2 ζ hb g₂
  refine ⟨bad, b1, fun c hb => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    ((Proto.rbr_bind _ _).1 (b2 c hb))).mono fun o' ho => ?_)⟩
  simp only [Proto.RBR, acc, view, e1, e2, List.dropLast_concat] at ho ⊢
  exact ho
#print axioms sharp_noninteractive
end ShortAgreementSets
