import ProjectedQuotients.ClearRunDefinitions
import ProjectedQuotients.LongChallengeExpansion
/-! The non-interactive form for other masks and for the staggered test. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Query Prog Accepts descent)
section
variable {B K W Ω Out St Wit Qs Lab Ctr Str Inp : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K]
  [Fintype W] [Fintype Ω] [Fintype Qs] [Fintype Lab] [Fintype Ctr] [Fintype Inp] [Inhabited B] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] {d s As n : ℕ} {E : Ends W R'} {ε₁ εγ εγ₂ εq : ℝ≥0} {ε : ℝ}
  {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom} (path : Dom → List Bool)
  (tag : Inp → Query (W → B) Lab Str) {adv : Prog (Inp ⊕ Lab × Ctr) Lab} (hn : adv.Bound n)
include hn

lemma oracle_state {π : Proto (((Dom → W → B) → State B W Dom St) × Qs)} (fmt : π.Format Str (Lab × (Ctr → Lab)))
    (h0 : 0 ≤ ε) (hε : Proto.Ground ε _ fmt)
    (h : ∀ U, π.RBR fun tr => (∃ U', (∀ x ∈ pts tr.2, U' x = U x) ∧ (tr.1 U').accepts univ (pts tr.2)) →
      ∃ w ∈ (tr.1 U).extract As Rd, Rel (tr.1 U).st w) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab =>
      let log := runX tag H adv []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w ∈ (tr.1 (descent log path root)).extract As Rd, Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  (PolyMultLevels.Pr_mono fun H ⟨root, tr, ⟨a, c, b1, b2⟩, e⟩ => ⟨root, tr, ⟨a, c, b1, c, fun _ _ => rfl, b2⟩, e⟩).trans
    (oracle_knowledgeX (start := ⟨π, fmt⟩) (path := path) (tag := tag) (reads := fun tr => pts tr.2)
      (acc := fun tr U => ∃ U', (∀ x ∈ pts tr.2, U' x = U x) ∧ (tr.1 U').accepts univ (pts tr.2))
      (good := fun U tr => ∃ w ∈ (tr.1 U).extract As Rd, Rel (tr.1 U).st w) h0 hε
      (fun tr U U' e k => k.imp fun V k => ⟨fun x hx => (k.1 x hx).trans (e x hx), k.2⟩) h hn)

theorem oracleM {O : Finset W} {ψ : ∀ o, W → R o} {γO : Out → (O → B) →ₗ[B] Fin s → B}
    {π : ∀ o, R o → St → Proto Out}
    (h : ((commitM d s O (fun _ : Dom → W → B => Subtype.val) id ψ E γO π ε₁ εγ).bind
      (points As Rd εq pts)).Knowledge Rel)
    (fmt : (clearM Dom Qs d s O ψ E γO π ε₁ εγ εq).Format Str (Lab × (Ctr → Lab))) (hε : Proto.Ground ε _ fmt) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab =>
      let log := runX tag H adv []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w ∈ (tr.1 (descent log path root)).extract As Rd, Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  refine oracle_state path tag hn fmt ?_ hε fun U => ?_
  · obtain ⟨⟨γ, h, -⟩, -⟩ := hε
    exact le_trans (by positivity) h
  obtain ⟨bad, b1, b2⟩ := h U
  refine ⟨bad, b1, fun o ho m => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind (π o m.1 m.2) _).1
    ((Proto.rbr_bind _ _).1 (b2 o ho m))).mono fun o' ⟨b, c1, c2⟩ => ⟨b, c1, fun γ hγ g => (c2 γ hγ g).imp
      fun _ k => ⟨k.1, fun q hq ⟨V, e, ha⟩ => k.2 q hq ⟨ha.1, fun a hx => ?_⟩⟩⟩)⟩
  obtain ⟨c, c1, c2, c3⟩ := ha.2 a hx
  obtain rfl : c = a := Subtype.ext c3
  have c4 := (mem_filter.1 c2).2
  refine ⟨c, c1, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
  simpa only [Agrees, word, e c hx, id] using c4

theorem oracleStaggered {𝒜 : Finset K} {π : 𝒜 × (W → K) → K → K → degreeLT B d → St → Proto Out}
    (h : ((commitStaggered d (fun _ : Dom → W → B => Subtype.val) id 𝒜 E π ε₁ εγ εγ₂).bind
      (points As Rd εq pts)).Knowledge Rel)
    (fmt : (clearStaggered Dom Qs d 𝒜 E π ε₁ εγ εγ₂ εq).Format Str (Lab × (Ctr → Lab))) (hε : Proto.Ground ε _ fmt) :
    Pr (fun H : Inp ⊕ Lab × Ctr → Lab =>
      let log := runX tag H adv []
      ∃ root tr, Accepts log ⟨_, fmt⟩ path (fun tr => pts tr.2) (fun tr U => (tr.1 U).accepts univ (pts tr.2)) root tr ∧
        ¬ ∃ w ∈ (tr.1 (descent log path root)).extract As Rd, Rel (tr.1 (descent log path root)).st w) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) := by
  refine oracle_state path tag hn fmt ?_ hε fun U => ?_
  · obtain ⟨⟨γ, h, -⟩, -⟩ := hε
    exact le_trans (by positivity) h
  obtain ⟨bad, b1, b2⟩ := h U
  refine ⟨bad, b1, fun o ho v => (b2 o ho v).imp fun _ b3 => ⟨b3.1, fun γ₀ h0 m => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind (π o v γ₀ m.1 m.2) _).1 ((Proto.rbr_bind _ _).1 (b3.2 γ₀ h0 m))).mono fun o' ⟨b, c1, c2⟩ =>
      ⟨b, c1, fun γ hγ g => (c2 γ hγ g).imp fun _ k => ⟨k.1, fun q hq ⟨V, e, ha⟩ => k.2 q hq ⟨ha.1, fun a hx => ?_⟩⟩⟩)⟩⟩
  obtain ⟨c, c1, c2, c3⟩ := ha.2 a hx
  obtain rfl : c = a := Subtype.ext c3
  have c4 := (mem_filter.1 c2).2
  refine ⟨c, c1, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
  simpa only [Agrees, Agrees1, word, e c hx, id] using c4
end
end ProjQuotientTest
