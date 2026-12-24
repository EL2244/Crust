import Support.SeededPinTheorem
import PublicCoinTrees
import Support.SeededPinGenerators
import ExtractorUniqueness

/-! Round-by-round knowledge soundness of pin, y, Π, (h, ζ), (y', γ), (z, queries). -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts PinRoundKnowledge Pt
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

variable {F ι R J K G M Ω X St H Z Qs : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [Field K] [Algebra F K] [Finite K] [AddCommGroup G] [Module F G] [Finite G]
  [AddCommGroup M] [Module F M] [Finite M] [Fintype Ω] [Fintype Z] [Fintype Qs]
  {B Cg : Z → Type} [∀ ζ, CommRing (B ζ)] [∀ ζ, Algebra F (B ζ)] [∀ ζ, Finite (B ζ)]
  [∀ ζ, Fintype (Cg ζ)]

/-- public data after the pins.  X statements, St end states of Π, H last message before ζ. -/
structure Back (F R J K G M Ω X St H Z Qs : Type) [Field F] [Field K] [Algebra F K]
    [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M] (B Cg : Z → Type)
    [∀ ζ, CommRing (B ζ)] [∀ ζ, Algebra F (B ζ)] (κ : ℕ) where
  mid : X → Ω → (J → K) → Pt St
  θ : ∀ ζ, B ζ
  ψ : St → H → ∀ ζ, R → B ζ
  ck1 : X → St → H → Prop
  ck2 : St → H → ∀ ζ, B ζ → Prop
  mask : (R → F) →ₗ[F] M
  /-- coins of the projection -/
  g : ∀ ζ, Cg ζ → (((J → K) × B ζ) × M →ₗ[F] G)
  hg : ∀ ζ, Function.Bijective (g ζ)
  /-- public shift absorbed by z (0 for the reduced test) -/
  sh : St → H → ∀ ζ, B ζ → Cg ζ → Fin κ → G
  pos : Qs → Finset F

variable {κ : ℕ} (P : Back F R J K G M Ω X St H Z Qs B Cg κ) (ξ : Ω → J → K) (φ : Ω → J → R → K)

variable (ι) in
/-- The tree.  First message: statement, points (x,v), and the set of points that can be opened.
The leaf is cl statement accept good, where good Pw says: the points passing the column check
hold a transversal a-set, and on EVERY such set the kernel extractor gives a fraction with Pw. -/
noncomputable def Back.tree (a : ℕ) (εp εζ εg εQ : ℚ)
    (cl : X → Prop → ((PG F R → Prop) → Prop) → Prop) : Pt Prop :=
  .round εp (X × (ι → F) × (ι → R → F) × (ι → Prop)) Ω inferInstance fun m ω =>
  .round 0 (J → K) Unit inferInstance fun y0 _ =>
  (P.mid m.1 ω y0).bind fun s =>
  .round εζ H Z inferInstance fun h ζ =>
  .round εg (B ζ) (Cg ζ) inferInstance fun y' c =>
  .round εQ (Fin κ → G) Qs inferInstance fun z q =>
  let W := Wk m.2.1 m.2.2.1 (ξ ω) (φ ω) y0 (P.θ ζ) (P.ψ s h ζ) y' P.mask
  let ok := fun i => m.2.2.2 i ∧ Chk m.2.1 W (P.g ζ c) (z + P.sh s h ζ y' c) i
  .ret (cl m.1 (P.ck1 m.1 s h ∧ P.ck2 s h ζ y' ∧ ∀ u ∈ P.pos q, ∃ i, m.2.1 i = u ∧ ok i)
    (Good m.2.1 m.2.2.1 κ a W ok))

theorem rbr_knowledge_form {a D' σ0 : ℕ} {εp εζ εg εQ : ℚ} (Wit : X → PG F R → Prop)
    (alive : St → H → PG F R → Prop)
    (hpin : ∀ (x : ι → F) v, PinOK G ξ φ x v κ a D' σ0 εp εg) (hθ : ∀ ζ, Gen F (P.θ ζ) D')
    (hmid : ∀ st ω y0 π, Red π → nrm κ π ≤ σ0 →
      Holds (fun s => ¬ Wit st π → ∀ h, P.ck1 st s h → alive s h π) (P.mid st ω y0))
    (h0 : 0 ≤ εζ) (hζ : ∀ s h π, Red π → nrm κ π ≤ σ0 → alive s h π →
      Pr (fun ζ => ∃ y', P.ck2 s h ζ y' ∧ Fit (P.θ ζ) (P.ψ s h ζ) y' π) ≤ εζ)
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => P.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (P.tree ι ξ φ a εp εζ εg εQ fun st acc good => acc → good (Wit st)) := by
  classical
  choose bad hbad H using hpin
  refine .round (fun m => bad m.2.1 m.2.2.1) (fun m => hbad _ _) ?_
  rintro ⟨st, x, v, live⟩ ω hω
  refine .round (fun _ _ => False) (fun _ => (Pr_false (by simp)).le) fun y0 _ _ => ?_
  obtain ⟨π, hr, hn, hγ⟩ := H x v ω hω y0
  refine (hmid st ω y0 π hr hn).bind fun s hs => ?_
  refine .round (fun h ζ => alive s h π ∧ ∃ y', P.ck2 s h ζ y' ∧ Fit (P.θ ζ) (P.ψ s h ζ) y' π)
    (fun h => ?_) fun h ζ hz => ?_
  · by_cases e : alive s h π
    · exact (Pr_mono fun _ k => k.2).trans (hζ s h π hr hn e)
    · rw [Pr_false fun _ k => e k.1]; exact h0
  refine .round _ (fun y' => (Pr_bij (P.hg ζ) _).le.trans
    (hγ _ _ (P.θ ζ) (P.ψ s h ζ) y' P.mask (hθ ζ))) fun y' c hc => ?_
  set W := Wk x v (ξ ω) (φ ω) y0 (P.θ ζ) (P.ψ s h ζ) y' P.mask
  let ok := fun z i => live i ∧ Chk x W (P.g ζ c) (z + P.sh s h ζ y' c) i
  refine .round (fun z q => (¬ ∃ E, Tr x E ∧ E.card = a ∧ ∀ i ∈ E, ok z i) ∧
    P.pos q ⊆ (univ.filter (ok z)).image x) (fun z => ?_) fun z q hq => .ret ?_
  · by_cases e : ∃ E, Tr x E ∧ E.card = a ∧ ∀ i ∈ E, ok z i
    · rw [Pr_false fun _ k => k.1 e]; exact hQ0
    · exact (Pr_mono fun _ k => k.2).trans (hQ _ (by convert few e))
  rintro ⟨a1, a2, a3⟩
  refine ⟨by_contra fun e => hq ⟨e, fun u hu => ?_⟩, fun E e1 e2 e3 => ?_⟩
  · obtain ⟨i, rfl, hi⟩ := a3 u hu
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
  · have k := not_not.1 fun k => hc ⟨_, E, e1, e2, fun i hi => (e3 i hi).2, k⟩
    exact ⟨π, hr, k.2.2, by_contra fun w => hz ⟨hs w h a1, y', a2, k.1⟩⟩

/-- **Completeness**: rows f of degree ≤ κ, mask rows of degree < κ. -/
theorem rbr_knowledge_complete {a : ℕ} {εp εζ εg εQ : ℚ} (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (ξ ω j) 2)
    (hθ : ∀ ζ, Gen F (P.θ ζ) 2) (x : ι → F) (hpos : ∀ q, ∀ u ∈ P.pos q, ∃ i, x i = u) (st0 : X)
    (f : R → F[X]) (hf : ∀ i, (f i).natDegree ≤ κ) (hm : P.mask (fun i => (f i).coeff κ) = 0)
    (hmid : ∀ ω y0, Wins (fun s => ∃ h, P.ck1 st0 s h ∧
      ∀ ζ, P.ck2 s h ζ (∑ i, P.ψ s h ζ i * aeval (P.θ ζ) (f i))) (P.mid st0 ω y0)) :
    Wins id (P.tree ι ξ φ a εp εζ εg εQ fun st acc _ => st = st0 ∧ acc) := by
  refine .round (st0, x, fun s i => (f i).eval (x s), fun _ => True) fun ω =>
    .round (fun j => ∑ i, φ ω j i * aeval (ξ ω j) (f i)) fun _ => (hmid ω _).bind ?_
  rintro s ⟨h, h1, h2⟩
  refine .round h fun ζ => .round (∑ i, P.ψ s h ζ i * aeval (P.θ ζ) (f i)) fun c => ?_
  choose c1 hc1 using fun j => quo_poly hκ (ξ ω j) (hξ ω j) (φ ω j) f hf
  obtain ⟨c2, hc2⟩ := quo_poly hκ _ (hθ ζ) (P.ψ s h ζ) f hf
  refine .round ((fun t => P.g ζ c ((fun j => c1 j t, c2 t), P.mask fun i => (f i).coeff t)) -
    P.sh s h ζ (∑ i, P.ψ s h ζ i * aeval (P.θ ζ) (f i)) c) fun q => .ret ⟨rfl, h1, h2 ζ, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := hpos q u hu
  refine ⟨i, hi, trivial, ?_⟩
  rw [sub_add_cancel]
  simp only [Chk, Wk, hc1, hc2, ← map_smul, ← map_sum]
  congr 1
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · have : (fun r => (f r).eval (x i)) = ∑ t : Fin κ, x i ^ (t : ℕ) • (fun r => (f r).coeff t) +
        x i ^ κ • fun r => (f r).coeff κ := by
      funext r
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hf r)), sum_range_succ, Finset.sum_range]
      simp [mul_comm]
    rw [this]
    simp [Prod.snd_sum, hm]
end SampledLists
#print axioms SampledLists.rbr_knowledge_form
#print axioms SampledLists.rbr_knowledge_complete
