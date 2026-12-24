import OneHardCode.Rules.Near
import OneHardCode.Rules.Draws

/-!
# Pseudorandomness given public information

The paper's hybrid arguments all take the form of one chain rule, `Pseudorandom.chain`: a list is pseudorandom if each entry is
pseudorandom given the later ones. For one entry, fix all coins except those of one sample (`fix_left`, `fix_right`,
`fix_others`), and use that sample as a one-time pad.
-/

noncomputable section
namespace OneHardCode
open Complexity

variable {Ω Ω' A A' B V W : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup V] [AddCommGroup W]
  [Finite V] [Finite W]

/-- The random variable `Y` is pseudorandom given `σ`. -/
def Pseudorandom (ε : ℝ) (μ : Law Ω) (σ : Ω → A) (Y : Ω → V) : Prop :=
  Near ε (μ.map fun ω => (σ ω, Y ω)) (μ.bind fun ω => law fun U : V => (σ ω, U))

namespace Pseudorandom
variable {ε ε' : ℝ} {μ : Law Ω} {μ' : Law Ω'} {σ : Ω → A} {Y : Ω → V}

theorem near (h : Pseudorandom ε μ σ Y) :
    Near ε (μ.map fun ω => (σ ω, Y ω)) ((μ.map σ).prod (unif V)) := h

theorem nonneg (h : Pseudorandom ε μ σ Y) : 0 ≤ ε := h.near.nonneg

theorem mono (h : Pseudorandom ε μ σ Y) (le : ε ≤ ε') : Pseudorandom ε' μ σ Y := h.near.mono le

theorem congr {σ' : Ω → A} {Y' : Ω → V} (h : Pseudorandom ε μ σ Y) (hσ : ∀ ω ∈ μ.support, σ' ω = σ ω)
    (hY : ∀ ω ∈ μ.support, Y' ω = Y ω) : Pseudorandom ε μ σ' Y' :=
  Near.congr h (μ.map_congr_support fun ω hω => by rw [hσ ω hω, hY ω hω])
    (μ.bind_congr_support fun ω hω => by rw [hσ ω hω])

/-- A hybrid step: `Y` may be replaced by a uniform element in any affine function of `σ` and `Y`. -/
theorem replace (h : Pseudorandom ε μ σ Y) (F : Ω → V → B)
    (hF : AffineIn (fun p : Ω × V => (σ p.1, p.2)) fun p => F p.1 p.2 := by affine) :
    Near ε (μ.map fun ω => F ω (Y ω)) (μ.bind fun ω => law (F ω)) := by
  obtain ⟨ℓ, c, hF⟩ := hF
  obtain rfl : F = fun ω U => ℓ (σ ω, U) + c := funext fun ω => funext fun U => hF (ω, U)
  exact h.near.map fun x => ℓ x + c

/-- The rule (Marginal): only the joint law matters, and only up to indistinguishability. -/
theorem of_near {σ' : Ω' → A} {Y' : Ω' → V} (h' : Pseudorandom ε' μ' σ' Y')
    (h : Near ε (μ.map fun ω => (σ ω, Y ω)) (μ'.map fun ω => (σ' ω, Y' ω))) : Pseudorandom (2 * ε + ε') μ σ Y :=
  ((h.trans h').trans (h.symm.process' (unif V) fun x U => (x.1, U))).mono (by linarith)

theorem of_eq {σ' : Ω' → A} {Y' : Ω' → V} (h' : Pseudorandom ε μ' σ' Y')
    (h : (μ.map fun ω => (σ ω, Y ω)) = μ'.map fun ω => (σ' ω, Y' ω)) : Pseudorandom ε μ σ Y :=
  (h'.of_near (.of_eq le_rfl h)).mono (by simp)

/-- A pseudorandom element masks whatever is affine in the public information. -/
theorem mask {σ' : Ω → A'} {Y' : Ω → W} (h : Pseudorandom ε μ σ Y) (π : V →+ W) (onto : Function.Surjective π)
    (g : Ω → W) (hY : ∀ ω, Y' ω = π (Y ω) + g ω) (hg : AffineIn σ g := by affine) (hσ : AffineIn σ σ' := by affine) :
    Pseudorandom ε μ σ' Y' := by
  obtain rfl := funext hY
  refine (h.replace fun ω U => (σ' ω, π U + g ω)).congr rfl (μ.bind_congr fun ω => ?_)
  exact (law_comp (law_of_surjective π onto) fun U => (σ' ω, U + g ω)).trans (law_comp (law_add_right _) _)

theorem add {σ' : Ω → A'} {Y' : Ω → V} (h : Pseudorandom ε μ σ Y) (g : Ω → V) (hY : ∀ ω, Y' ω = Y ω + g ω)
    (hg : AffineIn σ g := by affine) (hσ : AffineIn σ σ' := by affine) : Pseudorandom ε μ σ' Y' :=
  h.mask (.id V) Function.surjective_id g hY hg hσ

theorem given {σ' : Ω → A'} (h : Pseudorandom ε μ σ Y) (hσ : AffineIn σ σ' := by affine) : Pseudorandom ε μ σ' Y :=
  h.add (fun _ => 0) (fun _ => (add_zero _).symm) (.const 0) hσ

theorem image (h : Pseudorandom ε μ σ Y) (π : V →+ W) (onto : Function.Surjective π) :
    Pseudorandom ε μ σ fun ω => π (Y ω) :=
  h.mask π onto (fun _ => 0) fun _ => (add_zero _).symm

/-- A variable that is uniform, whatever the sample that determines `σ`. -/
theorem of_uniform (μ : Law Ω) (σ : Ω → A) {Y : Ω × Ω' → V} (h : ∀ ω ∈ μ.support, (μ'.map fun ω' => Y (ω, ω')) = unif V) :
    Pseudorandom 0 (μ.prod μ') (fun p => σ p.1) Y :=
  Near.of_eq le_rfl (μ.bind_congr_support (f := fun ω => μ'.map fun ω' => (σ ω, Y (ω, ω')))
    (g := fun ω => μ'.bind fun _ => law fun U : V => (σ ω, U)) fun ω hω =>
    (congrArg (Law.map · fun U : V => (σ ω, U)) (h ω hω)).trans (μ'.bind_const _).symm)

/-! ## Fixing coins -/

theorem bind (coins : Law Ω') {μ : Ω' → Law Ω} (h : ∀ c ∈ coins.support, Pseudorandom ε (μ c) σ Y) :
    Pseudorandom ε (coins.bind μ) σ Y := Near.bind coins h

theorem fix_left {σ : Ω × Ω' → A} {Y : Ω × Ω' → V}
    (h : ∀ ω ∈ μ.support, Pseudorandom ε μ' (fun ω' => σ (ω, ω')) fun ω' => Y (ω, ω')) :
    Pseudorandom ε (μ.prod μ') σ Y := Near.bind μ h

theorem fix_right {σ : Ω × Ω' → A} {Y : Ω × Ω' → V}
    (h : ∀ ω' ∈ μ'.support, Pseudorandom ε μ (fun ω => σ (ω, ω')) fun ω => Y (ω, ω')) :
    Pseudorandom ε (μ.prod μ') σ Y := by
  rw [← Law.prod_map_swap]
  exact Near.bind μ' h

/-- Coins can be fixed beside a common public part, which stays random. -/
theorem bind_right {Ω'' : Type} (coins : Law Ω'') {μ' : Ω'' → Law Ω'} {σ : Ω × Ω' → A} {Y : Ω × Ω' → V}
    (h : ∀ c ∈ coins.support, Pseudorandom ε (μ.prod (μ' c)) σ Y) : Pseudorandom ε (μ.prod (coins.bind μ')) σ Y := by
  rw [← Law.bind_prod_right]
  exact bind coins h

/-- Of many independent samples, fix all but one. -/
theorem fix_others {ι : Type} [Finite ι] [DecidableEq ι] {Ω : ι → Type} {μ : ∀ i, Law (Ω i)} {σ : (∀ i, Ω i) → A}
    {Y : (∀ i, Ω i) → V} (i : ι) (h : ∀ x ∈ (Law.pi μ).support,
      Pseudorandom ε (μ i) (fun ω => σ (Function.update x i ω)) fun ω => Y (Function.update x i ω)) :
    Pseudorandom ε (Law.pi μ) σ Y := by
  rw [← Law.pi_resample_one μ i]
  exact bind _ h

/-! ## The chain rule -/

theorem pair {Z : Ω → W} (hY : Pseudorandom ε μ σ Y) (hZ : Pseudorandom ε' μ (fun ω => (σ ω, Y ω)) Z) :
    Pseudorandom (ε' + ε) μ σ fun ω => (Y ω, Z ω) :=
  ((hZ.replace fun ω U => (σ ω, Y ω, U)).trans (hY.near.process' (unif W) fun x U => (x.1, x.2, U))).congr rfl
    (μ.bind_congr fun ω => (law_prod fun U : V × W => (σ ω, U)).symm)

/-- A list is pseudorandom if each entry is pseudorandom given the other entries of the same or a higher level. -/
theorem chain {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Ω → ι → V} (level : ι → ℕ)
    (h : ∀ i, Pseudorandom ε μ (fun ω => (σ ω, fun j => if j ≠ i ∧ level i ≤ level j then Y ω j else 0)) fun ω => Y ω i) :
    Pseudorandom (Fintype.card ι * ε) μ σ Y := by
  suffices ∀ S : Finset ι, (∀ i ∈ S, ∀ j ∉ S, level i ≤ level j) → Near (S.card * ε) (μ.map fun ω => (σ ω, Y ω))
      ((unif (ι → V)).bind fun U => μ.map fun ω => (σ ω, fun i => if i ∈ S then U i else Y ω i)) by
    refine (this Finset.univ (by simp)).congr rfl ?_
    simp only [Finset.mem_univ, ite_true]
    exact Law.bind_comm _ _ _
  intro S
  induction S using Finset.strongInduction with | _ S ih => ?_
  intro lower
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact .of_eq (by simp) (by simp)
  obtain ⟨i, hi, top⟩ := S.exists_max_image level ne
  have before := ih (S.erase i) (Finset.erase_ssubset hi) fun a ha j hj => by
    by_cases e : j = i
    · exact e ▸ top a (Finset.mem_of_mem_erase ha)
    · exact lower a (Finset.mem_of_mem_erase ha) j fun m => hj (Finset.mem_erase.2 ⟨e, m⟩)
  rw [← Finset.card_erase_add_one hi, Nat.cast_succ, add_mul, one_mul]
  have step := Near.bind (unif (ι → V)) fun U _ => (h i).replace
    (fun ω y => (σ ω, fun j => if j = i then y else if j ∈ S then U j else if j ≠ i ∧ level i ≤ level j then Y ω j else 0))
    ((AffineIn.refl _).map (φ := fun x : (A × (ι → V)) × V => (x.1.1, fun j => if j = i then x.2 else if j ∈ S then U j else x.1.2 j))
      (by affine))
  refine before.trans (step.congr (Law.bind_congr _ fun U => μ.map_congr fun ω => ?_) ?_)
  · refine Prod.ext rfl (funext fun j => ?_)
    by_cases e : j = i <;> by_cases m : j ∈ S <;> simp [e, m, lower i hi j]
  · conv_rhs => rw [unif_pi, ← Law.pi_resample_one _ i, ← unif_pi, Law.bind_bind]
    refine Law.bind_congr _ fun U => (Law.bind_comm _ _ _).trans ((unif V).bind_congr fun y => μ.map_congr fun ω => ?_)
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases e : j = i
    · subst e; simp [hi]
    · by_cases m : j ∈ S <;> simp [e, m, lower i hi j]

/-- One link of the chain: the pseudorandom `Y` is a summand of entry `i`, and does not occur in the later entries. -/
theorem link {ι : Type} [DecidableEq ι] {σ' : Ω → A'} (h : Pseudorandom ε μ σ Y) (Θ : Ω → ι → V) (level : ι → ℕ) (i : ι)
    (rest : Ω → ι → V) (split : ∀ ω j, level i ≤ level j → Θ ω j = (if j = i then Y ω else 0) + rest ω j)
    (hrest : AffineIn σ rest) (hσ : AffineIn σ σ') :
    Pseudorandom ε μ (fun ω => (σ' ω, fun j => if j ≠ i ∧ level i ≤ level j then Θ ω j else 0)) fun ω => Θ ω i := by
  have entry (j : ι) : AffineIn σ fun ω => rest ω j := hrest.additive (· j) fun _ _ => rfl
  refine h.add (fun ω => rest ω i) (fun ω => by simpa using split ω i le_rfl) (entry i) (hσ.pair (.pi fun j => ?_))
  exact .ite _ (fun hj => (entry j).congr fun ω => by simpa [hj.1] using split ω j hj.2) fun _ => .const 0

/-- The converse of the chain rule. -/
theorem snd {Z : Ω → W} (h : Pseudorandom ε μ σ fun ω => (Y ω, Z ω)) :
    Pseudorandom (2 * ε) μ (fun ω => (σ ω, Y ω)) Z := by
  have ideal := of_uniform (μ' := unif W) (μ.prod (unif V)) (fun p => (σ p.1, p.2)) (Y := Prod.snd) fun _ _ => rfl
  refine (ideal.of_near ((h.replace fun ω U => ((σ ω, U.1), U.2)).congr rfl ?_)).mono (by simp)
  exact μ.bind_congr fun ω => law_prod _

/-- A pseudorandom element can be substituted for a uniform one. The new public information `τ` may be any function that is
affine in each of the old ones. -/
theorem subst {σ' : Ω' → A'} {Y' : Ω' → W} (f : Ω → W → V) (τ : Ω → Ω' → B)
    (h : Pseudorandom ε (μ.prod (unif W)) (fun p => σ p.1) fun p => f p.1 p.2) (h' : Pseudorandom ε' μ' σ' Y')
    (hf : ∀ ω, Affine (f ω) := by affine) (left : ∀ ω', AffineIn σ fun ω => τ ω ω' := by affine)
    (right : ∀ ω, AffineIn σ' fun ω' => τ ω ω' := by affine) :
    Pseudorandom (ε' + ε) (μ.prod μ') (fun p => τ p.1 p.2) fun p => f p.1 (Y' p.2) := by
  have one := Near.bind μ fun ω _ => h'.replace (fun ω' U => (τ ω ω', f ω U))
    (.pair ((right ω).through Prod.fst (by affine)) ((hf ω).through Prod.snd (by affine)))
  have two := Near.bind μ' fun ω' _ => (h.given ((left ω').comap Prod.fst)).near
  exact one.trans (two.congr (by reorder) (by reorder))

/-- Many samples with a common public part are jointly pseudorandom. -/
theorem iid {Y : Ω → Ω' → V} (h : Pseudorandom ε (μ.prod μ') (fun p => σ p.1) fun p => Y p.1 p.2) (ι : Type) [Fintype ι]
    (hY : ∀ ω', AffineIn σ fun ω => Y ω ω' := by affine) :
    Pseudorandom (Fintype.card ι * ε) (μ.prod (μ'.iid ι)) (fun p => σ p.1) fun p i => Y p.1 (p.2 i) := by
  classical
  refine chain (fun _ => 0) fun i => ?_
  rw [Law.iid, ← Law.pi_resample_one _ i]
  refine bind_right _ fun x _ => ?_
  have step := h.given (σ' := fun p => (σ p.1, fun j => if j ≠ i then Y p.1 (x j) else 0))
    (AffineIn.comap (σ := σ) (f := fun ω => (σ ω, fun j => if j ≠ i then Y ω (x j) else 0)) (by affine) Prod.fst)
  refine step.of_eq (μ.bind_congr fun ω => μ'.map_congr fun ω' => ?_)
  simp +contextual

end Pseudorandom

/-- With uniform public information, "pseudorandom given" means that the pair looks uniform. -/
theorem pseudorandom_iff_near_unif [Finite A] {ε : ℝ} {μ : Law Ω} {σ : Ω → A} {Y : Ω → V}
    (hσ : μ.map σ = unif A) : Pseudorandom ε μ σ Y ↔ Near ε (μ.map fun ω => (σ ω, Y ω)) (unif _) := by
  rw [← unif_prod_unif, ← hσ]
  rfl

/-- Pseudorandom given nothing. -/
theorem pseudorandom_unit_iff {ε : ℝ} {μ : Law Ω} {Y : Ω → V} :
    Pseudorandom ε μ (fun _ => (0 : F2)) Y ↔ Near ε (μ.map Y) (unif V) :=
  ⟨fun h => (h.replace fun _ U => U).congr rfl (μ.bind_const _),
    fun h => (h.map fun U => ((0 : F2), U)).congr rfl (μ.bind_const _).symm⟩

theorem Pseudorandom.near_unif {ε : ℝ} {μ : Law Ω} {σ : Ω → A} {Y : Ω → V} (h : Pseudorandom ε μ σ Y) :
    Near ε (μ.map Y) (unif V) := pseudorandom_unit_iff.1 h.given

end OneHardCode
