import BeyondAlekhnovich.Conventions.Degrees
import BeyondAlekhnovich.UniformFactor.Absorb
import BeyondAlekhnovich.UniformFactor.Forms
import BeyondAlekhnovich.UniformFactor.Stack

/-!
# The gate pads and the input pads (Steps 1 and 2 of Lemma 12.3)
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared
set_option synthInstance.maxSize 2000

section
variable {I J X R C K κ ζ : Type}

/-- A matrix with one row for each horizontal strip `(j, x)`, read as a double family. -/
def ofStrips : (J × X → I × R × C → F2) →ₗ[F2] I → Fam J (X × R) C :=
  F2.linearMap (.mk' (fun M i j r c => M (j, r.1) (i, r.2, c)) fun _ _ => rfl)

theorem range_ofStrips [Fintype K] (L : J × X → K → F2) :
    LinearMap.range (ofStrips ∘ₗ leftMul L) = tuplesIn I (LinearMap.range (strips (R := R) (C := C) L)) := by
  rw [tuplesIn_range]
  apply le_antisymm <;> rintro _ ⟨W, rfl⟩
  · exact ⟨fun i k r c => W k (i, r, c), rfl⟩
  · exact ⟨fun k p => W p.1 k p.2.1 p.2.2, rfl⟩

/-- The two arms of a border, read as a double family. -/
def ofArms : (R → (I × J) × C → F2) × (C → (I × J) × R → F2) →ₗ[F2] I → Fam J R C :=
  F2.linearMap (.mk' (fun M i j r c => M.1 r ((i, j), c) + M.2 c ((i, j), r))
    fun _ _ => funext₂ fun _ _ => funext₂ fun _ _ => add_add_add_comm ..)

variable [Fintype J] [Fintype X] [Fintype R] [Fintype C] [Fintype κ] [Fintype ζ] {ρ ε : ℝ}

theorem ShortCoset.of_strips [Fintype I] [Fintype K] {t r : ℝ} {𝒜 : Submodule F2 (Fam J (X × R) C)}
    {F : I → Fam J (X × R) C} (list : ThinlySpanned ρ t 𝒜) (thin : Thin ε (Function.uncurry F)) (L : J × X → K → F2)
    (hr : (Fintype.card K : ℝ) ≤ r) :
    ShortCoset ρ t r ε (tuplesIn I 𝒜 ⊔ LinearMap.range (ofStrips ∘ₗ leftMul L)) F :=
  ⟨thin, 𝒜, _, list, ⟨K, inferInstance, L, hr, rfl⟩, by rw [tuplesIn_sup, range_ofStrips]⟩

namespace Shortened

/-- The left factor of a matrix with rows `α` whose rank is a fraction `ε` of their number. -/
abbrev Left (ε : ℝ) (α : Type) [Fintype α] : Type := α → Fin ⌊ε * Fintype.card α⌋₊ → F2

/-- Its right factor. -/
abbrev Right (ε : ℝ) (α β : Type) [Fintype α] : Type := Fin ⌊ε * Fintype.card α⌋₊ → β → F2

variable (J X R C ε) in
/-- The factors of `L ⋆ W + F` that all members have in common: `L` and the two arms of the border of `F`. -/
abbrev Lefts : Type := Left ε (J × X) × Left ε (X × R) × Left ε C

variable (I J X R C ε) in
/-- The other factors. -/
abbrev Rights : Type := Right ε (J × X) (I × R × C) × Right ε (X × R) ((I × J) × C) × Right ε C ((I × J) × X × R)

variable (I J X R C ε) in
/-- `L ⋆ W + F` as a bilinear function of its factors. -/
def product : Lefts J X R C ε →ₗ[F2] Rights I J X R C ε →ₗ[F2] I → Fam J (X × R) C :=
  F2.linearMap <| .mk' (fun P => (ofStrips ∘ₗ leftMul P.1).coprod (ofArms ∘ₗ (leftMul P.2.1).prodMap (leftMul P.2.2)))
    fun P P' => LinearMap.ext fun Q => by
      simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.prodMap_apply, Prod.fst_add, Prod.snd_add, map_add,
        LinearMap.add_apply, ← Prod.mk_add_mk]
      exact add_add_add_comm ..

variable [Fintype I]

/-- With uniform factors, the short family `W` is fresh and uniform. -/
theorem product_noise (hε : 0 ≤ ε) :
    ShortNoise ρ 0 (ε * Fintype.card (J × X)) ε (law fun p : _ × _ => product I J X R C ε p.1 p.2) := by
  have inner (α : Type) [Fintype α] : (Fintype.card (Fin ⌊ε * Fintype.card α⌋₊) : ℝ) ≤ ε * Fintype.card α := by
    rw [Fintype.card_fin]
    exact Nat.floor_le (by positivity)
  rw [law_prod]
  refine RandomCoset.bind _ fun P _ => ?_
  rw [law_prod']
  refine RandomCoset.bind _ fun Q _ => ?_
  show RandomCoset (law fun W => (ofStrips ∘ₗ leftMul P.1) W + ofArms (leftMul P.2.1 Q.1, leftMul P.2.2 Q.2)) _
  rw [law_eq_uniformCoset]
  exact .single ⟨⟨leftMul P.2.1 Q.1, leftMul P.2.2 Q.2, RankLE.of_factors P.2.1 Q.1 (inner _) fun _ _ => rfl,
    RankLE.of_factors P.2.2 Q.2 (inner _) fun _ _ => rfl, fun _ _ _ => rfl⟩,
    ⊥, _, .bot, ⟨_, inferInstance, P.1, inner _, rfl⟩, by rw [range_ofStrips, bot_sup_eq]⟩

/-- **Step 1.** A shortened double family is a gate pad. -/
theorem gate [DecidableEq I] {Z : ζ → I → Fam J (X × R) C} {A : κ → Fam J (X × R) C} {T : I → Fam J (X × R) C}
    (h : Shortened ρ ε Z A T) : ∃ ψ P Q, T = combine (Sum.elim Z (spread I A)) ψ + product I J X R C ε P Q := by
  obtain ⟨-, ψ, H, M, F, hM, ⟨F₁, F₂, h₁, h₂, arms⟩, eq⟩ := h
  obtain ⟨L, W, rfl⟩ := RankLE.exists_leftMul _ hM (Fintype.card_fin _).ge
  obtain ⟨P₁, Q₁, rfl⟩ := RankLE.exists_leftMul _ h₁ (Fintype.card_fin _).ge
  obtain ⟨P₂, Q₂, rfl⟩ := RankLE.exists_leftMul _ h₂ (Fintype.card_fin _).ge
  have lists : combine (Sum.elim Z (spread I A)) (Sum.elim ψ fun p => H p.1 p.2) =
      combine Z ψ + fun i => combine A (H i) :=
    (Fintype.sum_sum_type _).trans (congrArg _ (funext (combine_spread A fun p => H p.1 p.2)))
  refine ⟨Sum.elim ψ fun p => H p.1 p.2, (L, P₁, P₂), (W, Q₁, Q₂), ?_⟩
  funext i j r c
  rw [lists, eq, show F i j r c = _ from arms (i, j) r c, add_assoc]
  rfl

end Shortened
end

/-- Rerandomization turns a term `Λ(H)`, where `Λ` is public, into noise that is uniform on the image of `Λ`. -/
theorem CanLookUniform.rerandomize {k : ℕ → ℕ}
    {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module F2 (X n)] [∀ n, Bits (X n)] [hX : PolySpace X]
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [hV : PolySpace V]
    {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module F2 (W n)] [∀ n, Finite (W n)]
    {P : ∀ n, (Fin (k n) → V n) × X n → V n → Prop} {Q : ∀ n, Submodule F2 (V n) → V n → Prop} (h : CanLookUniform P)
    (hk : PolyBounded k) (Λ : ∀ n, X n → W n →ₗ[F2] V n) (hΛ : ∀ n H, DegLE (fun π => Λ n π H) 1)
    (step : ∀ n π T, P n π T → ∃ ψ H F, T = combine π.1 ψ + (Λ n π.2 H + F) ∧ Q n (LinearMap.range (Λ n π.2)) F) :
    HasCosetPad k Q := by
  obtain ⟨μ, looks, form⟩ := h
  have := PolyCard.fin hk; have := hV.linear
  choose! ψ H F split goal using step
  refine ⟨fun n => (μ n).bind fun x => law fun H' => Λ n x.1.2 H' + (x.2 - combine x.1.1 (ψ n x.1 x.2)),
    ⟨fun n => (μ n).bind fun x => law fun H' => (x.1.1, ψ n x.1 x.2, Λ n x.1.2 H' + (x.2 - combine x.1.1 (ψ n x.1 x.2))),
      fun n => Law.ext' fun _ => rfl, ?_⟩, form.mono fun n form => .bind _ fun x hx => ?_⟩
  · have masked : LooksUniformGiven fun n => (unif (W n)).bind fun H' => (μ n).map fun x => (x.1.1, x.2 + Λ n x.1.2 H') :=
      .bind _ fun H' _ => looks.transform (fun _ π => π.1) (fun n π => Λ n π.2 (H' n)) (fun _ => .id)
        (fun _ => degLE_of_affine IsAffine.id.fst) (fun n => (hΛ n (H' n)).comp_affine IsAffine.id.snd)
        (.of_forall fun _ => Function.surjective_id)
    refine masked.of_eq fun n => Law.ext' fun φ => ?_
    have cancel (a b c : V n) : a + (b + (c - a)) = c + b := by abel
    simp only [Law.ex_map, Law.ex_bind, ex_law, cancel]
    exact Law.ex_comm ..
  · rw [law_eq_uniformCoset, sub_eq_of_eq_add' (split n _ _ (form x hx)), uniformCoset_shift (LinearMap.mem_range_self ..)]
    exact .single (goal n _ _ (form x hx))

/-- Before absorbing, the noise is uniform on the span of the list `A`, and contains a narrow matrix `M` of strips. -/
theorem exists_first_pad {h d x p m c : ℕ} {I : Index h} {J : Index d} {X : Index x} {R : Index p} {C : Index m}
    {κ : Index c} {ρ ε : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n)
    (shortened : CanLookUniform fun n (π : (Fin n → I n → Fam (J n) (X n × R n) (C n)) × (κ n → Fam (J n) (X n × R n) (C n))) =>
      Shortened (ρ n) (ε n) π.1 π.2) :
    HasCosetPad (V := fun n => I n → Fam (J n) (X n × R n) (C n)) (fun n => n) fun n S E =>
      ∃ (𝒜 : Submodule F2 (Fam (J n) (X n × R n) (C n))) (M : J n × X n → I n × R n × C n → F2)
        (F : I n → Fam (J n) (X n × R n) (C n)), ThinlySpanned (ρ n) (Fintype.card (κ n) * ρ n) 𝒜 ∧ Narrow (ε n) M ∧
        Thin (ε n) (Function.uncurry F) ∧ S = tuplesIn (I n) 𝒜 ∧ E = ofStrips M + F := by
  refine CanLookUniform.rerandomize (k := fun n => n) (X := fun n => κ n → Fam (J n) (X n × R n) (C n))
    (V := fun n => I n → Fam (J n) (X n × R n) (C n)) (W := fun n => I n → κ n → F2) shortened .id
    (fun n A => (Fintype.linearCombination F2 A).compLeft (I n)) (fun _ H => degLE_combinations (degLE_of_affine .id) H) ?_
  rintro n π T ⟨thin, ψ, H, M, F, hM, hF, eq⟩
  refine ⟨ψ, H, ofStrips M + F, ?_, _, M, F, .of_list (hρ n) thin, hM, hF, range_combinations π.2, rfl⟩
  funext i j r c
  rw [eq, add_assoc, add_assoc]
  rfl

/-- **Step 2.** A shortened double family gives an input pad in whose noise the short family is uniform. -/
theorem exists_input_pad (hard : Assumption) (θ : ℕ) : ∃ k, ∀ {h d x p m c : ℕ} {I : Index h} {J : Index d} {X : Index x}
    {R : Index p} {C : Index m} {κ : Index c} {ρ ε : ℕ → ℝ} (u : ℕ), 4 ≤ u → d + x ≤ u + θ → (∀ n, 0 ≤ ρ n) →
    (∀ᶠ n : ℕ in atTop, ε n * (n : ℝ) ^ (d + x) ≤ (n : ℝ) ^ u) →
    (CanLookUniform fun n (π : (Fin n → I n → Fam (J n) (X n × R n) (C n)) × (κ n → Fam (J n) (X n × R n) (C n))) =>
      Shortened (ρ n) (ε n) π.1 π.2) →
    HasCosetPad (V := fun n => I n → Fam (J n) (X n × R n) (C n)) (· ^ k) fun n =>
      ShortCoset (ρ n) (Fintype.card (κ n) * ρ n) ((n : ℝ) ^ (u + 1)) (ε n) := by
  obtain ⟨a, absorbing⟩ := absorb hard θ
  obtain ⟨k, hk⟩ := polyBounded_iff_eventually.1 (PolyBounded.id.add (PolyBounded.id.pow a))
  refine ⟨k, ?_⟩
  intro h d x p m c I J X R C κ ρ ε u hu rows hρ small shortened
  obtain ⟨noise, pad, form⟩ := absorbing (V := fun n => I n → Fam (J n) (X n × R n) (C n)) (J.prod X)
    (β := fun n => I n × R n × C n) (fun n => ofStrips (I := I n) (J := J n) (X := X n) (R := R n) (C := C n)) u
    (Q := fun n => ShortCoset (ρ n) (Fintype.card (κ n) * ρ n) ((n : ℝ) ^ (u + 1)) (ε n)) hu rows .id
    (exists_first_pad hρ shortened) (by
      filter_upwards [small] with n small
      rintro _ _ ⟨𝒜, M, F, list, hM, hF, rfl, rfl⟩
      exact ⟨M, F, RankLE.mono hM (by simpa [pow_add] using small), rfl, fun L => ShortCoset.of_strips list hF L (by simp)⟩)
  exact ⟨noise, pad.mono (PolyBounded.id.pow k) hk, form⟩

end BeyondAlekhnovich
