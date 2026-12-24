import PlainMinRank.Generator.Program.Operators
import PlainMinRank.Generator.Program.Ingredients

/-!
# The mask for one step (Lemma 23.4)

A mask is a pseudorandom array for each value `y` of a symbol. Up to noise, they are all images of one secret array, under public
operators that depend on `y`. It is made by substituting three pads into one another. The outer one supplies the many members of
the array. The middle one makes the secret the identity on the coordinates that earlier operators act on. The inner one has the
two-sided form, so that one secret serves for all `y`.
-/

noncomputable section
namespace PlainMinRank.Program
open Complexity Matrix Tests
open scoped Kronecker

/-! ## The three pads (Steps 1 to 3) -/

variable {𝒟 : Tests} {ε : ℝ}

/-- The rule (Uniform-secret). -/
theorem uniform_secret {Ω A V W : Type} [AddCommGroup A] [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W] {μ : Law Ω}
    {σ : Ω → A} (Λ : Ω → W → V) (s : Ω → W) (E : Ω → V) (h : 𝒟.Pseudorandom ε μ σ fun ω => Λ ω (s ω) + E ω)
    (linear : ∀ ω x y, Λ ω (x + y) = Λ ω x + Λ ω y) (hΛ : ∀ x, AffineIn σ fun ω => Λ ω x := by affine) :
    𝒟.Pseudorandom ε (μ.prod (unif W)) (fun p => σ p.1) fun p => Λ p.1 p.2 + E p.1 := by
  have shifted : 𝒟.Pseudorandom ε (μ.prod (unif W)) (fun p => σ p.1) fun p => Λ p.1 (s p.1 + p.2) + E p.1 :=
    .fix_right fun x _ => h.add _ (fun ω => by rw [linear, add_right_comm]) (hΛ x) (.refl _)
  refine shifted.of_eq ?_
  to_expectations
  match_sample ω
  conv_lhs => rw [← law_add_left (s ω)]
  rfl

/-- The outer and the middle pad, with a uniform secret and any index sets that are small enough. -/
theorem shortForm_reindex {i j K H l θ : ℕ} (h : 𝒟.ShortForm ε i j K H l θ) (I J P : Type) [Fintype I] [Fintype J]
    [Fintype P] (samples : Fintype.card I ≤ i) (members : Fintype.card J ≤ j) (side : Fintype.card P = H) :
    ∃ (Ω : Type) (μ : Law Ω) (Γ : Ω → Fin K → J → Mat l l) (E : Ω → I → J → Matrix (P × Fin l) (P × Fin l) F2),
      (∀ ω i, E ω i ∈ compression θ θ) ∧ 𝒟.Pseudorandom ε (μ.prod (unif (I → Fin K → Matrix P P F2))) (fun p => Γ p.1)
        fun p i j => ∑ f, p.2 i f ⊗ₖ Γ p.1 f j + E p.1 i j := by
  obtain ⟨Ω, μ, Γ, U, E, small, h⟩ := h
  obtain ⟨eI⟩ : Nonempty (I ↪ Fin i) := Function.Embedding.nonempty_of_card_le (by simpa using samples)
  obtain ⟨eJ⟩ : Nonempty (J ↪ Fin j) := Function.Embedding.nonempty_of_card_le (by simpa using members)
  have eP : P ≃ Fin H := Fintype.equivOfCardEq (by simpa using side)
  let e := (eP.prodCongr (.refl (Fin l))).toEmbedding
  choose lift eq using Noise.restrict_onto eJ e e
  have kept := (h.image (.mk' (fun T i => Noise.restrict eJ e e (T (eI i))) fun _ _ => rfl) fun T =>
    ⟨fun i => lift (Function.extend eI T 0 i), funext fun i => (eq _).trans (eI.injective.extend_apply T 0 i)⟩).given
      (σ' := fun ω f j => Γ ω f (eJ j))
  refine ⟨Ω, μ, fun ω f j => Γ ω f (eJ j), fun ω i => Noise.restrict eJ e e (E ω (eI i)),
    fun ω i => submatrix_mem_compression (small ω (eI i)) eJ e e,
    uniform_secret (fun ω (U : I → Fin K → Matrix P P F2) i j => ∑ f, U i f ⊗ₖ Γ ω f (eJ j))
      (fun ω i f => (U ω (eI i) f).submatrix eP eP) (fun ω i => Noise.restrict eJ e e (E ω (eI i)))
      (kept.congr (fun _ _ => rfl) fun ω _ => ?_) (fun ω x y => ?_) fun U => ?_⟩
  · ext i j x y
    refine congrArg (· + E ω (eI i) (eJ j) (e x) (e y)) (?_ : (∑ f, (U ω (eI i) f).submatrix eP eP ⊗ₖ Γ ω f (eJ j)) x y =
      (∑ f, U ω (eI i) f ⊗ₖ Γ ω f (eJ j)) (e x) (e y))
    rw [Matrix.sum_apply, Matrix.sum_apply]
    rfl
  · funext i j
    simp only [Pi.add_apply, add_kronecker, Finset.sum_add_distrib]
  · exact AffineIn.map (φ := fun (Γ : Fin K → J → Mat l l) i j => ∑ f, U i f ⊗ₖ Γ f j) (.refl _) (by affine)

/-- Independent samples of the inner pad. Their secrets `X` and their noise `E` are chosen as functions of the samples. -/
theorem twoSidedForm_samples {K z h l θ : ℕ} (form : 𝒟.TwoSidedForm ε K z h l θ) (n : ℕ) :
    ∃ (Ω : Type) (μ : Law Ω) (a : Fin K → Bool × Fin z → Mat h h)
      (X : Ω → Fin n → Bool × Fin z → Matrix (Fin h × Fin l) (Fin h × Fin l) F2)
      (E : Ω → Fin n → Fin K → Matrix (Fin h × Fin l) (Fin h × Fin l) F2), (∀ ω f, E ω f ∈ compression θ θ) ∧
      𝒟.Pseudorandom (n * ε) μ (fun _ => (0 : F2))
        fun ω f f' => ∑ e, sided e.1 (a f' e ⊗ₖ (1 : Mat l l)) (X ω f e) + E ω f f' := by
  obtain ⟨right, left, μ, near, form⟩ := form
  let a (f' : Fin K) (e : Bool × Fin z) := bif e.1 then left f' e.2 else right f' e.2
  have (T : _) : ∃ X : Bool × Fin z → _, ∃ E ∈ compression θ θ,
      T ∈ μ.support → (fun f' => ∑ e, sided e.1 (a f' e ⊗ₖ (1 : Mat l l)) (X e) + E f') = T := by
    by_cases hT : T ∈ μ.support
    · obtain ⟨X, X', E, hE, eq⟩ := form T hT
      exact ⟨fun e => bif e.1 then X' e.2 else X e.2, E, hE, fun _ => funext fun f' => by
        simp [eq, a, Fintype.sum_prod_type, Finset.sum_add_distrib, add_comm]⟩
    · exact ⟨0, 0, zero_mem_compression, fun h => (hT h).elim⟩
  choose X E small eq using this
  exact ⟨_, μ.iid (Fin n), a, fun T f => X (T f), fun T f => E (T f), fun _ _ => small _,
    (pseudorandom_unit_iff (Y := fun T => T) |>.2 (by simpa [← unif_pi] using Near.pi fun _ : Fin n => near)).congr
      (fun _ _ => rfl) fun T hT => funext fun f => eq _ (Law.mem_support_pi.1 hT f)⟩

/-! ## Masks -/

variable {Y U Z J P P' : Type}

/-- The public operators, the secret part and the noise of a mask. The arrays are indexed by `U`. -/
structure Mask (Y U Z J P : Type) where
  O : Y → Operator Z P
  X : U → Tuple Z J P
  E : Y → U → Tuple Z J P

/-- The array that masks the result for the symbol `y`. -/
def Mask.value [Fintype Z] [Fintype P] (m : Mask Y U Z J P) (y : Y) (u : U) : Tuple Z J P := act (m.O y) (m.X u) + m.E y u

/-- The secret part commutes with `𝒜`, the operators lie in `𝒜'`, and the noise has inner dimensions `θ`. -/
structure Mask.Fits [Fintype P] [DecidableEq P] (m : Mask Y U Z J P) (𝒜 𝒜' : Subalgebra F2 (Matrix P P F2)) (θ : ℕ) : Prop where
  mem : ∀ y e e', m.O y e e' ∈ 𝒜'
  commutes : ∀ A ∈ 𝒜, ∀ u e j, A * m.X u e j = m.X u e j * A
  noise : ∀ y e, (fun c : U × J => m.E y c.1 e c.2) ∈ compression θ θ

instance [Finite Z] [Finite J] [Finite P] : Finite (Tuple Z J P) := inferInstance

/-- There is a random mask of that kind whose arrays look uniform, given its operators. -/
def HasMask [Fintype P] [DecidableEq P] (𝒟 : Tests) (ε : ℝ) (Y U Z J : Type) [Fintype Y] [Fintype U] [Fintype Z] [Fintype J]
    (𝒜 𝒜' : Subalgebra F2 (Matrix P P F2)) (θ : ℕ) : Prop :=
  ∃ μ : Law (Mask Y U Z J P), (∀ m ∈ μ.support, m.Fits 𝒜 𝒜' θ) ∧ 𝒟.Pseudorandom ε μ (fun m => m.O) fun m => m.value

/-! ## Multiplying out (Step 4) -/

/-- Renames the rows and the columns. -/
def rename (w : P ≃ P') : Matrix P' P' F2 ≃+ Matrix P P F2 := (reindexAddEquiv F2 w w).symm

theorem sum_kronecker {ι : Type} (s : Finset ι) (A : ι → Matrix P P F2) (B : Matrix P' P' F2) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := (kroneckerBilinear (R := F2)).map_sum₂ s A B

variable [Fintype P] [Fintype P']

theorem sided_rename (w : P ≃ P') (left : Bool) (A B : Matrix P' P' F2) :
    sided left (rename w A) (rename w B) = rename w (sided left A B) := by
  cases left <;> exact submatrix_mul_equiv _ _ _ w _

theorem sided_kronecker (left : Bool) (A X : Matrix P P F2) (B X' : Matrix P' P' F2) :
    sided left (A ⊗ₖ B) (X ⊗ₖ X') = sided left A X ⊗ₖ sided left B X' := by cases left <;> simp [mul_kronecker_mul]

theorem sided_one_left [DecidableEq P] (left : Bool) (X : Matrix P P F2) : sided left 1 X = X := by cases left <;> simp

theorem sided_one_right [DecidableEq P] (left : Bool) (A : Matrix P P F2) : sided left A 1 = A := by cases left <;> simp

/-- One sample of each pad, on the coordinates `P₁`, `P₂` and `P₃` respectively. The outer pad has the public matrices `Γ`, the
middle one `Γ'`, and the inner one the fixed multipliers `α` and the secret `X`. -/
structure ThreePads (Y U Z J F F' P₁ P₂ P₃ : Type) where
  Γ : F → U × J → Matrix P₁ P₁ F2
  E₁ : Y × Bool × Z → U × J → Matrix ((P₃ × P₂) × P₁) ((P₃ × P₂) × P₁) F2
  Γ' : F' → Y × Bool × Z → Matrix P₂ P₂ F2
  E₂ : F → Y × Bool × Z → Matrix (P₃ × P₂) (P₃ × P₂) F2
  α : F' → Bool × Z → Matrix P₃ P₃ F2
  X : F → Bool × Z → Matrix P₃ P₃ F2
  E₃ : F → F' → Matrix P₃ P₃ F2

namespace ThreePads
variable {F F' P₁ P₂ P₃ : Type} [Fintype F] [Fintype F'] [DecidableEq P₁] [DecidableEq P₂] (p : ThreePads Y U Z J F F' P₁ P₂ P₃)
  (w : P ≃ (P₃ × P₂) × P₁)

/-- The mask that the three pads make. The symbol `y` occurs in the operators and in the noise, but not in the secret part. -/
def mask : Mask Y U Z J P where
  O y e e' := ∑ f', rename w ((p.α f' e' ⊗ₖ p.Γ' f' (y, e)) ⊗ₖ (1 : Matrix P₁ P₁ F2))
  X u e j := ∑ f, rename w ((p.X f e ⊗ₖ (1 : Matrix P₂ P₂ F2)) ⊗ₖ p.Γ f (u, j))
  E y u e j := rename w (∑ f, (∑ f', p.E₃ f f' ⊗ₖ p.Γ' f' (y, e) + p.E₂ f (y, e)) ⊗ₖ p.Γ f (u, j) + p.E₁ (y, e) (u, j))

variable [Fintype P₁] [Fintype P₂] [Fintype P₃]

/-- Its value is the outer pad, with the middle pad as its secret, with the inner pad as its secret. -/
theorem value_mask [Fintype Z] (y u e j) : (p.mask w).value y u e j =
    rename w (∑ f, (∑ f', (∑ e', sided e'.1 (p.α f' e') (p.X f e') + p.E₃ f f') ⊗ₖ p.Γ' f' (y, e) + p.E₂ f (y, e)) ⊗ₖ
      p.Γ f (u, j) + p.E₁ (y, e) (u, j)) := by
  simp only [Mask.value, Pi.add_apply, act_apply, mask]
  simp only [map_sum, map_add, AddMonoidHom.finsetSum_apply, sided_rename, sided_kronecker, sided_one_left, sided_one_right,
    sum_kronecker, add_kronecker, Finset.sum_add_distrib, add_assoc]
  exact congrArg (· + _) (Finset.sum_comm.trans (Finset.sum_congr rfl fun f _ => Finset.sum_comm))

/-- **Lemma 23.4(a).** The secret part commutes with all that acts on the coordinates of the middle pad. -/
theorem commutes_mask [DecidableEq P₃] (G : Matrix P₂ P₂ F2) (u e j) :
    sided true (rename w ((1 ⊗ₖ G) ⊗ₖ 1)) ((p.mask w).X u e j) = sided false (rename w ((1 ⊗ₖ G) ⊗ₖ 1)) ((p.mask w).X u e j) := by
  simp only [mask, map_sum, sided_rename, sided_kronecker, sided_one_left, sided_one_right]

omit [Fintype P] in
/-- **Lemma 23.4(b).** The noise of the two inner pads counts once for each public matrix of the outer pad. -/
theorem noise_mask {θ₁ θ₂ θ₃ θ : ℕ} (small₁ : ∀ m, p.E₁ m ∈ compression θ₁ θ₁) (small₂ : ∀ f, p.E₂ f ∈ compression θ₂ θ₂)
    (small₃ : ∀ f, p.E₃ f ∈ compression θ₃ θ₃)
    (le : Fintype.card F * (2 * (θ₃ * Fintype.card P₂ + θ₂)) * Fintype.card P₁ + θ₁ ≤ θ) (y e) :
    (fun c : U × J => (p.mask w).E y c.1 e c.2) ∈ compression θ θ := by
  have low (f : F) := rank_le_of_mem_compression
    (add_mem_compression (kroneckerFamily_mem_compression (small₃ f) p.Γ') (small₂ f)) (y, e)
  exact compression_mono (by rwa [two_mul] at le) (by omega) (submatrix_mem_compression (add_mem_compression
    (kroneckerFamily_mem_compression (mem_compression_of_rank_le (w := 0) low le_rfl) p.Γ) (small₁ (y, e))) id w w)

end ThreePads

/-- **Lemma 23.4.** The coordinates are divided into four groups. The old operators act on the group of size `n₁`, and the new
ones also on that of size `h`. -/
theorem hasMask [Fintype Y] [Fintype U] [Fintype J] [DecidableEq P] {i j j' K₀ K₁ z h n₁ n₃ n₄ θ₁ θ₂ θ₃ θ : ℕ}
    {𝒜 𝒜' : Subalgebra F2 (Matrix P P F2)} (outer : 𝒟.ShortForm ε i j K₀ (h * n₃ * n₁) n₄ θ₁)
    (middle : 𝒟.ShortForm ε K₀ j' K₁ (h * n₃) n₁ θ₂) (inner : 𝒟.TwoSidedForm ε K₁ z h n₃ θ₃)
    (symbols : Fintype.card (Y × Bool × Fin z) ≤ min i j') (members : Fintype.card (U × J) ≤ j)
    (noise : K₀ * (2 * (θ₃ * n₁ + θ₂)) * n₄ + θ₁ ≤ θ) (w : P ≃ ((Fin h × Fin n₃) × Fin n₁) × Fin n₄)
    (old : ∀ A ∈ 𝒜, ∃ G : Mat n₁ n₁, A = ((1 ⊗ₖ G) ⊗ₖ 1).submatrix w w)
    (new : ∀ (a : Mat h h) (G : Mat n₁ n₁), (((a ⊗ₖ 1) ⊗ₖ G) ⊗ₖ 1).submatrix w w ∈ 𝒜') :
    HasMask 𝒟 (K₀ * ε + ε + ε) Y U (Fin z) J 𝒜 𝒜' θ := by
  obtain ⟨Ω₁, μ₁, Γ, E₁, small₁, outer⟩ := shortForm_reindex outer (Y × Bool × Fin z) (U × J) ((Fin h × Fin n₃) × Fin n₁)
    (by omega) members (by simp)
  obtain ⟨Ω₂, μ₂, Γ', E₂, small₂, middle⟩ := shortForm_reindex middle (Fin K₀) (Y × Bool × Fin z) (Fin h × Fin n₃)
    (by simp) (by omega) (by simp)
  obtain ⟨Ω₃, μ₃, a, X, E₃, small₃, inner⟩ := twoSidedForm_samples inner K₀
  -- Substitute the inner pad into the middle one, and that into the outer one.
  have two := (middle.subst (fun ω U f m => ∑ f', U f f' ⊗ₖ Γ' ω f' m + E₂ ω f m) (fun ω _ => Γ' ω) inner).image
    (.mk' (fun T m f => T f m) fun _ _ => rfl) fun T => ⟨fun f m => T m f, rfl⟩
  have three := (outer.subst (fun ω U m τ => ∑ f, U m f ⊗ₖ Γ ω f τ + E₁ ω m τ) (fun _ ω => Γ' ω.1) two).image
    (.mk' (fun T y u e j => rename w (T (y, e) (u, j))) fun _ _ => rfl) fun T =>
      ⟨fun m τ => (rename w).symm (T m.1 τ.1 m.2 τ.2), by funext y u e j; exact (rename w).apply_symm_apply _⟩
  let pads (ω : Ω₁ × Ω₂ × Ω₃) : ThreePads Y U (Fin z) J (Fin K₀) (Fin K₁) (Fin n₄) (Fin n₁) (Fin h × Fin n₃) :=
    ⟨Γ ω.1, E₁ ω.1, Γ' ω.2.1, E₂ ω.2.1, fun f' e => a f' e ⊗ₖ 1, X ω.2.2, E₃ ω.2.2⟩
  refine ⟨(μ₁.prod (μ₂.prod μ₃)).map fun ω => (pads ω).mask w, fun m hm => ?_,
    (three.given (σ' := fun ω => ((pads ω).mask w).O) (by simp only [pads, ThreePads.mask]; affine)).congr
      (Y' := fun ω => ((pads ω).mask w).value) (fun _ _ => rfl) fun ω _ => ?_⟩
  · obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 hm
    refine ⟨fun y e e' => Subalgebra.sum_mem 𝒜' (t := Finset.univ) fun f' _ => new (a f' e') (Γ' ω.2.1 f' (y, e)),
      fun A hA => ?_, (pads ω).noise_mask w (small₁ _) (small₂ _) (small₃ _) (by simpa using noise)⟩
    obtain ⟨G, rfl⟩ := old A hA
    exact (pads ω).commutes_mask w G
  · funext y u e j
    exact (pads ω).value_mask w y u e j

end PlainMinRank.Program
