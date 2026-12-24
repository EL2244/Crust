import OilAndVinegar.Background.Matrices
import OilAndVinegar.Background.Samples
import OilAndVinegar.Definitions.Construction

/-!
# Hiding a transpose inside a random-looking matrix (Section 6.3)

An operator may not transpose its input, since transposing every tile can raise the rank. So the transposing is done
beforehand. A sample of the decision problem is packed into a matrix `Z` that looks random, and yet the holder of the
key gets a uniform form `M + σ Mᵀ` from `Z` as a sum of four products `α_j Z β_j`.
-/

noncomputable section
namespace OilAndVinegar.Transposes
open Complexity Cryptography Matrix

section OneLength
variable {F S T : Type} [Field F]

/-- The rows of `Z`, in four blocks. Its columns are `S ⊕ T`. -/
abbrev Rows (S T : Type) : Type := (S ⊕ S) ⊕ (T ⊕ T)

/-- The matrix `Z` that is made of a sample and two masks `Θ` and `G`. -/
def pack : Input F S T × Matrix T T F → Matrix T T F × Matrix T S F → Matrix (Rows S T) (S ⊕ T) F
  | ((L, Γ, H), Y), (Θ, G) => fromRows (fromBlocks (L false) (Γ false) (L true) (Γ true)) (fromBlocks H Θ G (Θ + Y)ᵀ)

variable [Fintype S] [Fintype T]

/-- If the output `Y` of the sample is uniform, so is `Z`. -/
theorem pack_uniform [Fintype F] :
    ((unif (Input F S T × Matrix T T F)).bind fun sample => (unif _).map (pack sample)) = unif _ := by
  refine (law_prod fun p : (Input F S T × _) × _ => pack p.1 p.2).symm.trans (law_eq_unif_of_additive ?_ fun Z => ?_)
  · rintro ⟨⟨⟨L, Γ, H⟩, Y⟩, Θ, G⟩ ⟨⟨⟨L', Γ', H'⟩, Y'⟩, Θ', G'⟩
    ext ((i | i) | i | i) (j | j) <;> simp [pack, add_add_add_comm]
  · let upper (w : Bool) (i : S) : Rows S T := .inl (if w then .inr i else .inl i)
    let third (i : T) : Rows S T := .inr (.inl i)
    let fourth (i : T) : Rows S T := .inr (.inr i)
    refine ⟨(((fun w => Z.submatrix (upper w) .inl, fun w => Z.submatrix (upper w) .inr, Z.submatrix third .inl),
      (Z.submatrix fourth .inr)ᵀ - Z.submatrix third .inr), Z.submatrix third .inr, Z.submatrix fourth .inl), ?_⟩
    ext ((i | i) | i | i) (j | j) <;> simp [pack, upper, third, fourth]

/-- The matrix `Z` that hides a given matrix `M`. It solves `M = (A₀ | A₁ | I | 0) Z (B; I)` for the mask `Θ`. That
product is `Θ + Φ 0 κ x`, where the sign 0 leaves the transposes out of Φ. -/
def disguise (σ : F) (κ : Key F S T) (M : Matrix T T F) : Input F S T × Matrix T S F → Matrix (Rows S T) (S ⊕ T) F
  | (x, G) => pack (x, Φ σ κ x) (M - Φ 0 κ x, G)

/-- The left factors `α_j`. -/
def leftFactor [DecidableEq T] (σ : F) : Key F S T → Fin 4 → Matrix T (Rows S T) F
  | (A, B) => ![fromCols (fromCols (A false) (A true)) (fromCols 1 0), fromCols 0 (fromCols 0 (σ • 1)),
      fromCols (fromCols (-Bᵀ) 0) 0, fromCols (fromCols 0 (-Bᵀ)) 0]

/-- The right factors `β_j`. -/
def rightFactor [DecidableEq T] : Key F S T → Fin 4 → Matrix (S ⊕ T) T F
  | (A, B) => ![fromRows B 1, fromRows 0 1, fromRows (A false)ᵀ 0, fromRows (A true)ᵀ 0]

/-- **The transposing has been done inside `Z`:** the form of `M` is a sum of four products. -/
theorem sum_disguise [DecidableEq T] {σ : F} (hσ : σ * σ = 1) (κ : Key F S T) (M : Matrix T T F)
    (ξ : Input F S T × Matrix T S F) : ∑ j, leftFactor σ κ j * disguise σ κ M ξ * rightFactor κ j = bar σ M := by
  obtain ⟨A, B⟩ := κ
  obtain ⟨⟨L, Γ, H⟩, G⟩ := ξ
  simp [Fin.sum_univ_succ, leftFactor, rightFactor, disguise, pack, fromCols_mul_fromRows, fromBlocks_mul_fromRows,
    Φ, bar, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_sub, smul_smul, hσ]
  abel

/-- The distribution of `Z` for a uniform `M`. -/
def disguised [Fintype F] (σ : F) (κ : Key F S T) : Law (Matrix (Rows S T) (S ⊕ T) F) :=
  (unif (Matrix T T F)).bind fun M => (unif _).map (disguise σ κ M)

/-- A uniform `M` is the same as a uniform mask `Θ`. -/
theorem pack_sample [Fintype F] (σ : F) (κ : Key F S T) :
    ((law fun x => (x, Φ σ κ x)).bind fun sample => (unif _).map (pack sample)) = disguised σ κ := by
  ext ψ
  simp only [disguised, disguise, Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair (Ω := Matrix T S F)]
  rw [Law.ex_comm (unif (Matrix T T F)) (unif (Input F S T))]
  refine Law.ex_congr _ fun x => ?_
  rw [← ex_unif_add (-Φ 0 κ x)]
  simp only [sub_eq_add_neg]

end OneLength

variable {F : Type} [Field F] [Fintype F] [Coded F]

section Time
variable {α : Type} {e : α → Tree} {S T : α → Type} [∀ a, Fintype (S a)] [∀ a, Coded (S a)] [∀ a, Fintype (T a)]
  [∀ a, Coded (T a)] {κ : ∀ a, Key F (S a) (T a)}

@[ptime] theorem ptime_Φ (σ : F) {x : ∀ a, Input F (S a) (T a)} (hS : Listed e S) (hT : Listed e T) (hκ : PTime e κ)
    (hx : PTime e x) : PTime e fun a => Φ σ (κ a) (x a) := by
  polytime

@[ptime] theorem ptime_pack {sample : ∀ a, Input F (S a) (T a) × Matrix (T a) (T a) F}
    {masks : ∀ a, Matrix (T a) (T a) F × Matrix (T a) (S a) F} (hT : Listed e T) (h : PTime e sample)
    (h' : PTime e masks) : PTime e fun a => pack (sample a) (masks a) := by
  polytime

variable [∀ a, DecidableEq (T a)]

@[ptime] theorem ptime_leftFactor (σ : F) (hS : Listed e S) (hT : Listed e T) (hκ : PTime e κ) :
    PTime e fun a => leftFactor σ (κ a) := by
  polytime

@[ptime] theorem ptime_rightFactor (hS : Listed e S) (hT : Listed e T) (hκ : PTime e κ) :
    PTime e fun a => rightFactor (κ a) := by
  polytime

end Time

variable [Bits F] [Faithful F] {S T L : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Coded (S n)] [∀ n, Fintype (T n)]
  [∀ n, Coded (T n)] [∀ n, Finite (L n)] [∀ n, Coded (L n)] {σ : F}

/-- **A list of pairs `(Z₀, Z₁)` looks random,** if the decision problem is hard for twice as many samples. -/
theorem disguised_looksRandom (hS : Listed enc S) (hT : Listed enc T) (hL : Listed enc L)
    (hard : LooksRandom fun n => (unif (Key F (S n) (T n))).bind fun κ => samples (L n × Bool) (Φ σ κ)) :
    LooksRandom fun n => (unif (Key F (S n) (T n))).bind fun κ => ((disguised σ κ).iid Bool).iid (L n) := by
  simp only [samples_eq_iid] at hard
  have packed := hard.each_sample (by polytime) (fun _ => unif _) (fun _ => pack) (by polytime)
    (.of_forall fun _ => pack_sample σ) (.of_forall fun _ => pack_uniform)
  refine (packed.rewire (fun _ Z u w => Z (u, w)) (fun _ => by fun_prop)
    fun _ => law_bijective (Equiv.curry ..).bijective).congr fun n => ?_
  simp [Law.pi_uncurry]

end OilAndVinegar.Transposes
