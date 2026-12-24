import ConcreteGap.Cut.Field.Distance

/-!
# The covariances of the Markov field

Each value of the field is a linear form in independent standard Gaussians, so its covariances are the inner products of the
rows of coefficients. By induction in the order in which the field grows, they depend only on the distance.
-/

noncomputable section
namespace ConcreteGap.MarkovField
open Matrix

variable (F : MarkovField) {κ J J' : Type} [Fintype κ] {n : ℕ}

/-- The covariance of the noisy field at each distance. -/
def covariance (d : ℕ) : ℝ := F.ρ d + if d = 0 then F.σ ^ 2 else 0

theorem ρ_zero : F.ρ 0 = 1 := by rw [ρ]

theorem ρ_add_two (d : ℕ) : F.ρ (d + 2) = F.b₁ * F.ρ (d + 1) - F.b₂ * F.ρ d := by rw [ρ]

variable {F} in
/-- The variances are chosen so that a child has variance one, and covariance `ρ 2` with its sibling. -/
theorem Valid.identities (valid : F.Valid) :
    F.ρ 1 ^ 2 + F.σEdge ^ 2 = 1 ∧ F.b₁ - F.b₂ * F.ρ 1 = F.ρ 1 ∧ F.b₁ * F.ρ 1 - F.b₂ = F.ρ 2 ∧
      F.b₁ * F.ρ 1 - F.b₂ * F.ρ 2 + F.σMean ^ 2 + F.σDiff ^ 2 = 1 ∧
      F.b₁ * F.ρ 1 - F.b₂ * F.ρ 2 + F.σMean ^ 2 - F.σDiff ^ 2 = F.ρ 2 := by
  have pos : 0 < 1 + F.b₂ := by linarith [valid.b₂_pos]
  have ρ₁ : F.ρ 1 = F.b₁ / (1 + F.b₂) := by rw [ρ]
  have b₁ : F.b₁ = F.ρ 1 * (1 + F.b₂) := by rw [ρ₁, div_mul_cancel₀ _ pos.ne']
  have edge : 0 ≤ 1 - F.ρ 1 ^ 2 := by
    rw [ρ₁]; exact sub_nonneg.2 (pow_le_one₀ (div_pos valid.b₁_pos pos).le ((div_le_one pos).2 valid.b₁_lt.le))
  have diff : 0 ≤ (1 + F.b₂) / 2 * (1 - F.ρ 1 ^ 2) := mul_nonneg (half_pos pos).le edge
  rw [σEdge, σDiff, σMean, Real.sq_sqrt edge, Real.sq_sqrt diff, Real.sq_sqrt (mul_nonneg (by linarith [valid.b₂_lt]) diff),
    show F.ρ 2 = F.b₁ * F.ρ 1 - F.b₂ * F.ρ 0 from F.ρ_add_two 0, ρ_zero, b₁]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The three Gaussians at the root of a branch. -/
def Noise.root (i : Fin 3) : Noise (n + 1) := .inl i

/-- The Gaussians of the subtree `b`. -/
def Noise.below : Bool → Noise n → Noise (n + 1)
  | false, k => .inr (.inl k)
  | true, k => .inr (.inr k)

theorem Noise.root_ne {i j : Fin 3} (h : i ≠ j) : (Noise.root i : Noise (n + 1)) ≠ .root j := fun e => h (Sum.inl.inj e)

theorem Noise.below_ne_root (b : Bool) (i : Fin 3) (k : Noise n) : Noise.below b k ≠ .root i := by
  cases b <;> exact Sum.inr_ne_inl

theorem Noise.below_inj {b b' : Bool} {k k' : Noise n} (e : Noise.below b k = .below b' k') : b = b' ∧ k = k' := by
  cases b <;> cases b' <;> cases Sum.inr.inj e <;> exact ⟨rfl, rfl⟩

theorem grow_cons (z z₀ : ℝ) (ξ : Noise (n + 1) → ℝ) (b : Bool) (w : List Bool) :
    F.grow (n + 1) z z₀ ξ (b :: w) =
      F.grow n (F.child z z₀ (ξ (.root 1)) ((if b then -1 else 1) * ξ (.root 2))) z (fun k => ξ (.below b k)) w := by
  cases b
  · rw [ite_eq_right (by decide), one_mul]; rfl
  · rw [ite_eq_left rfl, neg_one_mul]; rfl

/-- The coefficients of the child `b`. -/
def childRow (Z Z₀ A B : κ → ℝ) (b : Bool) : κ → ℝ :=
  F.b₁ • Z - F.b₂ • Z₀ + F.σMean • A + F.σDiff • (if b then (-1 : ℝ) else 1) • B

theorem childRow_dot (Z Z₀ A B U : κ → ℝ) (b : Bool) :
    F.childRow Z Z₀ A B b ⬝ᵥ U = F.child (Z ⬝ᵥ U) (Z₀ ⬝ᵥ U) (A ⬝ᵥ U) ((if b then -1 else 1) * (B ⬝ᵥ U)) := by
  simp only [childRow, child, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem dot_childRow (Z Z₀ A B U : κ → ℝ) (b : Bool) :
    U ⬝ᵥ F.childRow Z Z₀ A B b = F.child (U ⬝ᵥ Z) (U ⬝ᵥ Z₀) (U ⬝ᵥ A) ((if b then -1 else 1) * (U ⬝ᵥ B)) := by
  simp only [dotProduct_comm U, childRow_dot]

/-- The coefficients of the value at the vertex `w` of a branch. -/
def row (n : ℕ) (Z Z₀ : κ → ℝ) (N : Noise n → κ → ℝ) (w : List Bool) : κ → ℝ :=
  fun k => F.grow n (Z k) (Z₀ k) (fun j => N j k) w

variable {Z Z₀ Z' U : κ → ℝ}

omit [Fintype κ] in
theorem row_zero (N : Noise 0 → κ → ℝ) (w : List Bool) : F.row 0 Z Z₀ N w = Z + F.σ • N () := rfl

omit [Fintype κ] in
theorem row_nil (N : Noise (n + 1) → κ → ℝ) : F.row (n + 1) Z Z₀ N [] = Z + F.σ • N (.root 0) := rfl

omit [Fintype κ] in
theorem row_cons (N : Noise (n + 1) → κ → ℝ) (b : Bool) (w : List Bool) :
    F.row (n + 1) Z Z₀ N (b :: w) = F.row n (F.childRow Z Z₀ (N (.root 1)) (N (.root 2)) b) Z (fun k => N (.below b k)) w :=
  funext fun _ => F.grow_cons _ _ _ b w

theorem row_dot (N : Noise n → κ → ℝ) (w : List Bool) (U : κ → ℝ) :
    F.row n Z Z₀ N w ⬝ᵥ U = F.grow n (Z ⬝ᵥ U) (Z₀ ⬝ᵥ U) (fun j => N j ⬝ᵥ U) w := by
  induction n generalizing Z Z₀ w with
  | zero => rw [row_zero, add_dotProduct, smul_dotProduct]; rfl
  | succ n ih =>
    cases w with
    | nil => rw [row_nil, add_dotProduct, smul_dotProduct]; rfl
    | cons b w => rw [row_cons, ih, childRow_dot, grow_cons]

/-- Covariances with a variable from outside the branch follow the recursion of `ρ`. -/
theorem row_dot_outside {N : Noise n → κ → ℝ} {w : List Bool} (short : w.length ≤ n) (outside : ∀ j, N j ⬝ᵥ U = 0) (c : ℝ) (m : ℕ)
    (parent : Z₀ ⬝ᵥ U = c * F.ρ m) (root : Z ⬝ᵥ U = c * F.ρ (m + 1)) :
    F.row n Z Z₀ N w ⬝ᵥ U = c * F.ρ (m + 1 + w.length) := by
  induction n generalizing Z Z₀ w m with
  | zero => rw [row_zero, add_dotProduct, smul_dotProduct, outside (), smul_zero, add_zero, Nat.le_zero.1 short, root]
  | succ n ih =>
    cases w with
    | nil => rw [row_nil, add_dotProduct, smul_dotProduct, outside, smul_zero, add_zero]; exact root
    | cons b w =>
      rw [row_cons, ih (Nat.le_of_succ_le_succ short) (fun _ => outside _) (m + 1) root, List.length_cons, add_assoc, add_comm 1]
      rw [childRow_dot, outside, outside, parent, root, child, ρ_add_two]; ring

/-- What a branch grows from: the values at its root and at the parent, and independent noise. -/
structure Stem (Z Z₀ : κ → ℝ) (N : J → κ → ℝ) : Prop where
  root : Z ⬝ᵥ Z = 1
  parent : Z₀ ⬝ᵥ Z₀ = 1
  edge : Z ⬝ᵥ Z₀ = F.ρ 1
  noise_self : ∀ j, N j ⬝ᵥ N j = 1
  noise_ne : ∀ {j j'}, j ≠ j' → N j ⬝ᵥ N j' = 0
  noise_root : ∀ j, N j ⬝ᵥ Z = 0
  noise_parent : ∀ j, N j ⬝ᵥ Z₀ = 0

variable {F}

namespace Stem
section
variable {N : J → κ → ℝ} (stem : F.Stem Z Z₀ N) {a a' : J}
include stem

theorem noise_child {j : J} (ne : j ≠ a) (ne' : j ≠ a') (b : Bool) : N j ⬝ᵥ F.childRow Z Z₀ (N a) (N a') b = 0 := by
  simp [dot_childRow, child, stem.noise_root, stem.noise_parent, stem.noise_ne ne, stem.noise_ne ne']

theorem root_child (valid : F.Valid) (b : Bool) : Z ⬝ᵥ F.childRow Z Z₀ (N a) (N a') b = F.ρ 1 := by
  simp [dot_childRow, child, dotProduct_comm Z (N _), stem.noise_root, stem.root, stem.edge, valid.identities.2.1]

theorem child_child (valid : F.Valid) (ne : a ≠ a') (b b' : Bool) :
    F.childRow Z Z₀ (N a) (N a') b ⬝ᵥ F.childRow Z Z₀ (N a) (N a') b' = if b = b' then 1 else F.ρ 2 := by
  obtain ⟨-, -, two, same, other⟩ := valid.identities
  rw [childRow_dot, stem.root_child valid]
  simp only [dot_childRow, child, dotProduct_comm Z₀ (N _), dotProduct_comm Z₀ Z, stem.noise_root, stem.noise_parent, stem.parent,
    stem.edge, stem.noise_self, stem.noise_ne ne, stem.noise_ne ne.symm]
  cases b <;> cases b' <;> simp [two] <;> linarith

theorem child (valid : F.Valid) (ne : a ≠ a') {e : J' → J} (injective : Function.Injective e) (avoids : ∀ j, e j ≠ a)
    (avoids' : ∀ j, e j ≠ a') (b : Bool) : F.Stem (F.childRow Z Z₀ (N a) (N a') b) Z fun j => N (e j) where
  root := (stem.child_child valid ne b b).trans (ite_eq_left rfl)
  parent := stem.root
  edge := (dotProduct_comm _ _).trans (stem.root_child valid b)
  noise_self _ := stem.noise_self _
  noise_ne h := stem.noise_ne (injective.ne h)
  noise_root j := stem.noise_child (avoids j) (avoids' j) b
  noise_parent _ := stem.noise_root _

end

variable {N N' : Noise n → κ → ℝ} {u w : List Bool}

/-- The covariance with the noisy value at the parent. -/
theorem row_dot_parent (stem : F.Stem Z Z₀ N) (short : w.length ≤ n) (noise : ∀ j, N j ⬝ᵥ U = 0) (root : U ⬝ᵥ Z = 0)
    (parent : U ⬝ᵥ Z₀ = 0) : F.row n Z Z₀ N w ⬝ᵥ (Z₀ + F.σ • U) = F.covariance (w.length + 1) := by
  rw [dotProduct_comm] at root parent
  rw [F.row_dot_outside short (by simp [noise, stem.noise_parent]) 1 0 (by simp [parent, stem.parent, ρ_zero])
    (by simp [root, stem.edge])]
  simp [covariance, add_comm 1]

/-- The covariance between two branches with the same parent. -/
theorem row_dot_sibling (stem : F.Stem Z Z₀ N) (stem' : F.Stem Z' Z₀ N') (hu : u.length ≤ n) (hw : w.length ≤ n)
    (roots : Z' ⬝ᵥ Z = F.ρ 2) (noises : ∀ j j', N' j' ⬝ᵥ N j = 0) (noise : ∀ j, N j ⬝ᵥ Z' = 0) (noise' : ∀ j, N' j ⬝ᵥ Z = 0) :
    F.row n Z Z₀ N u ⬝ᵥ F.row n Z' Z₀ N' w = F.covariance (u.length + w.length + 2) := by
  rw [F.row_dot_outside hu (fun j => ?_) 1 (0 + 1 + w.length)]
  · rw [covariance, ite_eq_right (by omega), one_mul, add_zero]; congr 1; omega
  · rw [dotProduct_comm, F.row_dot_outside hw stem'.noise_parent 1 0 (by simp [stem.parent, ρ_zero]) (by simp [stem'.edge])]
  · rw [dotProduct_comm, F.row_dot_outside hw noise' 1 1 (by simp [dotProduct_comm Z₀, stem.edge]) (by simp [roots])]
    congr 2; omega
  · rw [dotProduct_comm, F.row_dot_outside hw (noises j) 0 0 (by simp [dotProduct_comm Z₀, stem.noise_parent])
      (by simp [dotProduct_comm Z', noise]), zero_mul]

/-- The covariances within a branch. -/
theorem row_dot_row (valid : F.Valid) (stem : F.Stem Z Z₀ N) (hu : u.length ≤ n) (hw : w.length ≤ n) :
    F.row n Z Z₀ N u ⬝ᵥ F.row n Z Z₀ N w = F.covariance (branchDist u w) := by
  have variance {J : Type} {Z Z₀ : κ → ℝ} {N : J → κ → ℝ} (stem : F.Stem Z Z₀ N) (j : J) :
      (Z + F.σ • N j) ⬝ᵥ (Z + F.σ • N j) = F.covariance 0 := by
    simp [covariance, dotProduct_comm Z (N j), stem.root, stem.noise_root, stem.noise_self, ρ_zero, sq]
  induction n generalizing Z Z₀ u w with
  | zero =>
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hu), List.length_eq_zero_iff.1 (Nat.le_zero.1 hw), branchDist_nil_left]
    exact variance stem ()
  | succ n ih =>
    have ne : (Noise.root 1 : Noise (n + 1)) ≠ .root 2 := Noise.root_ne (by decide)
    have child (b : Bool) := stem.child valid ne (e := .below b) (fun _ _ e => (Noise.below_inj e).2)
      (Noise.below_ne_root b 1) (Noise.below_ne_root b 2) b
    have toRoot (b : Bool) {w : List Bool} (short : (b :: w).length ≤ n + 1) :
        F.row (n + 1) Z Z₀ N (b :: w) ⬝ᵥ F.row (n + 1) Z Z₀ N [] = F.covariance (b :: w).length := by
      rw [row_cons, row_nil]
      exact (child b).row_dot_parent (Nat.le_of_succ_le_succ short) (fun j => stem.noise_ne (Noise.below_ne_root b 0 j))
        (stem.noise_child (Noise.root_ne (by decide)) (Noise.root_ne (by decide)) b) (stem.noise_root _)
    rcases u with _ | ⟨a, u⟩ <;> rcases w with _ | ⟨b, w⟩
    · rw [branchDist_nil_left]; exact variance stem (.root 0)
    · rw [dotProduct_comm, toRoot b hw, branchDist_nil_left]
    · rw [toRoot a hu, branchDist_nil_right]
    rw [row_cons, row_cons, branchDist_cons]
    split_ifs with e
    · subst e
      exact ih (child a) (Nat.le_of_succ_le_succ hu) (Nat.le_of_succ_le_succ hw)
    · exact (child a).row_dot_sibling (child b) (Nat.le_of_succ_le_succ hu) (Nat.le_of_succ_le_succ hw)
        ((stem.child_child valid ne b a).trans (ite_eq_right (Ne.symm e)))
        (fun _ _ => stem.noise_ne fun h => e (Noise.below_inj h).1.symm)
        (fun j => stem.noise_child (Noise.below_ne_root a 1 j) (Noise.below_ne_root a 2 j) b)
        fun j => stem.noise_child (Noise.below_ne_root b 1 j) (Noise.below_ne_root b 2 j) a

end Stem

/-- **The covariances of the field depend only on the distance.** -/
theorem exists_rows (valid : F.Valid) (R : ℕ) :
    ∃ row : TreeVertex → Fin 5 ⊕ Fin 3 × Noise R → ℝ, (∀ ξ v, F.sample R ξ v = row v ⬝ᵥ ξ) ∧
      ∀ v ∈ treeBall R, ∀ w ∈ treeBall R, row v ⬝ᵥ row w = F.covariance (treeDist v w) := by
  classical
  obtain ⟨E, E_apply, E_dot⟩ : ∃ E : (Fin 5 ⊕ Fin 3 × Noise R) → (Fin 5 ⊕ Fin 3 × Noise R) → ℝ,
      (∀ k l, E k l = if l = k then 1 else 0) ∧ ∀ k ξ, E k ⬝ᵥ ξ = ξ k :=
    ⟨fun k l => if l = k then 1 else 0, fun _ _ => rfl, by simp [dotProduct]⟩
  obtain ⟨Z, Z_apply, Z_dot⟩ : ∃ Z : Fin 3 → (Fin 5 ⊕ Fin 3 × Noise R) → ℝ,
      (∀ i k, Z i k = F.neighbors (E (.inl 0) k) (E (.inl 2) k) (E (.inl 3) k) (E (.inl 4) k) i) ∧
      ∀ i ξ, Z i ⬝ᵥ ξ = F.neighbors (ξ (.inl 0)) (ξ (.inl 2)) (ξ (.inl 3)) (ξ (.inl 4)) i := by
    let Z₀ := F.ρ 1 • E (.inl 0) + F.σEdge • E (.inl 2)
    let C := F.childRow (E (.inl 0)) Z₀ (E (.inl 3)) (E (.inl 4))
    refine ⟨![Z₀, C false, C true], fun i k => ?_, fun i ξ => ?_⟩
    · fin_cases i <;> simp [neighbors, child, childRow, C, Z₀, mul_add]
    · fin_cases i <;> simp [neighbors, childRow_dot, E_dot, C, Z₀]
  have zero (i : Fin 3) : F.neighbors 0 0 0 0 i = 0 := by fin_cases i <;> simp [neighbors, child]
  obtain ⟨edge, one, two, same, other⟩ := valid.identities
  have neighbors (i j : Fin 3) : Z i ⬝ᵥ Z j = if i = j then 1 else F.ρ 2 := by
    simp only [Z_dot, Z_apply]
    clear Z_dot Z_apply E_dot zero
    fin_cases i <;> fin_cases j <;> simp [E_apply, neighbors, child] <;> grind
  have stem (i : Fin 3) : F.Stem (Z i) (E (.inl 0)) fun k : Noise R => E (.inr (i, k)) :=
    { root := by simp [neighbors]
      parent := by simp [E_dot, E_apply]
      edge := by rw [Z_dot]; fin_cases i <;> simp [E_apply, MarkovField.neighbors, child, one]
      noise_self := by simp [E_dot, E_apply]
      noise_ne := fun h => by simp [E_dot, E_apply, h]
      noise_root := by simp [E_dot, Z_apply, E_apply, zero]
      noise_parent := by simp [E_dot, E_apply] }
  have toCenter (i : Fin 3) {w : List Bool} (short : w.length ≤ R) :=
    (stem i).row_dot_parent (U := E (.inl 1)) short (by simp [E_dot, E_apply]) (by simp [E_dot, Z_apply, E_apply, zero])
      (by simp [E_dot, E_apply])
  refine ⟨fun v => v.elim (E (.inl 0) + F.σ • E (.inl 1)) fun v => F.row R (Z v.1) (E (.inl 0)) (fun k => E (.inr (v.1, k))) v.2,
    ?_, ?_⟩
  · rintro ξ (_ | ⟨i, w⟩) <;> simp [sample, row_dot, E_dot, Z_dot]
  have short {i : Fin 3} {w : List Bool} (mem : some (i, w) ∈ treeBall R) : w.length ≤ R :=
    Nat.le_of_succ_le_succ (mem_treeBall.1 mem)
  rintro (_ | ⟨i, u⟩) hu (_ | ⟨j, w⟩) hw
  · simp [E_dot, E_apply, treeDist, treeDepth, covariance, ρ_zero, sq]
  · exact (dotProduct_comm _ _).trans (toCenter j (short hw))
  · exact toCenter i (short hu)
  simp only [treeDist, Option.elim]
  split_ifs with e
  · subst e
    exact (stem i).row_dot_row valid (short hu) (short hw)
  · exact (stem i).row_dot_sibling (stem j) (short hu) (short hw) (by simp [neighbors, Ne.symm e])
      (by simp [E_dot, E_apply, Ne.symm e]) (by simp [E_dot, Z_apply, E_apply, zero]) (by simp [E_dot, Z_apply, E_apply, zero])

end ConcreteGap.MarkovField
