import Froberg.Dual.DirectSums
/-!
# Graded modules, transposed

A graded module is a family of subspaces `G s` with commuting maps that lower the degree. The criterion of Lemma 5.2
serves as the definition of a free module: it is generated in degree zero, and its dimensions are large enough.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

/-- The map `f` lowers the degree by one. -/
def LowersDegree (G : ℕ → Submodule F M) (f : End F M) : Prop :=
  (∀ m ∈ G 0, f m = 0) ∧ ∀ s, ∀ m ∈ G (s + 1), f m ∈ G s

/-- A set of commuting maps that lower the degree. -/
structure CommutingMaps (G : ℕ → Submodule F M) (O : Set (End F M)) : Prop where
  lowers : ∀ f ∈ O, LowersDegree G f
  commute : ∀ f ∈ O, ∀ g ∈ O, Commute f g

/-- A graded module over F[x₁, …, xₙ] that is generated in degree zero. -/
structure IsGenerated {n : ℕ} (G : ℕ → Submodule F M) (x : Fin n → End F M) : Prop where
  finDim : ∀ s, FiniteDimensional F (G s)
  lowers : ∀ j, LowersDegree G (x j)
  commute : ∀ i j, Commute (x i) (x j)
  generated : ∀ s, ∀ m ∈ G (s + 1), (∀ j, x j m = 0) → m = 0

/-- A free module over F[x₁, …, xₙ] with a basis in degree zero. There are `n.multichoose s` monomials of
degree `s`. -/
structure IsFree {n : ℕ} (G : ℕ → Submodule F M) (x : Fin n → End F M) : Prop where
  isGenerated : IsGenerated G x
  le_dim : ∀ s, dim (G 0) * n.multichoose s ≤ dim (G s)

/-- An endomorphism of degree one. On a free module it is a matrix of linear forms (`Dual.Matrices`). -/
def IsLinearMatrix {n : ℕ} (G : ℕ → Submodule F M) (x : Fin n → End F M) (f : End F M) : Prop :=
  LowersDegree G f ∧ ∀ j, Commute (x j) f

/-- `Θ` intertwines `f` and `f'` on the homogeneous components. -/
def Intertwines (G : ℕ → Submodule F M) (Θ : M →ₗ[F] M') (f : End F M) (f' : End F M') : Prop :=
  LowersDegree G f ∧ ∀ s, ∀ m ∈ G s, Θ (f m) = f' (Θ m)

/-- `Θ` maps each `G s` injectively to `G' s`. -/
def Embeds (G : ℕ → Submodule F M) (G' : ℕ → Submodule F M') (Θ : M →ₗ[F] M') : Prop :=
  ∀ s, ∀ m ∈ G s, Θ m ∈ G' s ∧ (Θ m = 0 → m = 0)

variable {G : ℕ → Submodule F M} {G' : ℕ → Submodule F M'}

/-! ## Maps that lower the degree -/

theorem LowersDegree.mem {f : End F M} (h : LowersDegree G f) {s : ℕ} {m : M} (hm : m ∈ G s) : f m ∈ G (s - 1) := by
  cases s with
  | zero => rw [h.1 m hm]; exact Submodule.zero_mem _
  | succ s => exact h.2 s m hm

theorem LowersDegree.pow_mem {f : End F M} (h : LowersDegree G f) (k : ℕ) {s : ℕ} {m : M} (hm : m ∈ G s) :
    (f ^ k) m ∈ G (s - k) := by
  induction k with
  | zero => rwa [pow_zero, End.one_apply]
  | succ k ih => rw [pow_succ', End.mul_apply]; exact h.mem ih

theorem LowersDegree.pow_eq_zero {f : End F M} (h : LowersDegree G f) {k s : ℕ} (hk : s < k) {m : M}
    (hm : m ∈ G s) : (f ^ k) m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := h.pow_mem k hm
  rw [show s - k = 0 by omega] at this
  rw [pow_succ', End.mul_apply, h.1 _ this]

theorem lowersDegree_zero : LowersDegree G 0 := ⟨fun _ _ => rfl, fun _ _ _ => Submodule.zero_mem _⟩

theorem LowersDegree.add {f g : End F M} (h : LowersDegree G f) (h' : LowersDegree G g) : LowersDegree G (f + g) :=
  ⟨fun m hm => by rw [LinearMap.add_apply, h.1 m hm, h'.1 m hm, add_zero],
    fun s m hm => Submodule.add_mem _ (h.2 s m hm) (h'.2 s m hm)⟩

theorem LowersDegree.smul {f : End F M} (h : LowersDegree G f) (a : F) : LowersDegree G (a • f) :=
  ⟨fun m hm => by rw [LinearMap.smul_apply, h.1 m hm, smul_zero],
    fun s m hm => Submodule.smul_mem _ a (h.2 s m hm)⟩

theorem lowersDegree_of_mem_span {O : Set (End F M)} (h : ∀ f ∈ O, LowersDegree G f) :
    ∀ f ∈ Submodule.span F O, LowersDegree G f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact lowersDegree_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

/-- Linear combinations of commuting variables are commuting variables. -/
theorem CommutingMaps.span {O : Set (End F M)} (h : CommutingMaps G O) :
    CommutingMaps G (Submodule.span F O : Set (End F M)) :=
  ⟨lowersDegree_of_mem_span h.lowers, fun f hf =>
    Commute.span_right fun g hg => Commute.span_left (fun f' hf' => h.commute f' hf' g hg) f hf⟩

theorem lowerBy_le_component {σ : Type} {v : σ → End F M} (h : ∀ i, LowersDegree G (v i)) {s : ℕ} {P : Submodule F M}
    (hP : P ≤ G s) (j : ℕ) : lowerBy v j P ≤ G (s - j) :=
  lowerBy_le (fun j => G (s - j)) hP (fun _ i _ hm => (h i).mem hm) j

/-! ## Homomorphisms -/

theorem Intertwines.pow {Θ : M →ₗ[F] M'} {f : End F M} {f' : End F M'} (h : Intertwines G Θ f f') (k : ℕ)
    {s : ℕ} {m : M} (hm : m ∈ G s) : Θ ((f ^ k) m) = (f' ^ k) (Θ m) := by
  induction k with
  | zero => rw [pow_zero, End.one_apply, pow_zero, End.one_apply]
  | succ k ih => rw [pow_succ', End.mul_apply, pow_succ', End.mul_apply, h.2 _ _ (h.1.pow_mem k hm), ih]

theorem map_lowerBy_of_intertwines {σ : Type} {Θ : M →ₗ[F] M'} {v : σ → End F M} {v' : σ → End F M'}
    (h : ∀ i, Intertwines G Θ (v i) (v' i)) {s : ℕ} {P : Submodule F M} (hP : P ≤ G s) (j : ℕ) :
    (lowerBy v j P).map Θ = lowerBy v' j (P.map Θ) :=
  lowerBy_map_on (fun j i m hm => (h i).2 _ m (lowerBy_le_component (fun i => (h i).1) hP j hm)) j

theorem mem_moduloPowers_of_intertwines {Λ : Type} {Θ : M →ₗ[F] M'} {S : Finset Λ} {y : Λ → End F M} {y' : Λ → End F M'}
    {k : Λ → ℕ} (h : ∀ l ∈ S, Intertwines G Θ (y l) (y' l)) {s : ℕ} {T' : Submodule F M'} {m : M}
    (hm : m ∈ moduloPowers (G s) S y k) (hT : Θ m ∈ T') : Θ m ∈ moduloPowers T' S y' k :=
  mem_moduloPowers.2 ⟨hT, fun l hl => by
    rw [← (h l hl).pow (k l) (mem_moduloPowers.1 hm).1, (mem_moduloPowers.1 hm).2 l hl, map_zero]⟩

/-! ## Direct sums -/

variable (W : Type)

theorem lowersDegree_diag {f : End F M} (h : LowersDegree G f) : LowersDegree (fun s => vectors W (G s)) (diag W f) :=
  ⟨fun _ hφ => funext fun w => h.1 _ (mem_vectors.1 hφ w), fun s _ hφ w hw => h.2 s _ (hφ w hw)⟩

theorem IsGenerated.copies [Fintype W] {n : ℕ} {x : Fin n → End F M} (h : IsGenerated G x) :
    IsGenerated (fun s => vectors W (G s)) fun j => diag W (x j) where
  finDim s := have := h.finDim s; inferInstance
  lowers j := lowersDegree_diag W (h.lowers j)
  commute i j := commute_diag W (h.commute i j)
  generated s _ hφ H := funext fun w => h.generated s _ (mem_vectors.1 hφ w) fun j => congrFun (H j) w

theorem IsFree.copies [Fintype W] {n : ℕ} {x : Fin n → End F M} (h : IsFree G x) :
    IsFree (fun s => vectors W (G s)) fun j => diag W (x j) where
  isGenerated := h.isGenerated.copies W
  le_dim s := by
    have := h.isGenerated.finDim
    rw [dim_vectors, dim_vectors, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.le_dim s) (Nat.cast_nonneg _)

variable {W} {σ : Type} [Fintype σ] [Fintype W]

theorem lowersDegree_matrixOf (c : σ → Matrix W W F) {v : σ → End F M} (h : ∀ i, LowersDegree G (v i)) :
    LowersDegree (fun s => vectors W (G s)) (matrixOf c v) :=
  ⟨fun φ hφ => funext fun a => by simp [matrixOf_apply, (h _).1 _ (mem_vectors.1 hφ _)],
    fun s _ => matrixOf_mem c v fun i => (h i).2 s⟩

theorem lowersDegree_shiftSum (up : σ → ℕ → ℕ) {Y : σ → End F M} (h : ∀ b, LowersDegree G (Y b)) :
    LowersDegree (fun s => vectors ℕ (G s)) (shiftSum up Y) :=
  ⟨fun _ hφ => funext fun _ => Finset.sum_eq_zero fun b _ => (h b).1 _ (mem_vectors.1 hφ _),
    fun s _ hφ => mem_vectors.2 fun _ => sum_mem fun b _ => (h b).2 s _ (mem_vectors.1 hφ _)⟩

end Froberg.Dual
