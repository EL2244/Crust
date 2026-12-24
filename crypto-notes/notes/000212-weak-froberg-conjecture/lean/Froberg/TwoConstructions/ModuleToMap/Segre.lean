import Froberg.Dual.Graded
/-!
# The source and the target of the map

From a graded space B we form

    Aₑ = Bₑ ⊗ F[t]/(t^N)    and    Xₑ = Bₑ₊₁ ⊗ P_{g(e+1)-1},

and ψ : Xₑ → Aₑ₊₁ is reduction modulo t^N. For g = 1, the Segre product X is the derivative of B. Both spaces are made
of copies of B, one for each degree and power of t.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {g : ℕ} {G : ℕ → Submodule F M}

namespace Segre

/-! ## The labels of the copies -/

/-- A degree `s` and an exponent `a` of t, in A or in X. -/
inductive Index (g : ℕ) : Type
  | inA (s a : ℕ)
  | inX (s a : ℕ) (h : a < g * (s + 1))
  deriving DecidableEq

theorem add_lt {s a : ℕ} (h : a < g * (s + 1)) (b : Fin (g + 1)) : a + b.1 < g * (s + 1 + 1) := by
  rw [Nat.mul_succ g (s + 1)]
  omega

/-- Raise the degree by one, and the exponent by `b`. -/
def up (b : Fin (g + 1)) : Index g → Index g
  | .inA s a => .inA (s + 1) (a + b.1)
  | .inX s a h => .inX (s + 1) (a + b.1) (add_lt h b)

theorem up_comm (b b' : Fin (g + 1)) (q : Index g) : up b (up b' q) = up b' (up b q) := by
  cases q <;> simp only [up, Nat.add_right_comm _ b'.1 b.1]

/-- The labels of Aₛ. -/
def targetIndices (g N s : ℕ) : Finset (Index g) := (Finset.range N).image (Index.inA s)

/-- The labels of Xₛ. -/
def sourceIndices (g s : ℕ) : Finset (Index g) :=
  Finset.univ.image fun a : Fin (g * (s + 1)) => Index.inX s a.1 a.2

theorem mem_targetIndices {N s : ℕ} {q : Index g} : q ∈ targetIndices g N s ↔ ∃ a < N, Index.inA s a = q := by
  simp only [targetIndices, Finset.mem_image, Finset.mem_range]

theorem mem_sourceIndices {s : ℕ} {q : Index g} : q ∈ sourceIndices g s ↔ ∃ a h, Index.inX s a h = q := by
  simp [sourceIndices, Fin.exists_iff]

theorem inA_mem {N s s' a : ℕ} : Index.inA s' a ∈ targetIndices g N s ↔ s' = s ∧ a < N := by
  grind [mem_targetIndices]

theorem inX_notMem {N s s' a : ℕ} {h : a < g * (s' + 1)} : Index.inX s' a h ∉ targetIndices g N s := by
  simp [mem_targetIndices]

theorem inA_notMem {s s' a : ℕ} : Index.inA s' a ∉ sourceIndices g s := by simp [mem_sourceIndices]

theorem inX_mem {s s' a : ℕ} {h : a < g * (s' + 1)} : Index.inX s' a h ∈ sourceIndices g s ↔ s' = s :=
  mem_sourceIndices.trans ⟨fun ⟨_, _, e⟩ => by cases e; rfl, fun e => by subst e; exact ⟨a, h, rfl⟩⟩

/-! ## The two graded spaces -/

/-- The target A. -/
def target (g N : ℕ) (G : ℕ → Submodule F M) (s : ℕ) : Submodule F (Index g → M) :=
  supportedOn (targetIndices g N s) (G s)

/-- The source X. -/
def source (g : ℕ) (G : ℕ → Submodule F M) (s : ℕ) : Submodule F (Index g → M) :=
  supportedOn (sourceIndices g s) (G (s + 1))

instance (g N s : ℕ) [FiniteDimensional F (G s)] : FiniteDimensional F (target g N G s) := by
  rw [target]; infer_instance

instance (g s : ℕ) [FiniteDimensional F (G (s + 1))] : FiniteDimensional F (source g G s) := by
  rw [source]; infer_instance

theorem dim_target (g N s : ℕ) [FiniteDimensional F (G s)] : dim (target g N G s) = N * dim (G s) := by
  unfold target targetIndices
  rw [dim_supportedOn, Finset.card_image_of_injective _ fun a b e => (Index.inA.inj e).2,
    Finset.card_range]

theorem dim_source (g s : ℕ) [FiniteDimensional F (G (s + 1))] :
    dim (source g G s) = g * (s + 1) * dim (G (s + 1)) := by
  unfold source sourceIndices
  rw [dim_supportedOn, Finset.card_image_of_injective _ fun a b e => Fin.ext (Index.inX.inj e).2,
    Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_succ]

theorem target_ext {N s : ℕ} {φ : Index g → M} (hφ : φ ∈ target g N G s)
    (h : ∀ a, φ (.inA s a) = 0) : φ = 0 := funext fun q => by
  by_cases hq : q ∈ targetIndices g N s
  · obtain ⟨a, _, rfl⟩ := mem_targetIndices.1 hq
    exact h a
  · exact hφ.2 q hq

theorem source_ext {s : ℕ} {φ : Index g → M} (hφ : φ ∈ source g G s)
    (h : ∀ a h, φ (.inX s a h) = 0) : φ = 0 := funext fun q => by
  by_cases hq : q ∈ sourceIndices g s
  · obtain ⟨a, ha, rfl⟩ := mem_sourceIndices.1 hq
    exact h a ha
  · exact hφ.2 q hq

/-! ## A map Y(t) on B acts on both -/

theorem commute_shiftSum {Y Y' : Fin (g + 1) → End F M} (h : ∀ b b', Commute (Y b) (Y' b')) :
    Commute (shiftSum up Y) (shiftSum up Y') := LinearMap.ext fun φ => funext fun q => by
  simp only [End.mul_apply, shiftSum_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by
    rw [(h b b').apply_comm, up_comm]

theorem lowersDegree_supportedOn {Y : Fin (g + 1) → End F M} (J : ℕ → Finset (Index g)) (H : ℕ → Submodule F M)
    (hJ : ∀ b q s, up b q ∈ J s → s ≠ 0 ∧ q ∈ J (s - 1)) (hY : ∀ b s, ∀ m ∈ H (s + 1), Y b m ∈ H s) :
    LowersDegree (fun s => supportedOn (J s) (H s)) (shiftSum up Y) := by
  refine ⟨fun φ hφ => funext fun q => ?_, fun s φ hφ => mem_supportedOn.2 ⟨fun q => ?_, fun q hq => ?_⟩⟩ <;>
    rw [shiftSum_apply]
  · exact Finset.sum_eq_zero fun b _ => by rw [hφ.2 _ fun h => (hJ b q 0 h).1 rfl, map_zero]
  · exact Submodule.sum_mem _ fun b _ => hY b s _ (hφ.1 _)
  · exact Finset.sum_eq_zero fun b _ => by rw [hφ.2 _ fun h => hq (hJ b q _ h).2, map_zero]

theorem lowersDegree_target (N : ℕ) {Y : Fin (g + 1) → End F M} (h : ∀ b, LowersDegree G (Y b)) :
    LowersDegree (target g N G) (shiftSum up Y) :=
  lowersDegree_supportedOn (targetIndices g N) G (fun b q s hq => by
    cases q with
    | inA s' a =>
      have := (inA_mem (s' := s' + 1) (a := a + b.1)).1 hq
      exact ⟨by omega, inA_mem.2 (by omega)⟩
    | inX s' a h => exact (inX_notMem (h := add_lt h b) hq).elim) fun b => (h b).2

theorem lowersDegree_source {Y : Fin (g + 1) → End F M} (h : ∀ b, LowersDegree G (Y b)) :
    LowersDegree (source g G) (shiftSum up Y) :=
  lowersDegree_supportedOn (sourceIndices g) (fun s => G (s + 1)) (fun b q s hq => by
    cases q with
    | inA s' a => exact (inA_notMem (s' := s' + 1) (a := a + b.1) hq).elim
    | inX s' a h =>
      have := (inX_mem (h := add_lt h b)).1 hq
      exact ⟨by omega, inX_mem.2 (by omega)⟩) fun b s => (h b).2 (s + 1)

/-- On the target, a power of Y(t) acts as it does on sequences of coefficients. -/
theorem pow_apply_inA (Y : Fin (g + 1) → End F M) (d s : ℕ) (φ : Index g → M) (a : ℕ) :
    (shiftSum up Y ^ d) φ (.inA s a) = (polyMap Y ^ d) (fun a => φ (.inA (s + d) a)) a := by
  induction d generalizing φ with
  | zero => simp
  | succ d ih => rw [pow_succ, End.mul_apply, pow_succ, End.mul_apply, ih]; rfl

/-! ## The map between them -/

/-- The transpose of reduction modulo t^N. -/
def reduction (g : ℕ) : End F (Index g → M) := LinearMap.pi fun q =>
  match q with
  | .inA _ _ => (0 : (Index g → M) →ₗ[F] M)
  | .inX s a _ => (LinearMap.proj (Index.inA (s + 1) a) : (Index g → M) →ₗ[F] M)

theorem commute_reduction (Y : Fin (g + 1) → End F M) : Commute (reduction g) (shiftSum up Y) :=
  LinearMap.ext fun φ => funext fun q => by
    cases q with
    | inA s a => exact (Fintype.sum_eq_zero _ fun b => map_zero (Y b)).symm
    | inX s a h => rfl

theorem reduction_zero {N : ℕ} {φ : Index g → M} (hφ : φ ∈ target g N G 0) : reduction (F := F) g φ = 0 :=
  funext fun q => by
    cases q with
    | inA s a => rfl
    | inX s a h => exact hφ.2 (.inA (s + 1) a) fun H => Nat.succ_ne_zero s (inA_mem.1 H).1

theorem reduction_mem {N s : ℕ} {φ : Index g → M} (hφ : φ ∈ target g N G (s + 1)) :
    reduction (F := F) g φ ∈ source g G s := by
  refine mem_supportedOn.2 ⟨fun q => ?_, fun q hq => ?_⟩
  · cases q with
    | inA s' a => exact Submodule.zero_mem _
    | inX s' a h => exact hφ.1 (.inA (s' + 1) a)
  · cases q with
    | inA s' a => rfl
    | inX s' a h =>
      exact hφ.2 (.inA (s' + 1) a) fun H => hq (inX_mem.2 (Nat.succ.inj (inA_mem.1 H).1))

end Segre

end Froberg.Dual
