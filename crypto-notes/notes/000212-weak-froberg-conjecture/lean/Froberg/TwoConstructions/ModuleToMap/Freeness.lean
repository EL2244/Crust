import Froberg.TwoConstructions.ModuleToMap.MatricesOnLine
import Froberg.TwoConstructions.ModuleToMap.Segre
/-!
# The source and the target are free

Step 1 of Proposition 9.2. Let xⱼ act as xⱼ ⊗ (t^g - pⱼ), for distinct nonzero scalars pⱼ. These polynomials are units
modulo t^N, so the target is free over S. The source needs one more variable. The sum x₁ + ⋯ + xₙ will do, and so a
general Yᵢ(t) will do as well.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {n g : ℕ} {G : ℕ → Submodule F M} {x : Fin n → End F M}

namespace Segre

/-- The map f ⊗ (t^g - p). -/
def newVar (g : ℕ) (p : F) (f : End F M) : End F (Index g → M) :=
  shiftSum up fun b => ((if b = Fin.last g then (1 : F) else 0) - if b = 0 then p else 0) • f

theorem of_newVar_eq_zero {p : F} {f : End F M} {φ : Index g → M} (h : newVar g p f φ = 0) (q : Index g) :
    f (φ (up (Fin.last g) q)) = p • f (φ (up 0 q)) := by
  have h1 : ∑ b, ((if b = Fin.last g then (1 : F) else 0) - if b = 0 then p else 0) •
    f (φ (up b q)) = 0 := congrFun h q
  simpa [sub_smul, sub_eq_zero] using h1

/-- The target is free. -/
theorem isFree_target (h : IsFree G x) (hg : 1 ≤ g) {p : Fin n → F} (hp : ∀ j, p j ≠ 0) (N : ℕ) :
    IsFree (target g N G) fun j => newVar g (p j) (x j) := by
  have := h.isGenerated.finDim
  refine ⟨⟨inferInstance, fun j => lowersDegree_target N fun b => (h.isGenerated.lowers j).smul _,
    fun i j => commute_shiftSum fun b b' => ((h.isGenerated.commute i j).smul_left _).smul_right _,
    fun s φ hφ H => ?_⟩, fun s => ?_⟩
  -- Go down from the highest power of t.
  · have key : ∀ t a, N ≤ a + t → φ (.inA (s + 1) a) = 0 := by
      intro t
      induction t with
      | zero => exact fun a ha => hφ.2 _ fun hq => by have := inA_mem.1 hq; omega
      | succ t ih =>
        refine fun a ha => h.isGenerated.generated s _ (hφ.1 _) fun j => ?_
        have h1 : x j (φ (.inA (s + 1) (a + g))) = p j • x j (φ (.inA (s + 1) a)) :=
          of_newVar_eq_zero (H j) (.inA s a)
        rw [ih (a + g) (by omega), map_zero] at h1
        exact (smul_eq_zero.1 h1.symm).resolve_left (hp j)
    exact target_ext hφ fun a => key N a (Nat.le_add_left _ _)
  · rw [dim_target, dim_target, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.le_dim s) (Nat.cast_nonneg _)

/-- If the source is generated in degree one, then it is generated in every degree. -/
theorem source_generated {Λ : Type} (L : MatricesOnLine F n Λ g) (hg : 1 ≤ g) {i : Λ} {p : Fin n → F}
    (h : L.GeneratesSource i p) (s : ℕ) :
    ∀ φ ∈ source g L.G (s + 1), (∀ j, newVar g (p j) (L.x j) φ = 0) → shiftSum up (L.Y i) φ = 0 → φ = 0 := by
  induction s with
  | zero =>
    intro φ hφ hx hy
    -- This is the hypothesis, for the sequence χ of the coefficients of φ.
    obtain ⟨χ, h1, h2⟩ : ∃ χ : ℕ → L.M, (∀ a (h : a < g * (0 + 1 + 1)), χ a = φ (.inX (0 + 1) a h)) ∧
        ∀ a, ¬ a < g * (0 + 1 + 1) → χ a = 0 :=
      ⟨fun a => if h : a < g * (0 + 1 + 1) then φ (.inX (0 + 1) a h) else 0,
        fun a h => dite_eq_left h, fun a h => dite_eq_right h⟩
    have h0 : χ = 0 := by
      refine h χ (mem_supportedOn.2 ⟨fun a => ?_, fun a ha => h2 a ?_⟩) (fun j a ha => ?_) fun a ha => ?_
      · by_cases ha : a < g * (0 + 1 + 1)
        · rw [h1 a ha]; exact hφ.1 _
        · rw [h2 a ha]; exact Submodule.zero_mem _
      · rw [Finset.mem_range] at ha; omega
      · rw [h1 (a + g) (by omega), h1 a (by omega)]
        exact of_newVar_eq_zero (hx j) (.inX 0 a (by omega))
      · have ha' : a < g * (0 + 1) := by omega
        have h3 := congrFun hy (.inX 0 a ha')
        rw [shiftSum_apply] at h3
        exact (Finset.sum_congr rfl fun b _ => congrArg (L.Y i b) (h1 _ (add_lt ha' b))).trans h3
    exact source_ext hφ fun a ha => (h1 a ha).symm.trans (congrFun h0 a)
  | succ s ih =>
    intro φ hφ hx hy
    -- The maps xⱼ ⊗ t^b commute with the variables and reach every coefficient.
    refine source_ext hφ fun a' ha' => L.free.isGenerated.generated _ _ (hφ.1 _) fun j => ?_
    obtain ⟨a, b, ha, rfl⟩ : ∃ (a : ℕ) (b : Fin (g + 1)), a < g * (s + 1 + 1) ∧ a' = a + b.1 := by
      have h1 : g * (s + 1 + 1 + 1) = g * (s + 1 + 1) + g := Nat.mul_succ _ _
      have h2 : g * (s + 1 + 1) = g * (s + 1) + g := Nat.mul_succ _ _
      exact ⟨a' - g, ⟨min a' g, by omega⟩, by omega, show a' = a' - g + min a' g by omega⟩
    have h0 : shiftSum up (fun b' => (if b' = b then (1 : F) else 0) • L.x j) φ = 0 := by
      refine ih _ ((lowersDegree_source fun b' => (L.free.isGenerated.lowers j).smul _).2 _ φ hφ) (fun j' => ?_) ?_
      · have hc : Commute (newVar g (p j') (L.x j'))
            (shiftSum up fun b' => (if b' = b then (1 : F) else 0) • L.x j) :=
          commute_shiftSum fun _ _ => ((L.free.isGenerated.commute j' j).smul_left _).smul_right _
        rw [hc.apply_comm, hx j', map_zero]
      · have hc : Commute (shiftSum up (L.Y i))
            (shiftSum up fun b' => (if b' = b then (1 : F) else 0) • L.x j) :=
          commute_shiftSum fun b₁ _ => ((L.isLinearMatrix i b₁).2 j).symm.smul_right _
        rw [hc.apply_comm, hy, map_zero]
    have h1 : ∑ b', (if b' = b then (1 : F) else 0) • L.x j (φ (up b' (.inX (s + 1) a ha))) = 0 :=
      congrFun h0 (.inX (s + 1) a ha)
    simpa [up] using h1

/-- With x₁ + ⋯ + xₙ as the extra variable, the source is generated in degree one. -/
theorem sum_generates (h : IsGenerated G x) {p : Fin n → F} (hp : Function.Injective p) :
    ∀ φ ∈ supportedOn (Finset.range (2 * g)) (G 2), (∀ j, ∀ a < g, x j (φ (a + g)) = p j • x j (φ a)) →
    (∀ a < g, ∑ b : Fin (g + 1), ((if b = 0 then (1 : F) else 0) • ∑ j, x j) (φ (a + b.1)) = 0) →
    φ = 0 := by
  intro φ hφ hx hy
  have low : ∀ a < g, φ a = 0 := by
    intro a ha
    -- A product of two different variables is reached because pⱼ ≠ pⱼ'. The sum then reaches the squares.
    have mixed : ∀ j j', j' ≠ j → x j (x j' (φ a)) = 0 := fun j j' hne => by
      have e := (h.commute j j').apply_comm (φ (a + g))
      rw [hx j a ha, hx j' a ha, map_smul, map_smul, (h.commute j' j).apply_comm, ← sub_eq_zero, ← sub_smul] at e
      exact (smul_eq_zero.1 e).resolve_left fun e' => hne (hp (sub_eq_zero.1 e'))
    have sum : ∑ j, x j (φ a) = 0 := by
      simp only [LinearMap.smul_apply] at hy
      simpa using hy a ha
    refine h.generated 1 _ (hφ.1 a) fun j' => h.generated 0 _ ((h.lowers j').2 1 _ (hφ.1 a)) fun j => ?_
    by_cases hne : j' = j
    · have square := congrArg (x j) sum
      rw [map_sum, map_zero, Fintype.sum_eq_single j (mixed j)] at square
      rw [hne, square]
    · exact mixed j j' hne
  funext a
  by_cases h1 : a < g
  · exact low a h1
  by_cases h2 : a < 2 * g
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + g := ⟨a - g, by omega⟩
    exact h.generated 1 _ (hφ.1 _) fun j => by
      rw [hx j a (by omega), low a (by omega), map_zero, smul_zero]
  · exact hφ.2 a fun h => h2 (Finset.mem_range.1 h)

end Segre

/-- Some tuple of matrices makes the source free. -/
theorem exists_generatesSource {Λ : Type} (i : Λ) (p : Fin n → F) (hp : Function.Injective p) :
    ∃ L : MatricesOnLine F n Λ g, L.GeneratesSource i p := by
  have linear := commutingMaps_linearForms F n
  have hx (j) : ringVar F n j ∈ Submodule.span F (Set.range (ringVar F n)) := Submodule.subset_span ⟨j, rfl⟩
  have hY (b : Fin (g + 1)) :
      (if b = 0 then (1 : F) else 0) • ∑ j, ringVar F n j ∈ Submodule.span F (Set.range (ringVar F n)) :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => hx j)
  exact ⟨{
    M := (Fin n → ℕ) → F
    G := ringComponent F n
    x := ringVar F n
    Y := fun _ b => (if b = 0 then (1 : F) else 0) • ∑ j, ringVar F n j
    free := isFree_ring n
    isLinearMatrix := fun _ b => ⟨linear.lowers _ (hY b), fun j => linear.commute _ (hx j) _ (hY b)⟩
    commute := fun _ _ _ b b' => linear.commute _ (hY b) _ (hY b')
    pos := by simp [dim_ringComponent] },
    Segre.sum_generates (isFree_ring n).isGenerated hp⟩

end Froberg.Dual
