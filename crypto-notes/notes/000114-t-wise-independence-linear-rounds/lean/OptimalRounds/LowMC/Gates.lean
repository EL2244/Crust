import OptimalRounds.LowMC.Functionals
import OptimalRounds.LowMC.Pairs

/-!
# Maps that add functions of some bits to others

A pair of permutations acts on the points `(ς, v)`, where `v` is a block and the extra bit `ς` says which copy it is in.
For a set `T` of target bits and a space `Ψ` of functions of the other bits and of `ς`, the group `gates T Ψ` adds an
element of `Ψ` to each target bit. The paper's groups `𝒩ⱼ`, `D`, `Z`, `X₁` and `X₂` all have this form.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset

variable {ι : Type} {η γ : Pair ι} {T Y Y' : Finset ι}

/-! ## Points, and functions of a point -/

/-- The bit `ς` that names a copy, and a block. -/
abbrev Point (ι : Type) := ZMod 2 × (ι → ZMod 2)

/-- The permutation that a pair applies in copy `ς`. -/
def copy (η : Pair ι) (ς : ZMod 2) : Perm (ι → ZMod 2) := if ς = 0 then η.1 else η.2

@[simp] theorem copy_one (ς : ZMod 2) : copy (1 : Pair ι) ς = 1 := ite_self _

@[simp] theorem copy_mul (η γ : Pair ι) (ς : ZMod 2) : copy (η * γ) ς = copy η ς * copy γ ς := by
  unfold copy; split_ifs <;> rfl

@[simp] theorem copy_same (π : Perm (ι → ZMod 2)) (ς : ZMod 2) : copy (π, π) ς = π := ite_self _

theorem copy_mk (π : ZMod 2 → Perm (ι → ZMod 2)) (ς : ZMod 2) : copy (π 0, π 1) ς = π ς := by
  rcases zero_or_one ς with rfl | rfl
  exacts [ite_eq_left rfl, ite_eq_right (by decide)]

theorem pair_ext (h : ∀ ς v i, copy η ς v i = copy γ ς v i) : η = γ :=
  Prod.ext (Equiv.ext fun v => funext (h 0 v)) (Equiv.ext fun v => funext (h 1 v))

/-- Bit `i` of the block, as a function of the point. -/
def bit (i : ι) (p : Point ι) : ZMod 2 := p.2 i

/-- A function of the point after `η`, read as a function of the point before it. -/
def pull (η : Pair ι) : (Point ι → ZMod 2) →ₗ[ZMod 2] Point ι → ZMod 2 :=
  LinearMap.funLeft _ _ fun p => (p.1, copy η p.1 p.2)

theorem pull_apply (φ : Point ι → ZMod 2) (p : Point ι) : pull η φ p = φ (p.1, copy η p.1 p.2) := rfl

theorem pull_pull (φ : Point ι → ZMod 2) : pull γ (pull η φ) = pull (η * γ) φ := by
  funext p; simp [pull_apply]

@[simp] theorem pull_one (φ : Point ι → ZMod 2) : pull 1 φ = φ := by funext p; simp [pull_apply]

theorem pull_mul (φ ψ : Point ι → ZMod 2) : pull η (φ * ψ) = pull η φ * pull η ψ := rfl

theorem annihilates_map_iff {W : Functional (Point ι)} {Ψ : Space (Point ι)} :
    Annihilates W (Ψ.map (pull η)) ↔ ∀ φ ∈ Ψ, W (pull η φ) = 0 := Submodule.map_le_iff_le_comap

/-- The functions of the bits in `Y` and of `ς`. -/
def functionsOf (Y : Finset ι) : Space (Point ι) where
  carrier := {φ | ∀ ς, DependsOn (fun v => φ (ς, v)) Y}
  zero_mem' _ _ _ _ := rfl
  add_mem' hφ hψ ς _ _ agree := congrArg₂ (· + ·) (hφ ς agree) (hψ ς agree)
  smul_mem' c _ hφ ς _ _ agree := congrArg (c * ·) (hφ ς agree)

theorem square_le_functionsOf {Ψ : Space (Point ι)} (h : Ψ ≤ functionsOf Y) : square Ψ ≤ functionsOf Y :=
  Submodule.mul_le.2 fun _ ha _ hb ς _ _ agree => congrArg₂ (· * ·) (h ha ς agree) (h hb ς agree)

/-! ## Maps of some of the bits -/

/-- `η` reads and writes only the bits in `Y`. -/
structure ActsOn (Y : Finset ι) (η : Pair ι) : Prop where
  outside : ∀ ς v, ∀ i ∉ Y, copy η ς v i = v i
  inside : ∀ ς, ∀ i ∈ Y, DependsOn (copy η ς · i) Y

theorem ActsOn.one : ActsOn Y (1 : Pair ι) := ⟨by simp, fun _ i hi _ _ agree => by simpa using agree i hi⟩

theorem ActsOn.mul (hη : ActsOn Y η) (hγ : ActsOn Y γ) : ActsOn Y (η * γ) where
  outside ς v i hi := by simp [hη.outside _ _ i hi, hγ.outside _ _ i hi]
  inside ς i hi v v' agree := by simpa using hη.inside ς i hi fun j hj => hγ.inside ς j hj agree

theorem ActsOn.inv [Finite ι] (hη : ActsOn Y η) : ActsOn Y η⁻¹ := by
  have powers (k : ℕ) : ActsOn Y (η ^ k) := by
    induction k with
    | zero => exact .one
    | succ k ih => exact pow_succ η k ▸ ih.mul hη
  obtain ⟨k, power⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers η))
  exact power ▸ powers k

theorem ActsOn.mono (hη : ActsOn Y η) (h : Y ⊆ Y') : ActsOn Y' η where
  outside ς v i hi := hη.outside ς v i (mt (@h i) hi)
  inside ς i hi := by
    by_cases mem : i ∈ Y
    · exact (hη.inside ς i mem).mono (coe_subset.2 h)
    · exact fun v v' agree => by simp only [hη.outside _ _ i mem, agree i hi]

theorem ActsOn.commute (hη : ActsOn Y η) (hγ : ActsOn Y' γ) (apart : Disjoint Y Y') : η * γ = γ * η := by
  refine pair_ext fun ς v i => ?_
  simp only [copy_mul, Perm.mul_apply]
  by_cases left : i ∈ Y
  · rw [hγ.outside ς (copy η ς v) i (disjoint_left.1 apart left)]
    exact hη.inside ς i left fun j hj => hγ.outside ς v j (disjoint_left.1 apart hj)
  rw [hη.outside _ _ i left]
  by_cases right : i ∈ Y'
  · exact hγ.inside ς i right fun j hj => (hη.outside ς v j (disjoint_right.1 apart hj)).symm
  · rw [hγ.outside _ _ i right, hγ.outside _ _ i right, hη.outside _ _ i left]

/-- The group of all maps of the bits in `Y`. -/
def actingOn [Finite ι] (Y : Finset ι) : Subgroup (Pair ι) where
  carrier := {η | ActsOn Y η}
  one_mem' := ActsOn.one
  mul_mem' := ActsOn.mul
  inv_mem' := ActsOn.inv

/-! ## Gates -/

variable [DecidableEq ι] {h h' : ι → Point ι → ZMod 2} {Ψ Ψ' : Space (Point ι)}

/-- The block with the bits in `T` set to zero. -/
def clear (T : Finset ι) (v : ι → ZMod 2) (i : ι) : ZMod 2 := if i ∈ T then 0 else v i

@[simp] theorem clear_ite (u v : ι → ZMod 2) : (clear T fun i => if i ∈ T then u i else v i) = clear T v := by
  funext i; by_cases hi : i ∈ T <;> simp [clear, hi]

/-- Add `h i` to each bit `i` in `T`, in copy `ς`. The functions are not shown the bits in `T`. -/
def addInCopy (T : Finset ι) (h : ι → Point ι → ZMod 2) (ς : ZMod 2) : Perm (ι → ZMod 2) where
  toFun v i := if i ∈ T then v i + h i (ς, clear T v) else v i
  invFun v i := if i ∈ T then v i - h i (ς, clear T v) else v i
  left_inv v := by funext i; by_cases hi : i ∈ T <;> simp [hi]
  right_inv v := by funext i; by_cases hi : i ∈ T <;> simp [hi]

/-- Add `h i` to each bit `i` in `T`. -/
def addTo (T : Finset ι) (h : ι → Point ι → ZMod 2) : Pair ι := (addInCopy T h 0, addInCopy T h 1)

theorem copy_addTo (ς : ZMod 2) (v : ι → ZMod 2) :
    copy (addTo T h) ς v = fun i => if i ∈ T then v i + h i (ς, clear T v) else v i := by
  rw [addTo, copy_mk (addInCopy T h)]; rfl

theorem copy_addTo_of_source (source : ∀ i, h i ∈ functionsOf Y) (apart : Disjoint T Y) (ς : ZMod 2) (v : ι → ZMod 2) :
    copy (addTo T h) ς v = fun i => if i ∈ T then v i + h i (ς, v) else v i := by
  have blind (i : ι) : h i (ς, clear T v) = h i (ς, v) := source i ς fun j hj => ite_eq_right (disjoint_right.1 apart hj)
  simp only [copy_addTo, blind]

theorem pull_addTo_bit (source : ∀ i, h i ∈ functionsOf Y) (apart : Disjoint T Y) (i : ι) :
    pull (addTo T h) (bit i) = if i ∈ T then bit i + h i else bit i := by
  funext p
  by_cases hi : i ∈ T <;> simp [pull_apply, bit, copy_addTo_of_source source apart, hi]

theorem addTo_zero : addTo T 0 = 1 := pair_ext fun ς v i => by simp [copy_addTo]

theorem addTo_add : addTo T (h + h') = addTo T h * addTo T h' := pair_ext fun ς v i => by
  by_cases hi : i ∈ T <;> simp [copy_addTo, hi, add_assoc, add_comm (h i _)]

/-- The maps that add an element of `Ψ` to each bit in `T`. -/
def gates (T : Finset ι) (Ψ : Space (Point ι)) : Subgroup (Pair ι) where
  carrier := {η | ∃ h, (∀ i, h i ∈ Ψ) ∧ addTo T h = η}
  one_mem' := ⟨0, fun _ => zero_mem _, addTo_zero⟩
  mul_mem' := by
    rintro _ _ ⟨h, mem, rfl⟩ ⟨h', mem', rfl⟩
    exact ⟨h + h', fun i => add_mem (mem i) (mem' i), addTo_add⟩
  inv_mem' := by
    rintro _ ⟨h, mem, rfl⟩
    exact ⟨-h, fun i => neg_mem (mem i), eq_inv_of_mul_eq_one_left (by rw [← addTo_add, neg_add_cancel, addTo_zero])⟩

theorem addTo_mem (mem : ∀ i, h i ∈ Ψ) : addTo T h ∈ gates T Ψ := ⟨h, mem, rfl⟩

theorem gates_mono (le : Ψ ≤ Ψ') : gates T Ψ ≤ gates T Ψ' := fun _ ⟨h, mem, e⟩ => ⟨h, fun i => le (mem i), e⟩

theorem actsOn_of_mem_gates (source : Ψ ≤ functionsOf Y) (hη : η ∈ gates T Ψ) : ActsOn (T ∪ Y) η := by
  obtain ⟨h, mem, rfl⟩ := hη
  refine ⟨fun ς v i hi => by simp_all [copy_addTo], fun ς i hi v v' agree => ?_⟩
  have same : h i (ς, clear T v) = h i (ς, clear T v') :=
    source (mem i) ς fun j hj => by simp [clear, agree j (mem_union_right _ hj)]
  simp only [copy_addTo, same, agree i hi]

variable [Fintype ι]

/-- A gate is moved through a map of the other bits by rewriting the function that it adds. -/
theorem addTo_mul (hη : ActsOn Tᶜ η) : addTo T h * η = η * addTo T fun i => pull η (h i) := by
  refine pair_ext fun ς v i => ?_
  have target (v : ι → ZMod 2) {i : ι} (hi : i ∈ T) := hη.outside ς v i (by simpa using hi)
  have other (u : ι → ZMod 2) {i : ι} (hi : i ∉ T) :
      copy η ς (fun j => if j ∈ T then u j else v j) i = copy η ς v i :=
    hη.inside ς i (mem_compl.2 hi) fun j hj => ite_eq_right (mem_compl.1 hj)
  have cleared : copy η ς (clear T v) = clear T (copy η ς v) := by
    funext j
    by_cases hj : j ∈ T
    · simp [target _ hj, clear, hj]
    · exact (other 0 hj).trans (ite_eq_right hj).symm
  simp only [copy_mul, Perm.mul_apply, copy_addTo, pull_apply, cleared]
  by_cases hi : i ∈ T
  · simp [target _ hi, hi]
  · rw [ite_eq_right hi, other _ hi]

theorem mem_gates_map_iff (hη : ActsOn Tᶜ η) : γ ∈ gates T (Ψ.map (pull η)) ↔ η * γ * η⁻¹ ∈ gates T Ψ := by
  constructor
  · rintro ⟨h', mem', rfl⟩
    choose h mem pulled using fun i => Submodule.mem_map.1 (mem' i)
    exact ⟨h, mem, by simp only [eq_mul_inv_iff_mul_eq, addTo_mul hη, pulled]⟩
  · rintro ⟨h, mem, conjugate⟩
    rw [eq_mul_inv_iff_mul_eq, addTo_mul hη] at conjugate
    exact ⟨_, fun i => Submodule.mem_map_of_mem (mem i), mul_left_cancel conjugate⟩

end OptimalRounds.LowMC
