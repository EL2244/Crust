import DepthHierarchy.Formulas.ThreeCNF
/-!
# Elementary facts about the sequent calculus

Negation, size, and the inclusions `LK_d ⊆ LK_{d,1} ⊆ LK_{d,2} ⊆ … ⊆ LK_{d+1}`.
-/
namespace DepthHierarchy.LK
open ProofSystems
variable {V : Type} {φ θ : Formula V} {Θ : List (Formula V)} {d d' k k' : ℕ}

namespace Formula

@[elab_as_elim, induction_eliminator]
theorem induction {motive : Formula V → Prop} (lit : ∀ l, motive (.lit l))
    (or : ∀ Θ, (∀ θ ∈ Θ, motive θ) → motive (.or Θ)) (and : ∀ Θ, (∀ θ ∈ Θ, motive θ) → motive (.and Θ))
    (φ : Formula V) : motive φ :=
  Formula.rec (motive_1 := motive) (motive_2 := fun Θ => ∀ θ ∈ Θ, motive θ) lit or and (by simp)
    (fun _ _ h₁ h₂ => List.forall_mem_cons.2 ⟨h₁, h₂⟩) φ

@[simp] theorem neg_lit (l : Literal V) : (lit l).neg = lit (negate l) := by rw [neg]
@[simp] theorem neg_or (Θ : List (Formula V)) : (or Θ).neg = and (Θ.map neg) := by rw [neg]
@[simp] theorem neg_and (Θ : List (Formula V)) : (and Θ).neg = or (Θ.map neg) := by rw [neg]

@[simp] theorem size_lit (l : Literal V) : (lit l).size = 1 := by rw [size]
@[simp] theorem size_or (Θ : List (Formula V)) : (or Θ).size = (Θ.map size).sum + 1 := by rw [size]
@[simp] theorem size_and (Θ : List (Formula V)) : (and Θ).size = (Θ.map size).sum + 1 := by rw [size]

@[simp] theorem neg_neg (φ : Formula V) : φ.neg.neg = φ := by
  induction φ with
  | lit l => simp
  | or Θ ih | and Θ ih => simpa using List.map_congr_left (f := neg ∘ neg) (g := id) ih

@[simp] theorem neg_comp_neg : neg ∘ neg = (id : Formula V → Formula V) := funext neg_neg

@[simp] theorem size_neg (φ : Formula V) : φ.neg.size = φ.size := by
  induction φ with
  | lit l => simp
  | or Θ ih | and Θ ih => simp [List.map_congr_left (f := size ∘ neg) (g := size) ih]

theorem size_pos (φ : Formula V) : 0 < φ.size := by cases φ <;> simp

end Formula

namespace Line

@[simp] theorem size_nil : Line.size ([] : Line V) = 1 := rfl

@[simp] theorem size_cons (φ : Formula V) (Γ : Line V) : Line.size (φ :: Γ) = φ.size + Line.size Γ := by
  simp [Line.size, Nat.add_assoc]

theorem size_append (Γ Δ : Line V) : Line.size (Γ ++ Δ) + 1 = Line.size Γ + Line.size Δ := by
  simp only [Line.size, List.map_append, List.sum_append]; omega

theorem size_lt_of_mem {Γ : Line V} (h : φ ∈ Γ) : φ.size < Line.size Γ :=
  Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem h))

theorem length_lt_size (Γ : Line V) : Γ.length < Line.size Γ := by
  simpa [Line.size] using List.length_le_sum_of_one_le (Γ.map Formula.size) (List.forall_mem_map.2 fun φ _ => φ.size_pos)

end Line

theorem length_le_size (lines : List (Line V)) : lines.length ≤ size lines := by
  simpa [size] using List.length_le_sum_of_one_le (lines.map Line.size) (List.forall_mem_map.2 fun _ _ => Nat.succ_pos _)

theorem size_le_of_mem {lines : List (Line V)} {Γ} (h : Γ ∈ lines) : Line.size Γ ≤ size lines :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem Depth.mono (h : Depth d φ) (hd : d ≤ d') : Depth d' φ := by
  induction h generalizing d' with
  | lit l => exact .lit l
  | or _ ih => obtain _ | d' := d'; omega; exact .or fun θ hθ => ih θ hθ (by omega)
  | and _ ih => obtain _ | d' := d'; omega; exact .and fun θ hθ => ih θ hθ (by omega)

theorem Depth.neg (h : Depth d φ) : Depth d φ.neg := by
  induction h with
  | lit l => rw [Formula.neg_lit]; exact .lit _
  | or _ ih => rw [Formula.neg_or]; exact .and (List.forall_mem_map.2 ih)
  | and _ ih => rw [Formula.neg_and]; exact .or (List.forall_mem_map.2 ih)

theorem DepthFanIn.mono (h : DepthFanIn d k φ) (hd : d ≤ d') (hk : k ≤ k') : DepthFanIn d' k' φ := by
  induction h generalizing d' with
  | lit l => exact .lit l
  | bottomOr h => exact .bottomOr (h.trans hk)
  | bottomAnd h => exact .bottomAnd (h.trans hk)
  | or _ ih => obtain _ | d' := d'; omega; exact .or fun θ hθ => ih θ hθ (by omega) hk
  | and _ ih => obtain _ | d' := d'; omega; exact .and fun θ hθ => ih θ hθ (by omega) hk

theorem map_neg_map_lit (ls : List (Literal V)) : (ls.map Formula.lit).map Formula.neg = (ls.map negate).map .lit := by
  simp

theorem DepthFanIn.neg (h : DepthFanIn d k φ) : DepthFanIn d k φ.neg := by
  induction h with
  | lit l => rw [Formula.neg_lit]; exact .lit _
  | bottomOr h => rw [Formula.neg_or, map_neg_map_lit]; exact .bottomAnd (by simpa using h)
  | bottomAnd h => rw [Formula.neg_and, map_neg_map_lit]; exact .bottomOr (by simpa using h)
  | or _ ih => rw [Formula.neg_or]; exact .and (List.forall_mem_map.2 ih)
  | and _ ih => rw [Formula.neg_and]; exact .or (List.forall_mem_map.2 ih)

/-- `LK_d ⊆ LK_{d,k}`. -/
theorem Depth.depthFanIn (h : Depth d φ) : DepthFanIn d k φ := by
  induction h with
  | lit l => exact .lit l
  | or _ ih => exact .or ih
  | and _ ih => exact .and ih

/-- `LK_{d,k} ⊆ LK_{d+1}`. -/
theorem DepthFanIn.depth (h : DepthFanIn d k φ) : Depth (d + 1) φ := by
  induction h with
  | lit l => exact .lit l
  | bottomOr => exact .or (List.forall_mem_map.2 fun l _ => .lit l)
  | bottomAnd => exact .and (List.forall_mem_map.2 fun l _ => .lit l)
  | or _ ih => exact .or ih
  | and _ ih => exact .and ih

theorem Depth.of_or (h : Depth d (.or Θ)) (hθ : θ ∈ Θ) : Depth d θ := by
  cases h with | or h => exact (h θ hθ).mono (Nat.le_succ _)

theorem Depth.of_and (h : Depth d (.and Θ)) (hθ : θ ∈ Θ) : Depth d θ := by
  cases h with | and h => exact (h θ hθ).mono (Nat.le_succ _)

theorem DepthFanIn.of_or (h : DepthFanIn d k (.or Θ)) (hθ : θ ∈ Θ) : DepthFanIn d k θ := by
  cases h with
  | bottomOr => obtain ⟨l, -, rfl⟩ := List.mem_map.1 hθ; exact .lit l
  | or h => exact (h θ hθ).mono (Nat.le_succ _) le_rfl

theorem DepthFanIn.of_and (h : DepthFanIn d k (.and Θ)) (hθ : θ ∈ Θ) : DepthFanIn d k θ := by
  cases h with
  | bottomAnd => obtain ⟨l, -, rfl⟩ := List.mem_map.1 hθ; exact .lit l
  | and h => exact (h θ hθ).mono (Nat.le_succ _) le_rfl

theorem Refutation.mono {A A' : Formula V → Prop} {τ : CNF V} {lines} (h : Refutation A τ lines) (hA : ∀ φ, A φ → A' φ) :
    Refutation A' τ lines :=
  ⟨h.derivation, h.empty, fun Γ hΓ φ hφ => hA φ (h.allowed Γ hΓ φ hφ)⟩

end DepthHierarchy.LK
