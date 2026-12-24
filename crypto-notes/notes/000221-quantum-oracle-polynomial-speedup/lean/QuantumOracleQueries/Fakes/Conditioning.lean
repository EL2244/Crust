import QuantumOracleQueries.Definitions.QuantumQueries
import Shared.Probability.Basic

/-!
# The real oracle is distributed like a fake

Whatever an algorithm with classical queries has read, the unread values are still uniform.
-/

noncomputable section
namespace QuantumOracleQueries
open Function

variable {X Y Out : Type} [DecidableEq X]

/-! ## Reprogramming -/

/-- The positions on which a partial assignment is defined. -/
def dom (ρ : List (X × Y)) : Finset X := (ρ.map Prod.fst).toFinset

@[simp] theorem dom_nil : dom ([] : List (X × Y)) = ∅ := by simp [dom]

@[simp] theorem dom_cons (p : X × Y) (ρ : List (X × Y)) : dom (p :: ρ) = insert p.1 (dom ρ) := by simp [dom]

@[simp] theorem dom_append (σ ρ : List (X × Y)) : dom (σ ++ ρ) = dom σ ∪ dom ρ := by
  ext i
  simp only [dom, List.mem_toFinset, List.map_append, List.mem_append, Finset.mem_union]

theorem card_dom_le (ρ : List (X × Y)) : (dom ρ).card ≤ ρ.length := (List.toFinset_card_le _).trans_eq (List.length_map _)

@[simp] theorem reprogram_nil (G : X → Y) : reprogram [] G = G := rfl

@[simp] theorem reprogram_cons (p : X × Y) (ρ : List (X × Y)) (G : X → Y) :
    reprogram (p :: ρ) G = update (reprogram ρ G) p.1 p.2 := rfl

theorem reprogram_append (σ ρ : List (X × Y)) (G : X → Y) : reprogram (σ ++ ρ) G = reprogram σ (reprogram ρ G) :=
  List.foldr_append

theorem reprogram_of_notMem {ρ : List (X × Y)} {i : X} (h : i ∉ dom ρ) (G : X → Y) : reprogram ρ G i = G i := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => simp_all

theorem reprogram_of_mem {ρ : List (X × Y)} {i : X} (h : i ∈ dom ρ) (G G' : X → Y) : reprogram ρ G i = reprogram ρ G' i := by
  induction ρ with
  | nil => simp at h
  | cons p ρ ih => by_cases e : i = p.1 <;> simp_all

theorem reprogram_congr {ρ : List (X × Y)} {G G' : X → Y} (h : ∀ i ∉ dom ρ, G i = G' i) : reprogram ρ G = reprogram ρ G' := by
  ext i
  by_cases hi : i ∈ dom ρ
  · exact reprogram_of_mem hi G G'
  · rw [reprogram_of_notMem hi, reprogram_of_notMem hi, h i hi]

/-! ## Conditioning on answers -/

variable [Fintype X] [Fintype Y] [Nonempty Y]

@[simp] theorem fake_nil : fake ([] : List (X × Y)) = unif (X → Y) := rfl

theorem ex_fake (ρ : List (X × Y)) (φ : (X → Y) → ℝ) : (fake ρ).ex φ = (unif (X → Y)).ex fun G => φ (reprogram ρ G) := rfl

theorem fake_append (σ ρ : List (X × Y)) : fake (σ ++ ρ) = (fake ρ).map (reprogram σ) :=
  Law.map_congr _ (reprogram_append σ ρ)

/-- Given its value at one more position, a fake is a fake of the longer assignment. -/
theorem ex_fake_read (ρ : List (X × Y)) (i : X) (φ : Y → (X → Y) → ℝ) :
    ((fake ρ).ex fun H => φ (H i) H) = (fake ρ).ex fun H => (fake (ρ ++ [(i, H i)])).ex (φ (H i)) := by
  simp only [ex_fake, reprogram_append, reprogram_cons, reprogram_nil]
  by_cases read : i ∈ dom ρ
  · have same (G : X → Y) (y : Y) : reprogram ρ (update G i y) = reprogram ρ G :=
      reprogram_congr fun j hj => update_of_ne (fun e : j = i => hj (e ▸ read)) _ _
    simp only [same, fun G => reprogram_of_mem read G Classical.ofNonempty, Law.ex_const]
  · simp only [reprogram_of_notMem read, unif_fun]
    rw [Law.ex_pi_update _ i, Law.ex_comm, ← Law.ex_pi_apply (fun _ : X => unif Y) i]
    simp only [update_self]

namespace ClassicalQueryAlgorithm
variable (B : ClassicalQueryAlgorithm X Y Out)

omit [DecidableEq X] [Fintype X] [Fintype Y] [Nonempty Y] in
theorem ex_view_succ (H : X → Y) (j : ℕ) (φ : List (X × Y) → ℝ) :
    (B.view H (j + 1)).ex φ = (B.view H j).ex fun ρ => (B.next ρ).ex fun i => φ (ρ ++ [(i, H i)]) := rfl

/-- **Given the view, the real oracle is a fake.** Here the real oracle may itself be fixed on some positions `σ`. -/
theorem ex_view_fake (σ : List (X × Y)) (j : ℕ) (φ : List (X × Y) → (X → Y) → ℝ) :
    ((fake σ).ex fun H => (B.view H j).ex fun ρ => φ ρ H) =
      (fake σ).ex fun H => (B.view H j).ex fun ρ => (fake (σ ++ ρ)).ex (φ ρ) := by
  induction j generalizing φ with
  | zero => simp [view]
  | succ j ih =>
    simp only [ex_view_succ]
    rw [ih fun ρ H => (B.next ρ).ex fun i => φ (ρ ++ [(i, H i)]) H,
      ih fun ρ H => (B.next ρ).ex fun i => (fake (σ ++ (ρ ++ [(i, H i)]))).ex (φ (ρ ++ [(i, H i)]))]
    refine Law.ex_congr _ fun _ => Law.ex_congr _ fun ρ => ?_
    simp only [Law.ex_comm (fake (σ ++ ρ)) (B.next ρ), ← List.append_assoc]
    exact Law.ex_congr _ fun i => ex_fake_read (σ ++ ρ) i fun y => φ (ρ ++ [(i, y)])

end ClassicalQueryAlgorithm
end QuantumOracleQueries
