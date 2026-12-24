import ArbitraryGates.Sums.Programs

/-! # Exact programs

The tools of Section 10 make no error, although they use negative weights. We specify them by what every run does and by
the total weight of the runs, and write them forwards, one step at a time: `start`, then `next`, `also` or `map`, and
last `output`. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {α β γ δ : Type} [Strings α] [Strings β] [Strings γ] [Strings δ] {N N' c c' s : ℕ}

/-- In some program of cost `c`, every output of nonzero weight is related to the input by `R`. If the input satisfies
`P`, the weights add up to 1. So if `R` allows only one output, negative weights cancel and the program is exact, and if
it allows none, the program rejects. -/
def Solves (O : Oracle) (N : ℕ) (P : α → Prop) (R : α → β → Prop) (c : ℕ) : Prop :=
  ∃ F : α → β → ℝ, Runs O N F c ∧ (∀ x y, F x y ≠ 0 → R x y) ∧ ∀ x, P x → ∀ [Fintype β], ∑ y, F x y = 1

namespace Solves
variable {P P' : α → Prop} {R R' : α → β → Prop} {Q : γ → Prop} {S : γ → δ → Prop}

/-- A program also solves every easier task. -/
theorem weaken (h : Solves O N P R c) (sound : ∀ x y, R x y → R' x y) (total : ∀ x, P' x → P x) : Solves O N P' R' c :=
  h.imp fun _ h => ⟨h.1, fun x y hy => sound x y (h.2.1 x y hy), fun x hx => h.2.2 x (total x hx)⟩

theorem le (h : Solves O N P R c) (le : c ≤ c' := by cost) : Solves O N P R c' := h.imp fun _ h => ⟨h.1.le le, h.2⟩

theorem batch (h : Solves O N P R c) (batch : N ∣ N') : Solves O N' P R c := h.imp fun _ h => ⟨h.1.batch batch, h.2⟩

/-! ## Partial functions -/

/-- A program that computes a partial function. -/
theorem of_runs {f : α → β} (h : Runs O N (fun x y => 𝟙[P x ∧ y = f x]) c) :
    Solves O N P (fun x y => P x ∧ y = f x) c :=
  ⟨_, h, fun x y hy => by simpa using hy, fun x hx _ => by simpa [hx] using sum_ind_eq (f x) fun _ => 1⟩

/-- Conversely, a task with at most one answer is solved exactly: the program rejects unless `P'` holds, and is right if
`P` holds. -/
theorem exists_runs (h : Solves O N P R c) (f : α → β) (unique : ∀ x y, R x y → P' x ∧ y = f x) :
    ∃ F, Runs O N F c ∧ ∀ x, (P' x → P x) → ∀ y, F x y = 𝟙[P' x ∧ y = f x] := by
  have := Fintype.ofFinite β
  obtain ⟨F, runs, sound, total⟩ := h
  have zero (x y) (wrong : ¬(P' x ∧ y = f x)) : F x y = 0 := by_contra fun hy => wrong (unique x y (sound x y hy))
  refine ⟨F, runs, fun x promise y => ?_⟩
  by_cases right : P' x ∧ y = f x
  · rw [ind_pos right, ← total x (promise right.1), right.2]
    exact (sum_eq_single (f x) (fun y _ hy => zero x y fun h => hy h.2) (by simp)).symm
  · rw [ind_neg right, zero x y right]

/-- If the program rejects all inputs that do not satisfy `P`, it computes the partial function. -/
theorem runs (h : Solves O N P R c) (f : α → β) (unique : ∀ x y, R x y → P x ∧ y = f x) :
    Runs O N (fun x y => 𝟙[P x ∧ y = f x]) c :=
  (h.exists_runs f unique).elim fun _ h => h.1.finish (fun x y => (h.2 x id y).symm) le_rfl

/-- A circuit is a program. -/
theorem of_gates (f : α → β) (circuit : HasCirc f s := by gates) :
    Solves O N (fun _ => True) (fun x y => y = f x) (s + 3 * len β + 4) :=
  ⟨_, .of_gates f circuit, fun x y hy => by simpa using hy, fun x _ _ => by simpa using sum_ind_eq (f x) fun _ => 1⟩

/-! ## Writing a program -/

/-- The first step of a program: a tool is run on an argument that gates compute from the input. -/
theorem start (tool : Solves O N Q S c) (argument : α → γ) (circuit : HasCirc argument s := by gates) :
    Solves O N (fun x => Q (argument x)) (fun x y => S (argument x) y) (c + s) := by
  obtain ⟨F, runs, sound, total⟩ := tool
  exact ⟨_, runs.pre argument circuit, fun x => sound _, fun x => total _⟩

/-- The next step: a tool is run on an argument that gates compute from the input and the last result, which is then
forgotten. -/
theorem next (h : Solves O N P R c) (tool : Solves O N Q S c') (argument : α × β → γ)
    (circuit : HasCirc argument s := by gates) :
    Solves O N (fun x => P x ∧ ∀ y, R x y → Q (argument (x, y))) (fun x z => ∃ y, R x y ∧ S (argument (x, y)) z)
      (c + (c' + s)) := by
  have := Fintype.ofFinite β
  obtain ⟨F, runs, sound, total⟩ := h
  obtain ⟨G, runs', sound', total'⟩ := tool
  refine ⟨_, runs.bind (runs'.pre argument circuit), fun x z nonzero => ?_, fun x hx _ => ?_⟩
  · obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero nonzero
    exact ⟨y, sound x y (left_ne_zero_of_mul hy), sound' _ z (right_ne_zero_of_mul hy)⟩
  · rw [sum_comm, ← total x hx.1]
    refine sum_congr rfl fun y _ => ?_
    by_cases zero : F x y = 0
    · simp [zero]
    · rw [← mul_sum, total' _ (hx.2 y (sound x y zero)), mul_one]

/-- A step that consists of gates. -/
theorem map (h : Solves O N P R c) (f : α × β → γ) (circuit : HasCirc f s := by gates) :
    Solves O N P (fun x z => ∃ y, R x y ∧ z = f (x, y)) (c + (s + 3 * len γ + 4)) :=
  (h.next (of_gates f circuit) (fun p => p) Circ.id).weaken (fun _ _ h => h) fun _ h => ⟨h, fun _ _ => trivial⟩

/-- Like `next`, but the last result is kept beside the new one. -/
theorem also (h : Solves O N P R c) (tool : Solves O N Q S c') (argument : α × β → γ)
    (circuit : HasCirc argument s := by gates) :
    Solves O N (fun x => P x ∧ ∀ y, R x y → Q (argument (x, y)))
      (fun x (z : β × δ) => R x z.1 ∧ S (argument (x, z.1)) z.2) (c + (c' + s + (3 * (len β + len δ) + 4))) := by
  have keeping := (tool.start argument circuit).map (s := 0) fun p => (p.1.2, p.2)
  refine ((h.next keeping (fun p => p) Circ.id).weaken ?_ fun _ h => h).le (by lengths; omega)
  rintro x _ ⟨y, hy, z, hz, rfl⟩
  exact ⟨hy, hz⟩

/-- The last step: gates compute the output. -/
theorem output {R' : α → γ → Prop} (h : Solves O N P R c) (f : α × β → γ) (sound : ∀ x y, R x y → R' x (f (x, y)))
    (total : ∀ x, P' x → P x := by simp) (circuit : HasCirc f s := by gates)
    (cheap : c + (s + 3 * len γ + 4) ≤ c' := by cost) : Solves O N P' R' c' :=
  ((h.map f circuit).weaken (by rintro x _ ⟨y, hy, rfl⟩; exact sound x y hy) total).le cheap

/-- The same tool at each entry of an array. The copies count towards the batch. -/
theorem each (h : Solves O N P R c) (Λ : Type) [Fintype Λ] [Nonempty Λ] (batch : N ∣ N' * Fintype.card Λ) :
    Solves O N' (fun x : Λ → α => ∀ l, P (x l)) (fun x (y : Λ → β) => ∀ l, R (x l) (y l)) (Fintype.card Λ * c) := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨F, runs, sound, total⟩ := h
  refine ⟨_, runs.each Λ batch, fun x y nonzero l => ?_, fun x hx inst => ?_⟩
  · exact sound _ _ fun zero => nonzero (prod_eq_zero (mem_univ l) zero)
  · obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
    exact (Fintype.prod_sum fun l y => F (x l) y).symm.trans (prod_eq_one fun l _ => total _ (hx l))

end Solves

end ArbitraryGates
