import WordEquations.Background.Substitution

/-!
# Gadgets, and how they are joined into one equation (the proof of Theorem 1.2)

A gadget is a strictly regular system of word equations whose length constraints may also mention numerical unknowns. It
defines a relation between these unknowns. Gadgets can share unknowns without sharing word variables, and so a
conjunction of gadgets is still strictly regular. At the end each unknown becomes the length of a new variable, and all
the equations are concatenated.
-/

namespace WordEquations

open WordEquation

variable {α ι κ : Type}

/-- Word equations, with linear equations in the unknowns (`inl i`) and the lengths of the variables (`inr n`). -/
structure Gadget (α ι : Type) where
  equations : List (WordEquation α)
  constraints : List (AffineForm (ι ⊕ ℕ))

namespace Gadget

/-- The substitution `σ` is a solution when the unknowns have the values `ξ`. -/
def IsSolution (G : Gadget α ι) (ξ : ι → ℕ) (σ : ℕ → List α) : Prop :=
  (∀ E ∈ G.equations, E.IsSolution σ) ∧ ∀ f ∈ G.constraints, f.eval (Sum.elim ξ fun n => (σ n).length) = 0

/-- The system is strictly regular, and has a solution exactly when the unknowns satisfy `R`. -/
structure Defines (G : Gadget α ι) (R : (ι → ℕ) → Prop) : Prop where
  regular : (concat G.equations).IsStrictlyRegular
  solvable_iff : ∀ ξ, (∃ σ, G.IsSolution ξ σ) ↔ R ξ

variable {G G' : Gadget α ι} {R R' : (ι → ℕ) → Prop}

theorem Defines.congr (h : G.Defines R) (iff : ∀ ξ, R ξ ↔ R' ξ) : G.Defines R' :=
  ⟨h.regular, fun ξ => (h.solvable_iff ξ).trans (iff ξ)⟩

/-! ## Copies -/

/-- A copy of `G` in which the variable `n` is called `ρ n`, and the unknown `i` is the unknown or the length `φ i`. -/
def copy (G : Gadget α ι) (φ : ι → κ ⊕ ℕ) (ρ : ℕ → ℕ) : Gadget α κ :=
  ⟨G.equations.map fun E => E.rename ρ, G.constraints.map fun f => f.rename (Sum.elim φ fun n => .inr (ρ n))⟩

theorem isSolution_copy {φ : ι → κ ⊕ ℕ} {ρ ξ σ} : (G.copy φ ρ).IsSolution ξ σ ↔
    G.IsSolution (fun i => Sum.elim ξ (fun n => (σ n).length) (φ i)) fun n => σ (ρ n) := by
  have values : (fun s => Sum.elim ξ (fun n => (σ n).length) (Sum.elim φ (fun n => .inr (ρ n)) s)) =
      Sum.elim (fun i => Sum.elim ξ (fun n => (σ n).length) (φ i)) fun n => (σ (ρ n)).length := by
    ext (_ | _) <;> rfl
  simp only [IsSolution, copy, List.forall_mem_map, isSolution_rename, AffineForm.eval_rename, values]

theorem Defines.regular_copy (h : G.Defines R) (φ : ι → κ ⊕ ℕ) {ρ : ℕ → ℕ} (inj : ∀ m n, ρ m = ρ n → m = n) :
    (concat (G.copy φ ρ).equations).IsStrictlyRegular := by
  simpa only [copy, concat_map_rename] using h.regular.rename inj

/-- The even and the odd variables can be chosen independently. -/
theorem exists_interleaving (σ₀ σ₁ : ℕ → List α) :
    ∃ σ : ℕ → List α, (∀ n, σ (2 * n) = σ₀ n) ∧ ∀ n, σ (2 * n + 1) = σ₁ n :=
  ⟨fun n => if n % 2 = 0 then σ₀ (n / 2) else σ₁ (n / 2), by simp, fun n => by simp [Nat.mul_add_div]⟩

/-! ## Building gadgets -/

/-- The linear equation `f = 0`. -/
def linear (f : AffineForm ι) : Gadget α ι := ⟨[], [f.rename .inl]⟩

theorem defines_linear (f : AffineForm ι) : (linear f : Gadget α ι).Defines fun ξ => f.eval ξ = 0 :=
  ⟨⟨.nil, .nil⟩, by simp [IsSolution, linear]⟩

/-- The gadget `G`, applied to the unknowns `φ i`. -/
def on (G : Gadget α ι) (φ : ι → κ) : Gadget α κ := G.copy (fun i => .inl (φ i)) fun n => n

theorem Defines.on (h : G.Defines R) (φ : ι → κ) : (G.on φ).Defines fun ξ => R fun i => ξ (φ i) :=
  ⟨h.regular_copy _ fun _ _ => id, fun _ => (exists_congr fun _ => isSolution_copy).trans (h.solvable_iff _)⟩

/-- Conjunction. One gadget gets the even variables, and the other the odd ones. -/
def and (G G' : Gadget α ι) : Gadget α ι :=
  let even := G.copy .inl fun n => 2 * n
  let odd := G'.copy .inl fun n => 2 * n + 1
  ⟨even.equations ++ odd.equations, even.constraints ++ odd.constraints⟩

theorem isSolution_and {ξ σ} : (G.and G').IsSolution ξ σ ↔
    G.IsSolution ξ (fun n => σ (2 * n)) ∧ G'.IsSolution ξ fun n => σ (2 * n + 1) := by
  refine .trans ?_ ((isSolution_copy (φ := .inl)).and (isSolution_copy (φ := .inl)))
  simp only [IsSolution, Gadget.and, List.forall_mem_append]
  exact and_and_and_comm

theorem Defines.and (h : G.Defines R) (h' : G'.Defines R') : (G.and G').Defines fun ξ => R ξ ∧ R' ξ where
  regular := (h.regular_copy .inl (by omega)).append (h'.regular_copy .inl (by omega)) <| by
    simp only [copy, concat_map_rename, variables_rename, List.forall_mem_map]
    omega
  solvable_iff ξ := by
    simp only [isSolution_and, ← h.solvable_iff, ← h'.solvable_iff]
    refine ⟨fun ⟨_, even, odd⟩ => ⟨⟨_, even⟩, _, odd⟩, fun ⟨⟨σ₀, h₀⟩, σ₁, h₁⟩ => ?_⟩
    obtain ⟨σ, even, odd⟩ := exists_interleaving σ₀ σ₁
    exact ⟨σ, by simpa only [even, odd] using ⟨h₀, h₁⟩⟩

/-- The conjunction of a list of gadgets. -/
def all (l : List κ) (G : κ → Gadget α ι) : Gadget α ι := l.foldr (fun k rest => (G k).and rest) ⟨[], []⟩

theorem Defines.all {G : κ → Gadget α ι} {R : κ → (ι → ℕ) → Prop} (l : List κ) (h : ∀ k, (G k).Defines (R k)) :
    (all l G).Defines fun ξ => ∀ k ∈ l, R k ξ := by
  induction l with
  | nil => exact ⟨⟨.nil, .nil⟩, by simp [IsSolution, Gadget.all]⟩
  | cons k l ih => exact ((h k).and ih).congr (by simp)

open Encodable (encode)

/-- Existential quantification. The unknown `k` becomes the length of the new variable `2 * encode k`. -/
def project [Encodable κ] (G : Gadget α (ι ⊕ κ)) : Gadget α ι :=
  G.copy (Sum.elim .inl fun k => .inr (2 * encode k)) fun n => 2 * n + 1

theorem Defines.project [Nonempty α] [Encodable κ] {G : Gadget α (ι ⊕ κ)} {R} (h : G.Defines R) :
    G.project.Defines fun ξ => ∃ η, R (Sum.elim ξ η) where
  regular := h.regular_copy _ (by omega)
  solvable_iff ξ := by
    have solution (σ) : G.project.IsSolution ξ σ ↔
        G.IsSolution (Sum.elim ξ fun k => (σ (2 * encode k)).length) fun n => σ (2 * n + 1) :=
      isSolution_copy.trans (iff_of_eq (by congr 1; ext (_ | _) <;> rfl))
    simp only [solution, ← h.solvable_iff]
    refine ⟨fun ⟨_, hσ⟩ => ⟨_, _, hσ⟩, fun ⟨η, τ, hτ⟩ => ?_⟩
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨σ, even, odd⟩ := exists_interleaving (fun n => .replicate (Function.extend encode η 0 n) a) τ
    exact ⟨σ, by simpa only [even, odd, List.length_replicate, Encodable.encode_injective.extend_apply] using hτ⟩

/-! ## One equation -/

variable {d : ℕ}

/-- The unknown `i` becomes the length of Xᵢ, which is given the trivial equation Xᵢ = Xᵢ. The equations are
concatenated, with length constraints that keep their parts aligned. -/
def toEquation (G : Gadget α (Fin d)) : ConstrainedEquation α :=
  let system : List (WordEquation α) :=
    ⟨(List.range d).map var, (List.range d).map var⟩ :: G.equations.map fun E => E.rename fun n => d + n
  { equation := concat system
    constraints := (system.map fun E => (lengthForm E.left).sub (lengthForm E.right)) ++
      G.constraints.map fun f => f.rename (Sum.elim Fin.val fun n => d + n) }

variable {G : Gadget α (Fin d)} {R : (Fin d → ℕ) → Prop}

theorem mem_variables_toEquation {i : ℕ} (hi : i < d) : i ∈ G.toEquation.equation.variables := by
  simp [toEquation, concat, WordEquation.variables, hi]

theorem Defines.isStrictlyRegular_toEquation (h : G.Defines R) : G.toEquation.equation.IsStrictlyRegular := by
  refine IsStrictlyRegular.append (system := [_])
    (by simp [WordEquation.IsStrictlyRegular, concat, List.nodup_range]) ?_ ?_
  · exact concat_map_rename ▸ h.regular.rename (add_right_injective d)
  · simp only [concat_map_rename, variables_rename, List.forall_mem_map]
    intro i hi
    have : i < d := by simpa [concat, WordEquation.variables] using hi
    omega

theorem isSolution_toEquation {σ} :
    G.toEquation.IsSolution σ ↔ G.IsSolution (fun i => (σ i).length) fun n => σ (d + n) := by
  have values : (fun s => (σ (Sum.elim Fin.val (fun n => d + n) s)).length) =
      Sum.elim (fun i : Fin d => (σ i).length) fun n => (σ (d + n)).length := by ext (_ | _) <;> rfl
  simp only [ConstrainedEquation.IsSolution, toEquation, List.forall_mem_append, List.forall_mem_map,
    AffineForm.eval_sub, eval_lengthForm, sub_eq_zero, Int.ofNat_inj, AffineForm.eval_rename, values]
  rw [← and_assoc, isSolution_concat_iff, List.forall_mem_cons, List.forall_mem_map]
  simp only [isSolution_rename]
  exact and_congr_left' (and_iff_right rfl)

/-- The lengths of X₀, …, X_{d-1} range over exactly the relation that the gadget defines. -/
theorem Defines.lengths_toEquation [Nonempty α] (h : G.Defines R) (x : Fin d → ℕ) :
    (∃ σ, G.toEquation.IsSolution σ ∧ ∀ i : Fin d, (σ i).length = x i) ↔ R x := by
  simp only [isSolution_toEquation, ← h.solvable_iff]
  refine ⟨fun ⟨σ, hσ, lengths⟩ => ⟨_, funext lengths ▸ hσ⟩, fun ⟨τ, hτ⟩ => ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨fun n => if hn : n < d then .replicate (x ⟨n, hn⟩) a else τ (n - d), by simpa using hτ, by simp⟩

end Gadget

end WordEquations
