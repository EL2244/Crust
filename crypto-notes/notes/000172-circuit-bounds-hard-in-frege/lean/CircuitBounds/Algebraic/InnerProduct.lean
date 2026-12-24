import CircuitBounds.Algebraic.Degree
import CircuitBounds.Algebraic.Equations
import CircuitBounds.Seeded.Realization
/-!
# A circuit for linear equations

The seed is a key and a vector `x`. On the input `α` the circuit generates the vector `G key α`, adds up its inner product
with `x` in `N` stages, and says whether the result is 1 (Section 13.4). The nodes of the stages form the set `B`. There
are only `O(N)` of them, however large the generator is.
-/
noncomputable section
namespace CircuitBounds.Algebraic
variable {Key F : Type} [Field F] {n N : ℕ} (G : Key → Input n → Fin N → F)

/-- What the lower bound uses about the circuit. With the seed `(key, x)`, its nodes take the values `run key x`. -/
structure IsInnerProduct (U : SeededCircuit n) (B : Finset (Fin U.size))
    (run : Key → (Fin N → F) → U.Var → Bool) : Prop where
  generator : ∀ v : U.Var, v.2 ∉ B → ∀ key x x', run key x v = run key x' v
  stage : ∀ v, ∃ stage, ∀ key x x', (∀ i, stageForm (G key) stage i ⬝ᵥ x = stageForm (G key) stage i ⬝ᵥ x') →
    run key x v = run key x' v
  constraint : ∀ (f : Input n → Bool) α g key x, G key α ⬝ᵥ x = (if f α then 1 else 0) → U.constraint f α g (run key x)

/-! ## The wires -/

/-- A wire of the generator ignores `x`. -/
def generatorDesign (Key F : Type) (n N : ℕ) : Design (Key × (Fin N → F)) n :=
  ⟨fun w => ∀ key x x' α, w (key, x) α = w (key, x') α, ∅⟩

/-- A wire of the stage `j` depends on `x` through `x j` and the sum of the earlier products. -/
def stageDesign : Design (Key × (Fin N → F)) n :=
  ⟨fun w => ∃ j : Fin N, ∀ key x x' α, x j = x' j → truncate j (G key α) ⬝ᵥ x = truncate j (G key α) ⬝ᵥ x' →
    w (key, x) α = w (key, x') α, ∅⟩

theorem truncate_succ_dotProduct (a x : Fin N → F) (j : Fin N) :
    truncate (j + 1) a ⬝ᵥ x = truncate j a ⬝ᵥ x + a j * x j := by
  rw [← single_dotProduct, ← add_dotProduct]
  refine congrArg (· ⬝ᵥ x) (funext fun k => ?_)
  by_cases e : k = j
  · simp [truncate, e]
  · have : k.val < j.val + 1 ↔ k.val < j.val := by have := Fin.val_ne_of_ne e; omega
    simp only [truncate, this, Pi.add_apply, Pi.single_eq_of_ne e, add_zero]

variable [DecidableEq F] [Fintype F]

def symbolWire (o : Fin N × F) : Wire (Key × (Fin N → F)) n := fun seed α => G seed.1 α o.1 = o.2

/-- The first `t` products add up to `c`. -/
def sumWire (t : ℕ) (c : F) : Wire (Key × (Fin N → F)) n := fun seed α => truncate t (G seed.1 α) ⬝ᵥ seed.2 = c

/-- A stage has the bits of one entry of `x`, and a table that maps three field elements to one. -/
def stageSize (F : Type) [Fintype F] : ℕ := Fintype.card F * 1 + Fintype.card F * (5 * 2 ^ Fintype.card (F ⊕ F ⊕ F))

theorem build_stage {S} (symbols : Set.range (symbolWire G) ⊆ S) (j : Fin N) (sums : Set.range (sumWire G j) ⊆ S) :
    Builds (stageDesign G).Step S (stageSize F) (Set.range (sumWire G (j + 1))) := by
  let entry (c : F) : Wire (Key × (Fin N → F)) n := fun seed _ => seed.2 j = c
  have seeds (c : F) : Builds (stageDesign G).Step S 1 {entry c} :=
    .seed ⟨j, fun _ _ _ _ same _ => by simp only [entry, same]⟩ fun _ _ _ => rfl
  refine (Builds.range seeds).bind fun S' old entries => .range fun c => ?_
  refine (Builds.function (Sum.elim (sumWire G j) (Sum.elim (fun a => symbolWire G (j, a)) entry)) ?_ ?_
    fun bit => ∃ s a x, bit (.inl s) ∧ bit (.inr (.inl a)) ∧ bit (.inr (.inr x)) ∧ s + a * x = c).congr fun seed α => ?_
  · rintro (s | a | x)
    exacts [old (sums ⟨s, rfl⟩), old (symbols ⟨(j, a), rfl⟩), entries ⟨x, rfl⟩]
  · refine fun φ => ⟨j, fun key x x' α sameEntry sameSum => congrArg φ (funext ?_)⟩
    rintro (s | a | x) <;> simp only [Sum.elim_inl, Sum.elim_inr, sumWire, symbolWire, entry, sameEntry, sameSum]
  · simp [sumWire, symbolWire, entry, truncate_succ_dotProduct]

theorem build_stages (pos : 0 < N) :
    Builds (stageDesign G).Step (Set.range (symbolWire G)) (Fintype.card F * 1 + N * stageSize F) {sumWire G N 1} := by
  have zero (a x : Fin N → F) : truncate 0 a ⬝ᵥ x = 0 := by simp [truncate, dotProduct]
  refine (Builds.range (w := sumWire G 0) fun c => ?_).bind fun S symbols start => ?_
  · exact .seed ⟨⟨0, pos⟩, by simp [sumWire, zero]⟩ (by simp [sumWire, zero])
  · refine (Builds.iterate (fun t => Set.range (sumWire G t)) N start fun t lt S' old sums => ?_).subset (by simp)
    exact build_stage G (symbols.trans old) ⟨t, lt⟩ sums

/-! ## The circuit -/

/-- A step stays valid in another design without assumptions that allows its wire. -/
theorem step_of_allowed {X : Type} {P Q : Wire X n → Prop} {premises w} (step : Design.Step ⟨P, ∅⟩ premises w) (ok : Q w) :
    Design.Step ⟨Q, ∅⟩ premises w := by
  cases step with
  | seed _ h => exact .seed ok h
  | input j => exact .input j ok
  | gate op _ e => exact .gate op ok e

/-- The generator comes first, and `B` consists of all later nodes. -/
theorem exists_innerProduct (pos : 0 < N) {size : ℕ}
    (generator : HasSeededCircuit (Set.range fun (o : Fin N × F) key α => decide (G key α o.1 = o.2)) size) :
    ∃ (U : SeededCircuit n) (B : Finset (Fin U.size)) (run : Key → (Fin N → F) → U.Var → Bool),
      U.size ≤ size + (2 * stageSize F + 1) * N ∧ B.card ≤ (2 * stageSize F + 1) * N ∧
      ContainsReaders U B ∧ IsInnerProduct G U B run := by
  -- Number the m₀ wires of the generator. None of them depends on x.
  have first : Builds (generatorDesign Key F n N).Step ∅ size (Set.range (symbolWire G)) :=
    Builds.subcircuit generator Prod.fst fun _ _ _ _ _ => rfl
  obtain ⟨wire₀, m₀, program₀, -, size₀, -, symbols⟩ :=
    first.extend (wire := fun _ _ _ => false) (m := 0) (fun _ _ => by omega) (by simp)
  have ignores (a) (lt : a < m₀) := program₀.allowed lt
  -- Continue the same program with the stages.
  have continued : (stageDesign G).IsProgram wire₀ m₀ := fun a lt => (program₀ a lt).imp fun _ ⟨step, earlier⟩ =>
    ⟨step_of_allowed step ⟨⟨0, pos⟩, fun key x x' α _ _ => ignores a lt key x x' α⟩, earlier⟩
  obtain ⟨wire, m, program, longer, size₁, same, has⟩ := (build_stages G pos).extend continued symbols
  obtain ⟨out, lt, output⟩ := has _ rfl
  obtain ⟨U, total, realizes⟩ := program.toCircuit lt
  have stages : U.size ≤ m₀ + (2 * stageSize F + 1) * N := by
    have : Fintype.card F * 1 ≤ N * stageSize F := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left (stageSize F) pos)
    linarith
  -- B is small and contains its readers, the other nodes ignore x, each node has a stage, and the output tests the equation.
  refine ⟨U, Finset.univ.filter (m₀ ≤ ·.val), fun key x v => wire (if v.2.val < m then v.2.val else out) (key, x) v.1,
    by omega, ?_, fun g i a reads => ?_, fun v outside key x x' => ?_, fun v => ?_, fun f α g key x equation => ?_⟩
  · refine (Finset.card_le_card_of_injOn (·.val - m₀) (fun g hg => ?_) fun g hg g' hg' e => ?_).trans
      (Finset.card_range _).le
    · simp at hg ⊢; omega
    · simp at hg hg' e; omega
  · have := Fin.lt_def.1 (U.circuit.acyclic g i a reads)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have early : v.2.val < m₀ := by simpa using outside
    rw [ite_eq_left (early.trans_le longer), same _ early]
    exact ignores _ early key x x' v.1
  · obtain ⟨j, depends⟩ := (realizes v.2).1
    exact ⟨(v.1, j), fun key x x' forms => depends key x x' v.1 (by simpa [stageForm] using forms 0) (forms 1)⟩
  · obtain always | ⟨_, ⟨⟩, _⟩ := realizes.constraint g
    refine always (key, x) α f ?_
    have := U.output_last
    have whole : truncate N (G key α) = G key α := funext fun k => ite_eq_left k.isLt
    simp only [ite_eq_right (show ¬U.output.val < m by omega), output, sumWire, whole, equation]
    cases f α <;> simp

end CircuitBounds.Algebraic
