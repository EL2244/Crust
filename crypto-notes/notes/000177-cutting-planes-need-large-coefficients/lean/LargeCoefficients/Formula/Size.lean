import LargeCoefficients.Formula
/-! # The formula is a 4-CNF with `Θ(K)` clauses for each input and gate -/
namespace LargeCoefficients
open ProofSystems Complexity
variable {V α : Type} [Fintype α] [Coded α] {K : ℕ}

@[simp] theorem mem_conj {Φ : α → CNF V} {C : Clause V} : C ∈ conj Φ ↔ ∃ a, C ∈ Φ a := by simp [conj]

@[simp] theorem conj_subset {Φ : α → CNF V} {Ψ : CNF V} : conj Φ ⊆ Ψ ↔ ∀ a, Φ a ⊆ Ψ :=
  ⟨fun h a _ hC => h (mem_conj.2 ⟨a, hC⟩), fun h _ hC => (mem_conj.1 hC).elim fun a ha => h a ha⟩

theorem length_conj (Φ : α → CNF V) : (conj Φ).length = ∑ a, (Φ a).length := by
  classical
  rw [conj, List.length_flatMap, ← List.sum_toFinset _ (by simp [allOf, sorted])]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- `Φ` is a 4-CNF with at most `n` clauses. -/
def SmallCNF (Φ : CNF V) (n : ℕ) : Prop := Φ.WidthAtMost 4 ∧ Φ.length ≤ n

namespace SmallCNF
variable {Φ Ψ : CNF V} {m n : ℕ}

theorem mono (h : SmallCNF Φ m) (le : m ≤ n) : SmallCNF Φ n := ⟨h.1, h.2.trans le⟩

theorem append (hΦ : SmallCNF Φ m) (hΨ : SmallCNF Ψ n) : SmallCNF (Φ ++ Ψ) (m + n) :=
  ⟨List.forall_mem_append.2 ⟨hΦ.1, hΨ.1⟩, List.length_append ▸ add_le_add hΦ.2 hΨ.2⟩

theorem conj {Φ : α → CNF V} (h : ∀ a, SmallCNF (Φ a) n) : SmallCNF (conj Φ) (Fintype.card α * n) :=
  ⟨fun C hC => (mem_conj.1 hC).elim fun a => (h a).1 C,
    length_conj Φ ▸ (Finset.sum_le_sum fun a _ => (h a).2).trans (by simp)⟩

end SmallCNF

theorem small_adder (A B S : Word V K) (d) : SmallCNF (adder A B S d) (2 + 14 * K) :=
  (SmallCNF.append (m := 2) (by simp [SmallCNF, CNF.WidthAtMost])
    (.conj fun _ => .conj (n := 7) fun _ => by simp [SmallCNF, CNF.WidthAtMost])).mono (by simp; omega)

theorem small_zeroIf (σ t) (A : Word V K) : SmallCNF (zeroIf σ t A) K :=
  (SmallCNF.conj (n := 1) fun _ => by simp [SmallCNF, CNF.WidthAtMost]).mono (by simp)

theorem small_constant (A : Word V K) (n) : SmallCNF (constant A n) K :=
  (SmallCNF.conj (n := 1) fun _ => by simp [SmallCNF, CNF.WidthAtMost]).mono (by simp)

namespace NumberCircuit
variable {ι Γ : Type} (C : NumberCircuit ι Γ) (K b T : ℕ)

theorem small_gateClauses (half g) : SmallCNF (C.gateClauses K half g) (30 * (K + 1)) := by
  unfold gateClauses
  cases C.op g
  · exact (small_adder ..).mono (by omega)
  all_goals exact (SmallCNF.conj fun _ => (small_adder ..).append (small_zeroIf ..)).mono (by simp; omega)

theorem small_nodeClauses : ∀ g, SmallCNF (C.nodeClauses K b g) (60 * (K + 1))
  | .inl _ => (SmallCNF.conj (n := 2) fun _ => by split <;> simp [SmallCNF, CNF.WidthAtMost]).mono (by simp; omega)
  | .inr g => (SmallCNF.conj fun half => C.small_gateClauses K half g).mono (by simp; omega)

theorem small_outputClauses : SmallCNF (C.outputClauses K T) (60 * (K + 1)) :=
  ((((small_constant ..).append (small_adder ..)).append (small_constant ..)).append (small_adder ..)).mono (by omega)

variable [Fintype ι] [Fintype Γ]

/-- The number of bits in the words of all inputs and gates, up to lower terms. It measures the formula and its
refutation. -/
def volume (ι Γ : Type) [Fintype ι] [Fintype Γ] (K : ℕ) : ℕ := (Fintype.card (ι ⊕ Γ) + 1) * (K + 1)

theorem card_var : Fintype.card (Var ι Γ K) = 12 * volume ι Γ K := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_fin, volume,
    show Fintype.card Register = 6 from rfl]
  ring

variable [Coded ι] [Coded Γ]

theorem small_formula : SmallCNF (C.formula K b T) (60 * volume ι Γ K) :=
  ((SmallCNF.conj (C.small_nodeClauses K b)).append (C.small_outputClauses K T)).mono (le_of_eq (by rw [volume]; ring))

theorem le_length_formula : Fintype.card ι * K ≤ (C.formula K b T).length := by
  have each (i : ι) : K ≤ (C.nodeClauses K b (.inl i)).length := by
    rw [nodeClauses, bitwiseLE, length_conj]
    exact le_trans (by simp) (Finset.sum_le_sum (f := fun _ => 1) fun _ _ => by split <;> simp)
  rw [formula, List.length_append, length_conj, Fintype.sum_sum_type, add_assoc]
  exact le_add_right (le_trans (by simp) (Finset.sum_le_sum fun i _ => each i))

end NumberCircuit
end LargeCoefficients
