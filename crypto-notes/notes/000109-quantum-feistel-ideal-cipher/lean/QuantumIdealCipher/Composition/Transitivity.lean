import QuantumIdealCipher.Composition.Games

/-! # Strong quantum indifferentiability is transitive

Let `A` yield `B` and `B` yield `C`. Between the real world for the composed construction and its ideal world lies a
world in which `B` is ideal, `A` is simulated from it, and `C` is built from it. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Complexity

/-! ## Composing the constructions -/

/-- The circuit `outer`, on `o` qubits and its ancillas, with `inner` in place of each query on `k` qubits. -/
def Code.compose (o k : ℕ) (outer inner : Code × ℕ) : Code × ℕ :=
  (((outer.1.trim (o + outer.2)).tidy k).subst o k (fun _ => inner.1.trim (k + inner.2)) 0, 2 * (outer.2 + inner.2))

namespace IdealModel
variable {A B C : IdealModel} [A.OnStrings] [B.OnStrings] [C.OnStrings] {f : A.Map B} {g : B.Map C}

theorem computes_compose {n : ℕ} {outer inner : Code × ℕ} {F : A.Point n → A.Answer n} {G : B.Point n → B.Answer n}
    {H : C.Point n → C.Answer n} (first : inner.1.Computes inner.2 F G) (second : outer.1.Computes outer.2 G H) :
    let both := Code.compose (width (C.Query n)) (width (B.Query n)) outer inner
    both.1.Computes both.2 F H := by
  obtain ⟨innerClassical, innerActs⟩ := (Code.computes_iff (A.full n) (B.full n)).1 first
  obtain ⟨outerClassical, outerActs⟩ := (Code.computes_iff (B.full n) (C.full n)).1 second
  refine (Code.computes_iff (A.full n) (C.full n)).2 ⟨?_, ?_⟩
  · exact Code.forall_mem_subst (allowed := fun name => ∀ i, name = some i → i.val < 3)
      (fun _ g mem => innerClassical g (List.mem_of_mem_filter mem)) _ 0
      fun g mem => outerClassical g (List.mem_of_mem_filter (List.mem_of_mem_filter mem))
  rw [← Code.matrix_trim] at innerActs outerActs
  rw [← Code.matrix_tidy] at outerActs
  -- With clean ancillas, the inner circuit is a query to `G`.
  have query : ActsOn ((inner.1.trim (width (B.Query n) + inner.2)).asOracle (queryGate F) (width (B.Query n)) inner.2)
      (·, fun _ => false) (queryGate G).matrix :=
    .of_submatrix <| (innerActs.trans (actsOn_queryGate (B.full n) G)).congr fun v =>
      congrArg (Fin.append · _) (Equiv.ofBijective_apply_symm_apply _ (B.full n) v)
  have runs := Code.actsOn_subst (O := queryGate F) (j := 0) le_rfl
    (outer.1.below_trim (width (C.Query n) + outer.2)).tidy
    (Code.tidy_tidy _) fun _ _ => inner.1.below_trim (width (B.Query n) + inner.2)
  refine ((runs.trans (Code.actsOn_withMemory (O := queryGate G) (fun _ => query) _ 0)).trans outerActs).congr
    fun p => ?_
  rw [Code.weave_append, Code.weave_false]
  rfl

theorem Computed.comp (hf : A.Computed B f) (hg : B.Computed C g) : A.Computed C fun n F => g n (f n F) := by
  obtain ⟨inner, writtenInner, first⟩ := hf
  obtain ⟨outer, writtenOuter, second⟩ := hg
  have widthB := B.polyTime_width
  have widthC := C.polyTime_width
  exact ⟨fun n => Code.compose (width (C.Query n)) (width (B.Query n)) (outer n) (inner n), by polytime,
    fun n F => computes_compose (first n F) (second n _)⟩

/-! ## Composing the simulators -/

theorem StronglyIndifferentiable.comp (hf : A.StronglyIndifferentiable B f) (hg : B.StronglyIndifferentiable C g)
    (computed : B.Computed C g) : A.StronglyIndifferentiable C fun n F => g n (f n F) := by
  obtain ⟨S, generated, alike⟩ := stronglyIndifferentiable_iff.1 hf
  obtain ⟨circuit, written, computes⟩ := computed
  -- The distinguisher can build `C` herself.
  have toMiddle : LookAlike (A.real C fun n F => g n (f n F)) (B.through C S g) := by
    refine alike.reduce (fun n q => q * ((circuit n).1.queries + 1)) (by polytime) fun n D => ?_
    have := (A.full n).inhabited
    obtain ⟨D', queries, same⟩ := exists_computing (B.full n) (C.full n) (computes n) D
    have more : D.queries ≤ D'.queries := queries ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨D', queries, Law.ex_congr _ fun F => ?_, Law.ex_congr _ fun G => ?_⟩
    · exact same _ _ (isValid_memoryless (isUnitary_standardOracle F))
    · exact (same _ _ ((S n).isValid_withOracle (B.full n) (A.full n) G _)).trans
        ((S n).acceptance_eq_of_le (B.full n) (A.full n) G more (isUnitary_standardOracle _))
  -- The first simulator can query the second.
  obtain ⟨T, generatedT, fromMiddle⟩ := hg.exists_stacked A.full A.polyTime_width generated
  exact .of_alike generatedT (toMiddle.trans fromMiddle)

theorem Yields.trans : A.Yields B → B.Yields C → A.Yields C
  | ⟨_, computed, secure⟩, ⟨_, computed', secure'⟩ => ⟨_, computed.comp computed', secure.comp secure' computed'⟩

end IdealModel
end QuantumIdealCipher
