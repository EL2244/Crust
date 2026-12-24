import QuantumSponge.Circuit.Basic
import QuantumSponge.Hashing.Amplitudes
import Shared.Quantum.Circuits.Reversible
import Shared.Quantum.Circuits.GateSets

/-! # Joining quantum circuits

An operator |x⟩ ↦ Σ V(y, x) |y⟩ is given here by its transpose `F ↦ F ᵥ* V`, which acts on test functions. A classical map `f` is then
`F ↦ F ∘ f`. Nothing needs to be finite in this form, and the codes need not be injective. -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Function Complexity
variable {K N X Y Z X' Y' ι κ μ ι' κ' Q : Type} {F : N → Type} [∀ a, Fintype (F a)]

theorem onQubits_refl (x : ι → Bool) : onQubits (.refl ι) x = x := extend_id x _

theorem onQubits_equiv (w : ι ≃ κ) (x : ι → Bool) : onQubits w.toEmbedding x = x ∘ w.symm := funext (w.extend_apply x _)

theorem onQubits_onQubits (u : ι ↪ κ) (w : κ ↪ Q) (x : ι → Bool) : onQubits w (onQubits u x) = onQubits (u.trans w) x :=
  (u.injective.extend_comp w.injective x fun _ => false).symm

theorem onQubits_inl (x : ι → Bool) : onQubits (Embedding.inl : ι ↪ ι ⊕ κ) x = Sum.elim x fun _ => false := overwrite_inl x _

theorem onQubits_inr (x : κ → Bool) : onQubits (Embedding.inr : κ ↪ ι ⊕ κ) x = Sum.elim (fun _ => false) x := overwrite_inr x _

theorem onQubits_sumMap (w : ι ↪ Q) (z : μ → Bool) (x : ι → Bool) :
    onQubits ((Embedding.refl μ).sumMap w) (Sum.elim z x) = Sum.elim z (onQubits w x) :=
  Eq.symm <| (eq_overwrite_iff ..).2
    ⟨fun | .inl i, off => (off ⟨.inl i, rfl⟩).elim
         | .inr j, off => extend_apply' x (fun _ => false) j fun ⟨i, eq⟩ => off ⟨.inr i, congrArg Sum.inr eq⟩,
      funext fun | .inl _ => rfl | .inr i => w.injective.extend_apply x (fun _ => false) i⟩

/-- Places the qubits `u` as `f` does, and the others on fresh qubits. -/
theorem exists_glue (u : ι ↪ κ) (f : ι ↪ Q) (g : κ ↪ Q) (fresh : ∀ i k, f i ≠ g k) : ∃ w : κ ↪ Q, u.trans w = f := by
  refine ⟨⟨extend u f g, fun i j eq => ?_⟩, Embedding.ext fun i => u.injective.extend_apply _ _ i⟩
  rcases em (∃ k, u k = i) with ⟨i, rfl⟩ | hi <;> rcases em (∃ k, u k = j) with ⟨j, rfl⟩ | hj
  · rw [u.injective.extend_apply, u.injective.extend_apply] at eq; exact congrArg u (f.injective eq)
  · rw [u.injective.extend_apply, extend_apply' _ _ _ hj] at eq; exact (fresh _ _ eq).elim
  · rw [u.injective.extend_apply, extend_apply' _ _ _ hi] at eq; exact (fresh _ _ eq.symm).elim
  · rw [extend_apply' _ _ _ hi, extend_apply' _ _ _ hj] at eq; exact g.injective eq

theorem vecMul_onWires [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q] (w : ι ↪ Q) (U : Op (ι → Bool)) (T : Ket (Q → Bool))
    (y : Q → Bool) : (T ᵥ* onWires w U) y = ((fun v => T (overwrite w v y)) ᵥ* U) (y ∘ w) := by
  have turned : (onWires w U)ᵀ = onWires w Uᵀ := by
    ext a b
    by_cases h : ∀ i, i ∉ Set.range w → a i = b i
    · rw [transpose_apply, onWires_of_agree w _ h, onWires_of_agree w _ fun i hi => (h i hi).symm, transpose_apply]
    · rw [transpose_apply, onWires_of_not_agree w _ h, onWires_of_not_agree w _ fun h' => h fun i hi => (h' i hi).symm]
  rw [← mulVec_transpose, turned, onWires_mulVec, mulVec_transpose]

/-- `HasCircuit`, for an operator that is given by its action on test functions. -/
def Runs (O : K → ∀ a, Op (F a → Bool)) (codeIn : X → ι → Bool) (codeOut : Y → κ → Bool) (V : K → Ket Y → Ket X) (s q : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (C : QOracleCircuit (gatesOn 2) F Q) (input : ι ↪ Q) (output : κ ↪ Q),
    gateCount C ≤ s ∧ C.queries ≤ q ∧
    ∀ k T x, (T ᵥ* C.op (O k)) (onQubits input (codeIn x)) = V k (fun y => T (onQubits output (codeOut y))) x

theorem vecMul_relabel [Fintype κ] [DecidableEq κ] [Fintype Q] [DecidableEq Q] (u : ι ↪ κ) (w : κ ↪ Q) (U : Op (κ → Bool))
    (T : Ket (Q → Bool)) (x : ι → Bool) :
    (T ᵥ* onWires w U) (onQubits (u.trans w) x) = ((fun v => T (onQubits w v)) ᵥ* U) (onQubits u x) := by
  rw [← onQubits_onQubits]
  show (T ᵥ* onWires w U) (overwrite w _ _) = ((fun v => T (overwrite w v _)) ᵥ* U) _
  simp only [vecMul_onWires, overwrite_overwrite, overwrite_comp]

namespace Runs
variable {O : K → ∀ a, Op (F a → Bool)} {a : X → ι → Bool} {b : Y → κ → Bool} {c : Z → μ → Bool} {V : K → Ket Y → Ket X} {s s' q q' : ℕ}

theorem mono (h : Runs O a b V s q) (le : s ≤ s') : Runs O a b V s' q :=
  let ⟨Q, _, _, C, input, output, gates, rest⟩ := h
  ⟨Q, inferInstance, inferInstance, C, input, output, gates.trans le, rest⟩

/-- The second circuit reads its input where the first has left its output. -/
theorem andThen {W : K → Ket Z → Ket Y} (h : Runs O a b V s q) (h' : Runs O b c W s' q') :
    Runs O a c (fun k T => V k (W k T)) (s + s') (q + q') := by
  obtain ⟨Q, _, _, C, input, output, gates, queries, acts⟩ := h
  obtain ⟨Q', _, _, C', input', output', gates', queries', acts'⟩ := h'
  obtain ⟨w, glued⟩ := exists_glue (Q := Q ⊕ Q') input' (output.trans Embedding.inl) Embedding.inr fun _ _ => Sum.inl_ne_inr
  refine ⟨Q ⊕ Q', inferInstance, inferInstance, C.relabel Embedding.inl ++ C'.relabel w, input.trans Embedding.inl, output'.trans w,
    ?_, ?_, fun k T x => ?_⟩
  · rw [gateCount_append, gateCount_relabel, gateCount_relabel]; omega
  · simp only [QOracleCircuit.queries_append, QOracleCircuit.queries_relabel]; omega
  · rw [QOracleCircuit.op_append, QOracleCircuit.op_relabel, QOracleCircuit.op_relabel, ← vecMul_vecMul, vecMul_relabel, acts]
    simp only [onQubits_onQubits, ← glued, vecMul_relabel, acts']

/-- Other qubits stand by. -/
theorem beside [Fintype μ] [DecidableEq μ] (h : Runs O a b V s q) (c : Z → μ → Bool) :
    Runs O (fun x : Z × X => Sum.elim (c x.1) (a x.2)) (fun y : Z × Y => Sum.elim (c y.1) (b y.2))
      (fun k T x => V k (fun y => T (x.1, y)) x.2) s q := by
  obtain ⟨Q, _, _, C, input, output, gates, queries, acts⟩ := h
  refine ⟨μ ⊕ Q, inferInstance, inferInstance, C.relabel Embedding.inr, (Embedding.refl μ).sumMap input, (Embedding.refl μ).sumMap output,
    by rwa [gateCount_relabel], by rwa [QOracleCircuit.queries_relabel], fun k T x => ?_⟩
  simp only [onQubits_sumMap, QOracleCircuit.op_relabel, vecMul_onWires, overwrite_inr]
  exact acts k (fun v => T (Sum.elim (c x.1) v)) x.2

/-- The same circuit, on some of its inputs, and without qubits that are known to be zero. -/
theorem restrict (h : Runs O a b V s q) {a' : X' → ι' → Bool} {b' : Y' → κ' → Bool} {V' : K → Ket Y' → Ket X'} (f : X' → X)
    (u : ι' ↪ ι) (v : κ' ↪ κ) (input : ∀ x, onQubits u (a' x) = a (f x))
    (same : ∀ k (T : Ket (κ → Bool)) x, V k (fun y => T (b y)) (f x) = V' k (fun y => T (onQubits v (b' y))) x) :
    Runs O a' b' V' s q := by
  obtain ⟨Q, _, _, C, i, o, gates, queries, acts⟩ := h
  refine ⟨Q, inferInstance, inferInstance, C, u.trans i, v.trans o, gates, queries, fun k T x => ?_⟩
  simp only [← onQubits_onQubits, input, acts]
  exact same k (fun y => T (onQubits o y)) x

theorem along (h : Runs O a b V s q) {a' : X' → ι → Bool} {b' : Y' → κ → Bool} {V' : K → Ket Y' → Ket X'} (f : X' → X)
    (input : ∀ x, a' x = a (f x)) (same : ∀ k (T : Ket (κ → Bool)) x, V k (fun y => T (b y)) (f x) = V' k (fun y => T (b' y)) x) :
    Runs O a' b' V' s q :=
  h.restrict f (.refl ι) (.refl κ) (by simpa only [onQubits_refl] using input) (by simpa only [onQubits_refl] using same)

/-- Further qubits that stay zero cost nothing. -/
theorem pad [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] (h : Runs O a b V s q) (u : ι ↪ ι') (v : κ ↪ κ') :
    Runs O (fun x => onQubits u (a x)) (fun y => onQubits v (b y)) V s q := by
  obtain ⟨u', hu⟩ := exists_glue (Q := (ι' ⊕ κ') ⊕ ι) u Embedding.inr (Embedding.inl.trans Embedding.inl) fun _ _ => Sum.inr_ne_inl
  obtain ⟨v', hv⟩ := exists_glue (Q := (ι' ⊕ κ') ⊕ κ) v Embedding.inr (Embedding.inr.trans Embedding.inl) fun _ _ => Sum.inr_ne_inl
  exact (h.beside fun (_ : Unit) (_ : ι' ⊕ κ') => false).restrict (fun x => ((), x)) u' v'
    (fun _ => by rw [onQubits_onQubits, hu, onQubits_inr]) fun _ _ _ => by simp only [onQubits_onQubits, hv, onQubits_inr]

theorem ofImplementable [Fintype ι] [DecidableEq ι] {U : Op (ι → Bool)} {n d : ℕ} (h : Implementable (gatesOn 2) U s n d) :
    Runs O id id (fun _ T => T ᵥ* U) s 0 := by
  obtain ⟨C, size, -, clean⟩ := h
  refine ⟨ι ⊕ Fin n, inferInstance, inferInstance, C.map .gate, Embedding.inl, Embedding.inl,
    by simpa [gateCount, comp_def] using size, by simp, fun k T x => ?_⟩
  simp only [QOracleCircuit.op_map_gate, onQubits_inl, id, vecMul, dotProduct]
  rw [sum_sumElim]
  simp [implements_iff.1 clean, zeros, ket_apply]

theorem query (n : N) [DecidableEq (F n)] : Runs O id id (fun k T => T ᵥ* O k n) (Fintype.card (F n)) 1 :=
  ⟨F n, inferInstance, inferInstance, [.query n (.refl _)], .refl _, .refl _, by simp [gateCount], by simp,
    fun k T x => by simp [QOracleCircuit.op, onQubits_refl]⟩

/-- Bennett's method: compute the new code from the old, and erase the old by computing it from the new. -/
theorem recode [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : X → κ → Bool} {f : (ι → Bool) → κ → Bool}
    {g : (κ → Bool) → ι → Bool} (hf : HasCirc f s) (hg : HasCirc g s') (there : ∀ x, f (a x) = b x) (back : ∀ x, g (b x) = a x) :
    Runs O a b (fun _ T => T) (19 * (8 * s + Fintype.card κ) + 19 * (8 * s' + Fintype.card ι)) 0 := by
  have compute := ofImplementable (O := O)
    ((implementable_xorOracle toffoliHadamard_subset_standardGates hf).translate expresses_standardGates_gatesOn_two)
  have erase := ofImplementable (O := O) (((implementable_xorOracle toffoliHadamard_subset_standardGates hg).translate
    expresses_standardGates_gatesOn_two).onWires (Equiv.sumComm κ ι).toEmbedding)
  refine andThen (b := fun x => Sum.elim (a x) (b x)) (V := fun _ T => T) (W := fun _ T => T) (q := 0) (q' := 0)
    (compute.restrict (fun x => Sum.elim (a x) fun _ => false) Embedding.inl (Embedding.refl _) (fun _ => onQubits_inl _) fun _ T x => ?_)
    (erase.restrict (fun x => Sum.elim (a x) (b x)) (Embedding.refl _) Embedding.inr (fun _ => onQubits_refl _) fun _ T x => ?_)
  · rw [xorOracle, vecMul_basisMap]
    refine congrArg T (funext ?_)
    rintro (i | k) <;> simp [onQubits_refl, there]
  · rw [xorOracle, onWires_basisMap, vecMul_basisMap]
    simp only [onQubits_inr]
    refine congrArg T (funext fun q => ?_)
    obtain ⟨q, rfl⟩ := (Equiv.sumComm κ ι).surjective q
    refine (overwrite_apply (Equiv.sumComm κ ι).toEmbedding _ _ q).trans ?_
    rcases q with k | i
    · rfl
    · show xor (a x i) (g (b x) i) = false
      simp [back]

theorem hasCircuit [Fintype Y] {U : K → Matrix Y X ℂ} (h : Runs O a b (fun k T => T ᵥ* U k) s q) : HasCircuit O a b U s q := by
  obtain ⟨Q, _, _, C, input, output, gates, queries, acts⟩ := h
  have w := (Fintype.equivFin Q).toEmbedding
  refine ⟨_, C.relabel w, input.trans w, output.trans w, by rwa [gateCount_relabel], by rwa [QOracleCircuit.queries_relabel],
    fun k => Matrix.ext fun z x => ?_⟩
  have := (vecMul_relabel input w (C.op (O k)) (ket z) (a x)).trans (acts k _ x)
  rw [mul_basisMap, QOracleCircuit.op_relabel, Matrix.mul_apply]
  simpa [vecMul, dotProduct, ket_def, onQubits_onQubits, basisMap_apply, @eq_comm _ z] using this

end Runs

end QuantumSponge.Circuit
