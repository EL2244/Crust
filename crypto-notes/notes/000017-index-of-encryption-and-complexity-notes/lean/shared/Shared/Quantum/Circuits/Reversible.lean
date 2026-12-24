import Shared.Quantum.Circuits.Implementable
import Shared.Complexity.Circuit.Gates

/-! # Boolean circuits as reversible circuits

Bennett's construction: every gate is computed into an ancilla of its own, the outputs are added to the answer register, and
the gates are undone. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
open Complexity (HasCirc F2 inputs bit)

section Steps
variable {X Ω : Type} [Fintype Ω] [DecidableEq Ω] {f g h : X → Ω → Bool} {s s' : ℕ}

/-- One circuit of at most `s` NOT, CNOT and Toffoli gates takes the string `f x` to the string `g x`, for every `x`. -/
def ReversiblyTakes (f g : X → Ω → Bool) (s : ℕ) : Prop :=
  ∃ C : QCircuit reversibleGates Ω, C.length ≤ s ∧ ∀ x, C.op *ᵥ ket (f x) = ket (g x)

/-- The bit `a x` is a constant, or can be read from `f x` at a fixed position other than `t`. -/
def Readable (f : X → Ω → Bool) (t : Ω) (a : X → Bool) : Prop := (∃ c, ∀ x, a x = c) ∨ ∃ i, i ≠ t ∧ ∀ x, a x = f x i

namespace ReversiblyTakes

theorem of_eq (e : ∀ x, f x = g x) : ReversiblyTakes f g s := ⟨[], s.zero_le, fun x => by rw [e]; exact one_mulVec _⟩

protected theorem congr {f' g' : X → Ω → Bool} (h : ReversiblyTakes f g s) (hf : ∀ x, f x = f' x) (hg : ∀ x, g x = g' x) :
    ReversiblyTakes f' g' s := by rwa [← funext hf, ← funext hg]

protected theorem trans : ReversiblyTakes f g s → ReversiblyTakes g h s' → ReversiblyTakes f h (s + s')
  | ⟨C, size, hC⟩, ⟨D, size', hD⟩ =>
    ⟨C ++ D, by rw [List.length_append]; omega, fun x => by rw [QCircuit.op_append, ← mulVec_mulVec, hC, hD]⟩

protected theorem symm : ReversiblyTakes f g s → ReversiblyTakes g f s
  | ⟨C, size, hC⟩ => ⟨C.inv invertibleGates_reversibleGates, by simpa using size, fun x => by
      rw [QCircuit.op_inv, ← hC, mulVec_mulVec,
        (C.isUnitary_op invertibleGates_reversibleGates.unitary).conjTranspose_mul, one_mulVec]⟩

theorem of_gate {q : QGate} (hq : q ∈ reversibleGates) {w : Fin q.arity ↪ Ω} {p : (Ω → Bool) → Ω → Bool}
    (hp : onWires w q.matrix = basisMap p) (e : ∀ x, p (f x) = g x) : ReversiblyTakes f g 1 :=
  ⟨[⟨q, hq, w⟩], le_rfl, fun x => by
    rw [QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul, ← e, ← basisMap_mulVec_ket p, ← hp]; rfl⟩

variable {t : Ω} {a b : X → Bool}

/-- One gate adds the product of two readable bits to the qubit `t`. -/
theorem add_product (ha : Readable f t a) (hb : Readable f t b) (u : X → Bool) :
    ReversiblyTakes (fun x => update (f x) t (u x)) (fun x => update (f x) t (xor (u x) (a x && b x))) 1 := by
  have add {v : X → Bool} (hv : Readable f t v) :
      ReversiblyTakes (fun x => update (f x) t (u x)) (fun x => update (f x) t (xor (u x) (v x))) 1 := by
    rcases hv with ⟨_ | _, hv⟩ | ⟨i, hi, hv⟩
    · exact of_eq fun x => by simp [hv]
    · exact of_gate not_mem_reversibleGates (onWires_not (wire₁ t)) fun x => by simp [hv]
    · exact of_gate cnot_mem_reversibleGates (onWires_cnot (wire₂ i t hi)) fun x => by simp [hv, hi]
  rcases ha with ⟨_ | _, ha⟩ | ⟨i, hi, ha⟩
  · exact add (Or.inl ⟨false, by simp [ha]⟩)
  · simpa only [ha, Bool.true_and] using add hb
  rcases hb with ⟨_ | _, hb⟩ | ⟨j, hj, hb⟩
  · exact add (Or.inl ⟨false, by simp [hb]⟩)
  · exact add (Or.inr ⟨i, hi, by simp [ha, hb]⟩)
  by_cases hij : i = j
  · exact add (Or.inr ⟨j, hj, by simp [ha, hb, hij]⟩)
  · exact of_gate toffoli_mem_reversibleGates (onWires_toffoli (wire₃ i j t hij hi hj)) fun x => by simp [ha, hb, hi, hj]

/-- Four gates compute any function of two readable bits, one for each of its monomials. -/
theorem compute (op : Bool → Bool → Bool) (ha : Readable f t a) (hb : Readable f t b) (blank : ∀ x, f x t = false) :
    ReversiblyTakes f (fun x => update (f x) t (op (a x) (b x))) 4 := by
  obtain ⟨c₀, c₁, c₂, c₃, expand⟩ : ∃ c₀ c₁ c₂ c₃ : Bool, ∀ p q,
      op p q = xor (xor (xor (xor false (c₀ && true)) (c₁ && p)) (c₂ && q)) ((c₃ && p) && q) := by
    simp only [Bool.forall_bool]
    cases op false false <;> cases op false true <;> cases op true false <;> cases op true true <;> decide
  have const (c : Bool) : Readable f t fun _ => c := Or.inl ⟨c, fun _ => rfl⟩
  have ha' : Readable f t fun x => c₃ && a x := by cases c₃; exacts [const false, ha]
  exact ((((add_product (const c₀) (const true) fun _ => false).trans (add_product (const c₁) ha _)).trans
    (add_product (const c₂) hb _)).trans (add_product ha' hb _)).congr
    (fun x => update_eq_self_iff.2 (blank x).symm) fun x => by rw [expand]

/-- One gate for each bit adds readable bits to the qubits `w`. -/
theorem copy {κ : Type} [Fintype κ] (w : κ ↪ Ω) (v : X → κ → Bool)
    (hv : ∀ k, (∃ c, ∀ x, v x k = c) ∨ ∃ i, i ∉ Set.range w ∧ ∀ x, v x k = f x i) :
    ReversiblyTakes f (fun x => overwrite w (fun k => xor (f x (w k)) (v x k)) (f x)) (Fintype.card κ) := by
  classical
  let part (T : Finset κ) (x : X) := overwrite w (fun k => xor (f x (w k)) (decide (k ∈ T) && v x k)) (f x)
  suffices all : ∀ T, ReversiblyTakes f (part T) T.card from (all univ).congr (fun _ => rfl) fun x => by simp [part]
  intro T
  induction T using Finset.induction_on with
  | empty => exact of_eq fun x => (overwrite_self w (f x)).symm.trans (by simp [part, comp_def])
  | insert k T hk ih =>
    have read : Readable (part T) (w k) fun x => v x k := (hv k).imp_right fun ⟨i, hi, e⟩ =>
      ⟨i, fun h => hi ⟨k, h.symm⟩, fun x => (e x).trans (overwrite_of_notMem _ _ _ hi).symm⟩
    rw [card_insert_of_notMem hk]
    refine ih.trans ((add_product read read fun x => part T x (w k)).congr (fun x => update_eq_self _ _) fun x => ?_)
    refine (eq_overwrite_iff ..).2 ⟨fun i hi => ?_, funext fun l => ?_⟩
    · exact (update_of_ne (fun h => hi ⟨k, h.symm⟩) _ _).trans (overwrite_of_notMem _ _ _ hi)
    · by_cases hl : l = k <;> simp [part, update_apply, hl, hk]

end ReversiblyTakes
end Steps

/-! ## Bennett's construction -/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The query `x`, the answer register `o`, and `n` ancillas, of which the first `m` hold the values of their gates. -/
def partialRun (w : ℕ → (ι → Bool) → F2) (n m : ℕ) (x : ι → Bool) (o : κ → Bool) : (ι ⊕ κ) ⊕ Fin n → Bool :=
  Sum.elim (Sum.elim x o) fun g => decide (g.val < m) && decide (w g x = 1)

/-- A function with a Boolean circuit of `s` gates has a reversible circuit of `8 s` gates and one more for each output. -/
theorem implementable_xorOracle_reversible {f : (ι → Bool) → κ → Bool} {s : ℕ} (h : HasCirc f s) :
    Implementable reversibleGates (xorOracle f) (8 * s + Fintype.card κ) s (8 * s + Fintype.card κ) := by
  obtain ⟨n, hn, S, hS, outputs⟩ := h
  obtain ⟨w, sub, gates⟩ := hS.exists_seq
  let run (m : ℕ) (o : (ι ⊕ κ → Bool) → κ → Bool) (z : ι ⊕ κ → Bool) := partialRun w n m (z ∘ Sum.inl) (o z)
  -- A wire of the Boolean circuit is a constant, a bit of the query or an ancilla that has been computed.
  have read {m : ℕ} (hm : m ≤ n) (o) {v} (hv : v ∈ inputs (ι → Bool) ∪ w '' Set.Iio m) :
      (∃ c, ∀ z : ι ⊕ κ → Bool, decide (v (z ∘ Sum.inl) = 1) = c) ∨
      ∃ i, ((∀ k, i ≠ .inl (.inr k)) ∧ ∀ g : Fin n, i = .inr g → g.val < m) ∧
        ∀ z, decide (v (z ∘ Sum.inl) = 1) = run m o z i := by
    rcases hv with (⟨⟨i, _⟩, rfl⟩ | ⟨c, rfl⟩) | ⟨g, hg, rfl⟩
    · have same : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b := by decide
      exact Or.inr ⟨.inl (.inl i), by simp, fun z => same _⟩
    · exact Or.inl ⟨_, fun _ => rfl⟩
    · have hg : g < m := hg
      exact Or.inr ⟨.inr ⟨g, hg.trans_le hm⟩, ⟨by simp, fun _ e => Sum.inr.inj e ▸ hg⟩,
        fun z => by simp [run, partialRun, hg]⟩
  have forward (o) : ∀ m ≤ n, ReversiblyTakes (run 0 o) (run m o) (4 * m) := by
    intro m hm
    induction m with
    | zero => exact .of_eq fun _ => rfl
    | succ m ih =>
      obtain ⟨op, a, ha, b, hb, value⟩ := gates m hm
      have readable {v} (hv : v ∈ inputs (ι → Bool) ∪ w '' Set.Iio m) :
          Readable (run m o) (.inr ⟨m, hm⟩) fun z => decide (v (z ∘ Sum.inl) = 1) :=
        (read (Nat.le_of_lt hm) o hv).imp_right fun ⟨i, hi, e⟩ => ⟨i, fun h => lt_irrefl m (hi.2 _ h), e⟩
      have same : ∀ c : F2, (if decide (c = 1) then 1 else 0) = c := by decide
      refine (ih (Nat.le_of_lt hm)).trans ((ReversiblyTakes.compute
        (fun p q => decide (op (if p then 1 else 0) (if q then 1 else 0) = 1)) (readable ha) (readable hb)
        fun z => by simp [run, partialRun]).congr (fun _ => rfl) fun z => funext fun i => ?_)
      simp only [same]
      rcases i with i | ⟨g, hg⟩
      · simp [run, partialRun]
      · by_cases e : g = m
        · subst e; simp [run, partialRun, value]
        · have lt : g < m + 1 ↔ g < m := by omega
          simp [run, partialRun, e, lt]
  let answer (z : ι ⊕ κ → Bool) (k : κ) := xor (z (.inr k)) (f (z ∘ Sum.inl) k)
  have copy : ReversiblyTakes (run n (· ∘ Sum.inr)) (run n answer) (Fintype.card κ) := by
    refine (ReversiblyTakes.copy (Embedding.inr.trans Embedding.inl) (fun z => f (z ∘ Sum.inl)) fun k => ?_).congr
      (fun _ => rfl) fun z => ((eq_overwrite_iff _ _ (run n answer z) _).2 ⟨?_, rfl⟩).symm
    · have same : ∀ b : Bool, b = decide ((if b then 1 else 0 : F2) = 1) := by decide
      exact (read le_rfl (· ∘ Sum.inr) (sub (outputs ⟨k, ()⟩))).imp (fun ⟨c, e⟩ => ⟨c, fun z => (same _).trans (e z)⟩)
        fun ⟨i, hi, e⟩ => ⟨i, fun ⟨l, hl⟩ => hi.1 l hl.symm, fun z => (same _).trans (e z)⟩
    · rintro ((i | k) | g) hi
      exacts [rfl, (hi ⟨k, rfl⟩).elim, rfl]
  obtain ⟨C, size, hC⟩ := ((forward _ n le_rfl).trans copy).trans (forward answer n le_rfl).symm
  refine .of_circuit C (implements_basisMap fun z => ?_) (by omega) (by simpa using hn) (C.depthAtMost_length.mono (by omega))
  simpa only [run, partialRun, Nat.not_lt_zero, decide_false, Bool.false_and, Sum.elim_comp_inl_inr] using hC z

theorem implementable_xorOracle {G : Set QGate} (hG : toffoliHadamard ⊆ G) {f : (ι → Bool) → κ → Bool} {s : ℕ}
    (h : HasCirc f s) : Implementable G (xorOracle f) (8 * s + Fintype.card κ) s (8 * s + Fintype.card κ) :=
  (implementable_xorOracle_reversible h).of_subset fun _ hg => hG (reversibleGates_subset hg)

end Shared.Quantum
