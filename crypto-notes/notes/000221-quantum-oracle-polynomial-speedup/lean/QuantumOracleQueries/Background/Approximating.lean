import QuantumOracleQueries.Background.Approximating.Errors
import QuantumOracleQueries.Background.QuantumSampling

/-!
# Operators that can be approximated in polynomial time

Most unitaries have no exact circuit of standard gates. We ask for an error `1 / D` at a cost polynomial in `D`, which is much
less than the Solovay–Kitaev theorem gives. The notion is closed under polynomially long products: approximate each factor
more finely, and let the factors share their ancillas.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

section
variable {α : Type} (e : α → Tree) {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  (U : ∀ a, Op (ι a → Bool))

/-- Given `e a`, a classical machine writes in polynomial time a circuit of standard gates that has `k a` ancillas and applies
`U a` up to an error `δ a`. -/
def CompilesWithin (k : α → ℕ) (δ : α → ℝ) : Prop :=
  ∃ V : ∀ a, Op (ι a ⊕ Fin (k a) → Bool), Compiles e V Empty.elim ∧ ∀ a, ImplementsWithin (δ a) (V a) (U a)

/-- Given `e a` and a number `D` in unary, it can make the error `1 / (D + 1)`. -/
structure Approximable : Prop where
  isUnitary : ∀ a, IsUnitary (U a)
  circuit : ∃ k, CompilesWithin (ext e fun _ => ℕ) (fun p => U p.1) k fun p => 1 / (p.2 + 1)

end

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree}
  {ι κ μ : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]
  [∀ a, Fintype (μ a)] [∀ a, DecidableEq (μ a)] [∀ a, Coded (μ a)] {U V : ∀ a, Op (ι a → Bool)} {k k' : α → ℕ} {δ δ' : α → ℝ}

/-! ## A given error -/

/-- A circuit can be moved to other qubits, with any number of ancillas that is large enough. -/
theorem Compiles.within {V : ∀ a, Op (ι a ⊕ μ a → Bool)} (hV : Compiles e V Empty.elim)
    (near : ∀ a, ImplementsWithin (δ a) (V a) (U a)) {w : ∀ a, ι a ↪ κ a} (hκ : Listed e κ) (hw : PTime e fun a i => w a i)
    (hk : PTime e k) (enough : ∀ a, Fintype.card (μ a) ≤ k a) : CompilesWithin e (fun a => onWires (w a) (U a)) k δ := by
  obtain ⟨u, hu⟩ := hV.listed.of_sum_right.exists_embedding (.fin hk) fun a => by simpa using enough a
  have wires : PTime e fun a i => (w a).sumMap (u a) i :=
    (PTime.lam (f := fun a i => (.inl (w a i) : κ a ⊕ Fin (k a))) hw.listed hw.unlam.inl).sumElimTable
      (PTime.lam (f := fun a i => (.inr (u a i) : κ a ⊕ Fin (k a))) hu.listed hu.unlam.inr)
  exact ⟨_, hV.onWires (hκ.sum (.fin hk)) wires, fun a => (near a).relabel (w a) (u a)⟩

/-- The same, on its own qubits. -/
theorem Compiles.within_self {V : ∀ a, Op (ι a ⊕ μ a → Bool)} (hV : Compiles e V Empty.elim)
    (near : ∀ a, ImplementsWithin (δ a) (V a) (U a)) (hk : PTime e k) (enough : ∀ a, Fintype.card (μ a) ≤ k a) :
    CompilesWithin e U k δ := by
  have hι := hV.listed.of_sum_left
  simpa only [onWires_refl] using hV.within near (w := fun _ => .refl _) hι (.lam hι .var) hk enough

namespace CompilesWithin

/-- The number of ancillas is polynomial. -/
theorem ptime : CompilesWithin e U k δ → PTime e k
  | ⟨_, hV, _⟩ => .of_listed_fin hV.listed.of_sum_right

theorem more_ancillas (h : CompilesWithin e U k δ) (hk : PTime e k') (le : ∀ a, k a ≤ k' a) : CompilesWithin e U k' δ :=
  let ⟨_, hV, near⟩ := h
  hV.within_self near hk (by simpa using le)

end CompilesWithin

/-! ## Any inverse polynomial error -/

/-- An exact circuit is an approximate one. -/
theorem Compiles.approximable (h : Compiles e U Empty.elim) : Approximable e U := by
  have hι := h.listed
  have beside : Compiles e (fun a => onWires (Embedding.inl : ι a ↪ ι a ⊕ Fin 0) (U a)) Empty.elim :=
    h.onWires (by ptime) (.lam hι PTime.var.inl)
  exact ⟨h.isUnitary, fun _ => 0, _, beside.pull Sigma.fst ptree_ext,
    fun p => (ImplementsWithin.of_implements (implements_onWires_inl _)).mono (by positivity)⟩

namespace Approximable

/-- The precision may be computed from other parameters. -/
theorem within (h : Approximable e U) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) {D : α' → ℕ} (hD : PTime e' D) :
    ∃ k, CompilesWithin e' (fun a => U (φ a)) k fun a => 1 / (D a + 1) :=
  let ⟨_, _, hV, near⟩ := h.circuit
  ⟨_, _, hV.pull (fun a => ⟨φ a, D a⟩) (hφ.node hD), fun a => near ⟨φ a, D a⟩⟩

protected theorem congr (h : Approximable e U) (eq : ∀ a, V a = U a) : Approximable e V := funext eq ▸ h

protected theorem pull (h : Approximable e U) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Approximable e' fun a => U (φ a) :=
  ⟨fun _ => h.isUnitary _, h.within (fun p : Σ _ : α', ℕ => φ p.1) (hφ.pull Sigma.fst ptree_ext) PTime.var⟩

protected theorem onWires {w : ∀ a, ι a ↪ κ a} (hU : Approximable e U) (hκ : Listed e κ) (hw : PTime e fun a i => w a i) :
    Approximable e fun a => onWires (w a) (U a) := by
  obtain ⟨k, h⟩ := hU.circuit
  have ⟨V, hV, near⟩ := h
  exact ⟨fun a => (hU.isUnitary a).onWires _, k, hV.within near (hκ.pull _ ptree_ext) hw.weaken h.ptime (by simp)⟩

/-- Each of two factors is allowed half of the error. -/
protected theorem mul (hU : Approximable e U) (hV : Approximable e V) : Approximable e fun a => U a * V a := by
  have finer : PTime (ext e fun _ => ℕ) fun p => 2 * p.2 + 1 := by ptime
  obtain ⟨k, h⟩ := hU.within Sigma.fst ptree_ext finer
  obtain ⟨k', h'⟩ := hV.within Sigma.fst ptree_ext finer
  have both : PTime (ext e fun _ => ℕ) fun p => k p + k' p := by ptime [h.ptime, h'.ptime]
  obtain ⟨C, hC, near⟩ := h.more_ancillas both fun _ => Nat.le_add_right ..
  obtain ⟨C', hC', near'⟩ := h'.more_ancillas both fun _ => Nat.le_add_left ..
  refine ⟨fun a => (hU.isUnitary a).mul (hV.isUnitary a), _, _, hC.mul hC', fun p => ?_⟩
  refine ((near p).mul (near' p) (hC.isUnitary p) (hV.isUnitary p.1)).mono ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

/-- Polynomially many operators, one after another. -/
protected theorem evolve {U : ∀ a, ℕ → Op (ι a → Bool)} {n : α → ℕ}
    (hU : Approximable (ext e fun _ => ℕ) fun p => U p.1 p.2) (hn : PTime e n) :
    Approximable e fun a => evolve (U a) (n a) := by
  -- The parameters are `a`, the precision `D` and a step `t`, of which only those up to `n a` matter.
  obtain ⟨k, h⟩ := hU.within (e' := ext (ext e fun _ => ℕ) fun _ => ℕ) (fun q => ⟨q.1.1, q.2⟩) (by ptree)
    (D := fun q => n q.1.1 * (q.1.2 + 1)) (by ptime)
  obtain ⟨K, hK, enough⟩ : ∃ K : (Σ _ : α, ℕ) → ℕ, PTime (ext e fun _ => ℕ) K ∧ ∀ p, ∀ t ≤ n p.1, k ⟨p, t⟩ ≤ K p :=
    ⟨fun p => ∑ t ∈ Finset.range (n p.1 + 1), k ⟨p, t⟩, by ptime [h.ptime], fun p t ht =>
      Finset.single_le_sum (f := fun t => k ⟨p, t⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨V, hV, near⟩ := h
  have steps := hV.pull (e' := ext (ext e fun _ => ℕ) fun _ => ℕ) (fun q => ⟨q.1, min q.2 (n q.1.1)⟩) (by ptree)
  obtain ⟨C, hC, near⟩ := steps.within_self (fun _ => near _) hK.weaken fun q => by simpa using enough q.1 _ (min_le_right ..)
  refine ⟨fun a => isUnitary_evolve (fun t => hU.isUnitary ⟨a, t⟩) _, K, _,
    Compiles.evolve (ι := fun p => ι p.1 ⊕ Fin (K p)) (U := fun p t => C ⟨p, t⟩) hC hn.weaken, fun ⟨a, D⟩ => ?_⟩
  refine (ImplementsWithin.evolve (δ := 1 / (n a * (D + 1) + 1)) (fun t => hC.isUnitary ⟨⟨a, D⟩, t⟩)
    (fun t => hU.isUnitary ⟨a, t⟩) fun t ht => ?_).mono ?_
  · simpa only [Nat.min_eq_left ht.le, Nat.cast_mul, Nat.cast_succ] using near ⟨⟨a, D⟩, t⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- A distinction of cases. -/
protected theorem cases {c : α → Prop} (hc : PDec e c) (yes : Approximable (sub e c) fun p => U p.1)
    (no : Approximable (sub e fun a => ¬c a) fun p => U p.1) : Approximable e U := by
  classical
  obtain ⟨k, h⟩ := yes.within (e' := sub (ext e fun _ => ℕ) fun p => c p.1) (fun p => ⟨p.1.1, p.2⟩) (by ptree) PTime.var.restrict
  obtain ⟨k', h'⟩ :=
    no.within (e' := sub (ext e fun _ => ℕ) fun p => ¬c p.1) (fun p => ⟨p.1.1, p.2⟩) (by ptree) PTime.var.restrict
  have ancillas : PTime (ext e fun _ => ℕ) fun p => if hp : c p.1 then k ⟨p, hp⟩ else k' ⟨p, hp⟩ :=
    .dite hc.weaken h.ptime h'.ptime
  obtain ⟨C, hC, near⟩ := h.more_ancillas ancillas.restrict fun p => by rw [dite_eq_left p.2]
  obtain ⟨C', hC', near'⟩ := h'.more_ancillas ancillas.restrict fun p => by rw [dite_eq_right p.2]
  refine ⟨fun a => by_cases (fun ha => yes.isUnitary ⟨a, ha⟩) fun ha => no.isUnitary ⟨a, ha⟩,
    fun p => if hp : c p.1 then k ⟨p, hp⟩ else k' ⟨p, hp⟩, fun p => if hp : c p.1 then C ⟨p, hp⟩ else C' ⟨p, hp⟩,
    .cases hc.weaken (hC.congr fun p => dite_eq_left p.2) (hC'.congr fun p => dite_eq_right p.2), fun p => ?_⟩
  by_cases hp : c p.1
  · exact (congrArg (ImplementsWithin _ · _) (dite_eq_left hp)).mpr (near ⟨p, hp⟩)
  · exact (congrArg (ImplementsWithin _ · _) (dite_eq_right hp)).mpr (near' ⟨p, hp⟩)

protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hU : Approximable e U) (hV : Approximable e V) :
    Approximable e fun a => if c a then U a else V a :=
  .cases hc ((hU.pull Subtype.val ptree_sub).congr fun p => ite_eq_left p.2)
    ((hV.pull Subtype.val ptree_sub).congr fun p => ite_eq_right p.2)

/-- A fixed gate, on qubits that are computed in polynomial time. -/
protected theorem gateAt {g : QGate} (hg : Approximable (enc : Unit → Tree) fun _ => g.matrix) {n : α → ℕ} {l : α → List ℕ}
    (hn : PTime e n) (hl : PTime e l) : Approximable e fun a => gateAt (n a) g (l a) := by
  let fits (a : α) (w : Fin g.arity → Fin (n a)) := (∀ i j, w i = w j → i = j) ∧ l a = List.ofFn fun i => (w i).val
  have maps : Listed e fun a => Fin g.arity → Fin (n a) := .piConst _ (.fin hn)
  refine .cases (c := fun a => ∃ w, fits a w) (by simp only [fits]; ptime) ?_ ?_
  · obtain ⟨w, hw, correct⟩ := PDec.exists_ptime (e := sub e fun a => ∃ w, fits a w) (p := fun p => fits p.1)
      (maps.pull _ ptree_sub) (by simp only [fits]; ptime) fun p => p.2
    exact ((hg.pull (fun _ => ()) (PTime.const ())).onWires (w := fun p => ⟨w p, (correct p).1⟩) (.fin hn.restrict) hw).congr
      fun p => (congrArg _ (correct p).2).trans (gateAt_ofFn g ⟨w p, (correct p).1⟩)
  · exact (Compiles.one (.fin hn.restrict)).approximable.congr fun p =>
      dite_eq_right fun ⟨w, h⟩ => p.2 ⟨w, fun _ _ e => w.injective e, h⟩

/-- Run a circuit on a basis state and measure. -/
theorem qApprox {x : ∀ a, ι a → Bool} {μ : ∀ a, Law (ι a → Bool)} (hU : Approximable e U) (hx : PTime e x)
    (born : ∀ a E, (μ a).pr E = outcomeProb (U a *ᵥ ket (x a)) E) : QApprox e μ := by
  obtain ⟨k, h⟩ := hU.circuit
  have hk := h.ptime
  have hι := hx.listed
  obtain ⟨V, hV, near⟩ := h
  have state (p : Σ _ : α, ℕ) := (hV.isUnitary p).isState_mulVec (isState_ket (Sum.elim (x p.1) fun _ => false))
  refine ⟨_, (hV.qSample (by ptime) fun p => (state p).pr_law).map (f := fun _ z i => z (.inl i)) (by ptime), fun p E => ?_⟩
  rw [Law.pr_map, IsState.pr_law, born, ← sideBySide_ket]
  exact (near p).abs_outcomeProb_sub_le (hV.isUnitary p) (hU.isUnitary p.1) (isState_ket _) E

end Approximable
end QuantumOracleQueries
