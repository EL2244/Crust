import TwoWeak.Programs.Products
import Shared.Cryptography.Efficient

/-!
# Efficient families, in the calculus

The definition of an efficient family speaks of machines that write circuits on numbered qubits. It says exactly that keys can be
drawn, and that any machine that holds a key can simulate the member, with a negligible error.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum Cryptography
variable {N : Type} {G : ℕ → Type} {F F' : Family G} {A : ∀ κ, Access N (G κ)} {δ : ℕ → ℝ}

/-- A machine that knows a key, and may make the error `δ`, simulates the member with that key. -/
def SimulatesMembers (F : Family G) (A : ∀ κ, Access N (G κ)) (δ : ℕ → ℝ) : Prop :=
  ∀ {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {κ : α → ℕ} {K : ∀ a, F.Key (κ a)}, PTime e κ → PTime e K →
    (∀ a, |δ (κ a)| ≤ (E a).error) → Simulates e E (fun a => A (κ a)) fun a => F.member (κ a) (K a)

/-- Keys that can be drawn in polynomial time have polynomial length. -/
theorem bounded_keys (keys : Samplable fun κ => unif (F.Key κ)) : Bounded enc F.Key := by
  obtain ⟨coins, draw, hcoins, hdraw, uniform⟩ := samplable_iff.1 keys
  refine .of_surjective (f := draw) (by ptime) hdraw fun κ K => ?_
  obtain ⟨r, -, eq⟩ := Law.mem_support_map.1 (uniform κ ▸ mem_support_unif K : K ∈ (law (draw κ)).support)
  exact ⟨r, eq⟩

theorem negligible_abs (small : Negligible δ) : Negligible fun κ => |δ κ| := small.trans_abs_le fun _ => (abs_abs _).le

theorem negligible_sum {δ : N → ℕ → ℝ} (small : ∀ m, Negligible (δ m)) (s : Finset N) : Negligible fun κ => ∑ m ∈ s, δ m κ :=
  s.sum_fn δ ▸ s.sum_induction δ Negligible (fun _ _ => .add) .zero fun m _ => small m

theorem codeOp_map {M M' : Type} (gate : M' → QGate) (f : M → M') (n : ℕ) (C : List (M × List ℕ)) :
    codeOp gate n (C.map fun c => (f c.1, c.2)) = codeOp (gate ∘ f) n C := by
  induction C <;> simp [codeOp, *]

/-- The circuits of an efficient family can be used inside other circuits. -/
theorem exists_simulatesMembers (hA : IsUniformAccess A) (h : F.IsEfficient A) : ∃ δ, Negligible δ ∧ SimulatesMembers F A δ := by
  have := hA.finite
  have := Fintype.ofFinite N
  choose ancillas code δ hancillas written small close using h.circuits
  refine ⟨fun κ => ∑ m, |δ m κ|, negligible_sum (fun m => negligible_abs (small m)) _, ?_⟩
  intro α Name _ e E κ K hκ hK tolerated m
  have arity := (hA.arity m).call hκ
  have extra := (hancillas m).call hκ
  have numbered : PTime e fun a => (code m (κ a) (K a)).map fun c => ((.inl c.1 : ℕ ⊕ Name), c.2) :=
    ((written m).call hκ hK).map (by ptime)
  refine .of_code (ptime_relabel (w := fun _ => finSumFinEquiv.symm.toEmbedding) (ptime_below numbered (arity.addNat extra))
    (.finSumFinEquiv_symm arity.weaken .var)) (.fin arity) (.fin extra) (.const 1) (fun _ => hA.unitary _ _ m) fun a => ?_
  rw [run_relabel, run_below, codeOp_map, Nat.cast_one, one_mul]
  refine .mono (δ := δ m (κ a)) (implementsWithin_iff.1 ?_) ?_
  · exact (onWires_symm_onWires finSumFinEquiv.symm _).symm ▸ close m (κ a) (K a)
  · calc δ m (κ a) ≤ |δ m (κ a)| := le_abs_self _
      _ ≤ ∑ m, |δ m (κ a)| := Finset.single_le_sum (fun m _ => abs_nonneg (δ m (κ a))) (Finset.mem_univ m)
      _ ≤ (E a).error := (le_abs_self _).trans (tolerated a)

/-- Conversely, a simulation in the environment without oracles is a circuit of standard gates. -/
theorem SimulatesMembers.isEfficient (h : SimulatesMembers F A δ) (small : Negligible δ) (hA : IsUniformAccess A)
    (keys : Samplable fun κ => unif (F.Key κ)) : F.IsEfficient A := by
  refine ⟨keys, fun m => ?_⟩
  let noOracles (p : Σ κ, F.Key κ) : Env Empty := ⟨Empty.elim, (·.elim), |δ p.1|, abs_nonneg _⟩
  have runs : Runs (ext enc F.Key) noOracles fun p => (A p.1).oracle (F.member p.1 p.2) m :=
    h PTime.self.weaken .var (fun _ => le_rfl) m
  obtain ⟨s, hs, C, written, close⟩ := Runs.common (U := fun κ K => (A κ).oracle (F.member κ K) m) runs (bounded_keys keys)
  have arity := (hA.arity m).ptime
  have numbered : PTime (ext enc F.Key) fun p => relabel Fin.val (relabel finSumFinEquiv.toEmbedding (C p)) :=
    ptime_relabel (ptime_relabel written (.finSumFinEquiv arity.weaken.weaken .var)) (by ptime)
  refine ⟨s, fun κ K => (relabel Fin.val (relabel finSumFinEquiv.toEmbedding (C ⟨κ, K⟩))).map fun c => (c.1.getLeft?.getD 0, c.2),
    fun κ => s κ * |δ κ|, hs.polyTime, efficient_iff.2 (numbered.map (by ptime)),
    (negligible_abs small).poly_mul (polyBounded_of_pbound hs.pbound), fun κ K => ?_⟩
  have standard : (numberedGate ∘ fun c : ℕ ⊕ Empty => c.getLeft?.getD 0) = Sum.elim numberedGate Empty.elim :=
    funext (Sum.rec (fun _ => rfl) (·.elim))
  rw [codeOp_map _ fun c : ℕ ⊕ Empty => c.getLeft?.getD 0, standard, codeOp_relabel_val, run_relabel]
  exact implementsWithin_iff.2 (close ⟨κ, K⟩)

theorem isEfficient_iff (hA : IsUniformAccess A) :
    F.IsEfficient A ↔ (Samplable fun κ => unif (F.Key κ)) ∧ ∃ δ, Negligible δ ∧ SimulatesMembers F A δ :=
  ⟨fun h => ⟨h.keys, exists_simulatesMembers hA h⟩, fun ⟨keys, _, small, h⟩ => SimulatesMembers.isEfficient h small hA keys⟩

end TwoWeak.Programs
