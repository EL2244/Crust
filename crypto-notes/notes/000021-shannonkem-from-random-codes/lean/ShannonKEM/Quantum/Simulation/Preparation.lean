import ShannonKEM.Quantum.Simulation.Subroutines
/-!
# Filling the memories

Before a run, the solver computes bits and stores tables. Memories start empty and an empty entry reads
as zero, so it has to write only the entries that may be nonzero.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω V W Q Q' ι κ E : Type}

/-- Starting from `K₀`, the solver comes to know `K` at the cost `n`. -/
inductive Prepares (R : Ω → RandomFunction) (K₀ : Set (Item Ω)) : ℕ → Set (Item Ω) → Prop
  | start : Prepares R K₀ 0 K₀
  | le {n m : ℕ} {K} : Prepares R K₀ n K → n ≤ m → Prepares R K₀ m K
  | compute {ι : Type} {n m : ℕ} {K} {u : Ω → Bits ι} :
    Prepares R K₀ n K → Known R K m u → Prepares R K₀ (n + m) (K ∪ bitsOf u)
  | store {E : Type} [Fintype E] {a b n : ℕ} {K} (T : Ω → Bits (Fin a) → Bits (Fin b))
    (address : E → Ω → Bits (Fin a)) : Prepares R K₀ n K →
    (∀ e, bitsOf (fun ω => address e ω ⧺ T ω (address e ω)) ⊆ K) →
    (∀ ω x, (∀ e, address e ω ≠ x) → T ω x = 0) →
    Prepares R K₀ (n + Fintype.card E * (a + b + 1)) (insert (.table a b T) K)

variable {R : Ω → RandomFunction} {K₀ K : Set (Item Ω)} {n m : ℕ}

namespace Prepares

theorem bits (h : Prepares R K₀ n K) {u : Ω → Bits ι} (known : Known R K m u) :
    ∃ K', K ⊆ K' ∧ bitsOf u ⊆ K' ∧ Prepares R K₀ (n + m) K' :=
  ⟨_, fun _ => .inl, fun _ => .inr, h.compute known⟩

theorem table [Fintype ι] [Fintype κ] [Fintype E] (h : Prepares R K₀ n K) (T : Ω → Bits ι → Bits κ)
    (address : E → Ω → Bits ι) (known : ∀ e, Known R K m fun ω => address e ω ⧺ T ω (address e ω))
    (support : ∀ ω x, (∀ e, address e ω ≠ x) → T ω x = 0) : ∃ K', K ⊆ K' ∧ tableOf T ∈ K' ∧
      Prepares R K₀ (n + Fintype.card E * (m + Fintype.card ι + Fintype.card κ + 1)) K' := by
  obtain ⟨K', sub, entries, h⟩ := h.bits (.family known)
  refine ⟨insert (tableOf T) K', fun _ hi => .inr (sub hi), .inl rfl,
    (store (fun ω x o => T ω (fun i => x (Fintype.equivFin ι i)) ((Fintype.equivFin κ).symm o))
      (fun e ω i => address e ω ((Fintype.equivFin ι).symm i)) h (fun e => bitsOf_subset.2 ?_)
      fun ω x other => ?_).le (le_of_eq (by ring))⟩
  · simp only [Equiv.symm_apply_apply]
    rintro (i | o)
    exacts [entries ⟨(e, inl ((Fintype.equivFin ι).symm i)), rfl⟩,
      entries ⟨(e, inr ((Fintype.equivFin κ).symm o)), rfl⟩]
  · exact funext fun o => congrFun (support ω _ fun e same => other e (by simp [same])) _

theorem list [Fintype ι] {S : ℕ} (h : Prepares R K₀ n K) {list : Fin S → Ω → Bits ι}
    (known : ∀ s, bitsOf (list s) ⊆ K) (few : S ≤ 2 ^ 20) (short : Fintype.card ι ≤ 2 ^ 26) :
    ∃ K', K ⊆ K' ∧ listTable list ∈ K' ∧ Prepares R K₀ (n + 2 ^ 47) K' := by
  obtain ⟨K', sub, stored, h⟩ := h.table (fun ω x (_ : Unit) => truth (∃ s, x = list s ω)) list
    (fun s => (Known.given (known s)).append
      ((Known.const fun _ => 1).congr le_rfl fun _ _ => (truth_pos ⟨s, rfl⟩).symm))
    fun ω x other => funext fun _ => truth_neg fun ⟨s, same⟩ => other s same.symm
  have := Nat.mul_le_mul few
    (by rw [Fintype.card_unit]; omega : 0 + 2 + Fintype.card ι + Fintype.card Unit + 1 ≤ 2 ^ 27)
  exact ⟨K', sub, stored, h.le (by rw [Fintype.card_fin]; omega)⟩

end Prepares

/-- Write the values of a function at some addresses of one memory. -/
theorem exists_fill {a b : ℕ} (name : List ℕ) (address : E → Fin a → W) (word : E → Fin b → W)
    (t : Finset E) : ∃ l : Steps W, l.cost = t.card * (a + b + 1) ∧
      ∀ R s (T : Bits (Fin a) → Bits (Fin b)), (∀ e, s.wires ∘ word e = T (s.wires ∘ address e)) →
      (l.run R s).wires = s.wires ∧ (∀ p, p.1 ≠ name → (l.run R s).memory p = s.memory p) ∧
      ∀ x, (l.run R s).memory (name, List.ofFn x) =
        if ∃ e ∈ t, s.wires ∘ address e = x then List.ofFn (T x) else s.memory (name, List.ofFn x) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨[], by simp [Steps.cost], fun _ _ _ _ => by simp [Steps.run]⟩
  | insert e t new ih =>
    obtain ⟨l, cost, spec⟩ := ih
    refine ⟨l ++ [.store name (List.ofFn (address e)) (List.ofFn (word e))], ?_, fun R s T right => ?_⟩
    · rw [Steps.cost_append, cost, Finset.card_insert_of_notMem new, Nat.succ_mul]
      simp [Steps.cost, Step.cost]
    obtain ⟨wires, others, entries⟩ := spec R s T right
    rw [Steps.run_append]
    generalize l.run R s = s' at wires others entries
    simp only [Steps.run, List.foldl_cons, List.foldl_nil, Step.run, List.map_ofFn, wires, right, true_and]
    refine ⟨fun p hp => ?_, fun x => ?_⟩
    · rw [update_of_ne fun h => hp (congrArg Prod.fst h), others p hp]
    by_cases here : s.wires ∘ address e = x
    · rw [ite_eq_left ⟨e, by simp, here⟩, here, update_self]
    · rw [update_of_ne fun h => here (List.ofFn_injective (congrArg Prod.snd h)).symm, entries]
      exact if_congr (by simp [here]) rfl rfl

/-- The memories of the tables that are not known yet are empty. -/
def Layout.Fresh (A : Layout Ω V W Q Q') (K : Set (Item Ω)) (s : State W) : Prop :=
  ∀ i ∉ K, ∀ address, s.memory (A.memory i, address) = []

theorem Prepares.steps (h : Prepares R K₀ n K) (A : Layout Ω V W Q Q') : ∃ l : Steps W, l.cost ≤ n ∧
    ∀ ω s, A.Holds ω K₀ s → A.Fresh K₀ s → A.Holds ω K (l.run (R ω) s) ∧ A.Fresh K (l.run (R ω) s) ∧
      A.program.pull (l.run (R ω) s) = A.program.pull s := by
  induction h with
  | start => exact ⟨[], le_rfl, fun _ _ holds fresh => ⟨holds, fresh, rfl⟩⟩
  | le _ le ih => exact ih.imp fun _ => And.imp_left (·.trans le)
  | compute _ known ih =>
    obtain ⟨l, cost, spec⟩ := ih
    obtain ⟨l', cost', computes⟩ := Derives.steps known A
    refine ⟨l ++ l', by rw [Steps.cost_append]; omega, fun ω s holds fresh => ?_⟩
    obtain ⟨holds, fresh, program⟩ := spec ω s holds fresh
    obtain ⟨learns, new⟩ := computes ω _ holds
    rw [Steps.run_append]
    exact ⟨fun i hi => hi.elim (learns.holds holds i) (new i),
      fun i hi _ => by rw [learns.memory, fresh i fun h => hi (.inl h)], learns.program.trans program⟩
  | @store E _ a b n K T address _ known support ih =>
    obtain ⟨l, cost, spec⟩ := ih
    by_cases old : Item.table a b T ∈ K
    · rw [Set.insert_eq_of_mem old]
      exact ⟨l, by omega, spec⟩
    obtain ⟨l', cost', fills⟩ := exists_fill (A.memory (.table a b T))
      (fun e i => A.wire (inl (address e · i))) (fun e o => A.wire (inl fun ω => T ω (address e ω) o))
      Finset.univ
    refine ⟨l ++ l', by rw [Steps.cost_append, cost', Finset.card_univ]; omega, fun ω s holds fresh => ?_⟩
    obtain ⟨holds, fresh, program⟩ := spec ω s holds fresh
    rw [Steps.run_append]
    generalize l.run (R ω) s = s' at holds fresh program
    have addresses (e) : s'.wires ∘ (fun i => A.wire (inl (address e · i))) = address e ω :=
      funext fun i => holds _ (known e ⟨inl i, rfl⟩)
    obtain ⟨wires, others, entries⟩ := fills (R ω) s' (T ω) fun e => by
      rw [addresses]; exact funext fun o => holds _ (known e ⟨inr o, rfl⟩)
    generalize l'.run (R ω) s' = s'' at wires others entries
    refine ⟨?_, fun i hi _ => ?_, Eq.trans (congrArg₂ State.mk (congrArg (· ∘ A.program.wire) wires)
      (funext fun _ => others _ (A.memory_apart _ _).symm)) program⟩
    · rintro i (rfl | hi)
      · intro x o
        rw [entries]
        split_ifs with used
        · simp
        · rw [fresh _ old, support ω x fun e h => used ⟨e, Finset.mem_univ _, (addresses e).trans h⟩]
          rfl
      cases i with
      | bit g => exact (congrFun wires _).trans (holds _ hi)
      | table a' b' T' =>
        intro x o
        rw [others (A.memory (.table a' b' T'), _) fun h => old (A.memory.injective h ▸ hi)]
        exact holds _ hi x o
    · rw [others _ fun h => hi (.inl (A.memory.injective h)), fresh i fun h => hi (.inr h)]

end ShannonKEM.KEM.Simulation
