import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Quantum.Programs.Embedding
/-!
# Product states and joint queries

Many copies of a program, each on its own qubits, are in a product state. They stay so under operations on
single copies, under measurements, and under a *joint* query, which holds one query of every copy.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.LockStep
open Classical Sum Function Shared.Quantum
variable {I : QuantumInterface} {ν n : ℕ} {In V Q X Y : Type}

/-! ## Product states -/

/-- The qubits of copy `i`. -/
def qubitsOf (i : Fin ν) : Q ↪ Fin ν × Q := ⟨(i, ·), fun _ _ h => congrArg Prod.snd h⟩

/-- The state in which copy `i` has the state `ψ i`. -/
def product (ψ : Fin ν → Ket (Bits Q)) : Ket (Bits (Fin ν × Q)) := fun z => ∏ i, ψ i fun q => z (i, q)

theorem sum_prod [Fintype Q] [DecidableEq Q] (f : Fin ν → Bits Q → ℝ) :
    ∑ z : Bits (Fin ν × Q), ∏ i, f i (fun q => z (i, q)) = ∏ i, ∑ z, f i z := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin ν) Q Bit) _ _ fun _ => rfl

theorem normSq_product [Fintype Q] [DecidableEq Q] (ψ : Fin ν → Ket (Bits Q)) :
    normSq (product ψ) = ∏ i, normSq (ψ i) := by
  have split (s : Finset (Fin ν)) (c : Fin ν → ℂ) : ‖∏ i ∈ s, c i‖ ^ 2 = ∏ i ∈ s, ‖c i‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s new ih => rw [Finset.prod_insert new, Finset.prod_insert new, norm_mul, mul_pow, ih]
  simp only [normSq, product, split]
  exact sum_prod fun i z => ‖ψ i z‖ ^ 2

private theorem prod_if {p : Fin ν → Prop} {all : Prop} [DecidablePred p] [Decidable all]
    (h : all ↔ ∀ i, p i) (c : Fin ν → ℂ) : (if all then ∏ i, c i else 0) = ∏ i, if p i then c i else 0 := by
  split_ifs with holds
  · exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h.1 holds i)).symm
  · obtain ⟨i, hi⟩ := not_forall.1 (mt h.2 holds)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem product_zeroState : (product fun _ => zeroState) = (zeroState : Ket (Bits (Fin ν × Q))) := by
  funext z
  refine (prod_if (all := z = 0) ⟨fun h _ => h ▸ rfl, fun h => funext fun p => congrFun (h p.1) p.2⟩
    fun _ => 1).symm.trans ?_
  rw [Finset.prod_const_one]
  rfl

theorem collapse_product {ι : Type} (e : ι ≃ Fin ν × X) (qubits : X → Q) (x : Bits (Fin ν × X))
    (ψ : Fin ν → Ket (Bits Q)) : collapse (Prod.map id qubits ∘ e) (x ∘ e) (product ψ) =
      product fun i => collapse qubits (fun k => x (i, k)) (ψ i) := by
  funext z
  simp only [collapse, product]
  refine @prod_if _ _ _ (_) (_)
    ⟨fun h i => funext fun k => ?_, fun h => funext fun k => by exact congrFun (h (e k).1) (e k).2⟩ _
  simpa using congrFun h (e.symm (i, k))

/-- Operations on the single copies, one after another. -/
theorem foldl_product {U : Fin ν → Ket (Bits Q) → Ket (Bits Q)}
    {U' : Fin ν → Ket (Bits (Fin ν × Q)) → Ket (Bits (Fin ν × Q))}
    (h : ∀ i α φ, IsOutside (qubitsOf i) α → U' i (beside (qubitsOf i) α φ) = beside (qubitsOf i) α (U i φ))
    (ψ : Fin ν → Ket (Bits Q)) :
    (List.finRange ν).foldl (fun Ψ i => U' i Ψ) (product ψ) = product fun i => U i (ψ i) := by
  have one (ψ : Fin ν → Ket (Bits Q)) (i) : U' i (product ψ) = product (update ψ i (U i (ψ i))) := by
    let others (z : Bits (Fin ν × Q)) := ∏ j ∈ Finset.univ.erase i, ψ j fun q => z (j, q)
    have split (φ) : product (update ψ i φ) = beside (qubitsOf i) others φ := funext fun z => by
      rw [product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
        rw [update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [split, ← h i others, ← split, update_eq_self]
    exact fun z z' same => Finset.prod_congr rfl fun j hj => congrArg (ψ j) (funext fun q =>
      same _ fun _ h => Finset.ne_of_mem_erase hj (congrArg Prod.fst h).symm)
  suffices ∀ l : List (Fin ν), l.Nodup → ∀ ψ, l.foldl (fun Ψ i => U' i Ψ) (product ψ) =
      product fun i => if i ∈ l then U i (ψ i) else ψ i by simpa using this _ (List.nodup_finRange ν) ψ
  intro l nodup
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at nodup
    intro ψ
    rw [List.foldl_cons, one, ih nodup.2]
    exact congrArg product (funext fun i => by by_cases same : i = j <;> simp [same, nodup.1])

/-! ## Joint queries -/

/-- Each copy makes its own classical queries. In superposition, one query holds a query of every copy. -/
abbrev interface (I : QuantumInterface) (ν : ℕ) : QuantumInterface where
  Kind := Option (Fin ν × I.Kind)
  Query | none => Fin ν × I.Query I.hash | some p => I.Query p.2
  Answer | none => Fin ν × I.Answer I.hash | some p => I.Answer p.2
  cost | none => ν * I.cost I.hash | some p => I.cost p.2
  hash := none
  hashLayers := I.hashLayers

def joint (H : Fin ν → Bits X → Bits Y) (q : Bits (Fin ν × X)) : Bits (Fin ν × Y) :=
  fun p => H p.1 (fun a => q (p.1, a)) p.2

def oracles (O : Fin ν → I.Oracles) : (interface I ν).Oracles
  | none => joint (O · I.hash)
  | some p => O p.1 p.2

def jointRegisters (registers : Fin n × (X ⊕ Y) ↪ Q) : Fin n × (Fin ν × X ⊕ Fin ν × Y) ↪ Fin ν × Q :=
  ⟨fun p => p.2.elim (fun a => (a.1, registers (p.1, inl a.2))) fun a => (a.1, registers (p.1, inr a.2)), by
    rintro ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp +contextual⟩

theorem applyQueries_product (H : Fin ν → Bits X → Bits Y) (registers : Fin n × (X ⊕ Y) ↪ Q)
    (ψ : Fin ν → Ket (Bits Q)) : applyQueries (joint H) (jointRegisters (ν := ν) registers) (product ψ) =
      product fun i => applyQueries (H i) registers (ψ i) := by
  funext z
  simp only [applyQueries, product]
  refine Finset.prod_congr rfl fun i _ => congrArg (ψ i) (funext fun q => ?_)
  rw [Pi.add_apply, Pi.add_apply]
  refine congrArg (z (i, q) + ·) ?_
  by_cases used : ∃ p, registers p = q
  · obtain ⟨⟨j, a | a⟩, rfl⟩ := used <;> rw [registers.injective.extend_apply]
    exacts [(jointRegisters registers).injective.extend_apply _ _ (j, inl (i, a)),
      (jointRegisters registers).injective.extend_apply _ _ (j, inr (i, a))]
  · rw [extend_apply' _ _ _ used]
    exact extend_outside _ _ (by rintro ⟨_, _ | _⟩ h <;> exact used ⟨_, congrArg Prod.snd h⟩)

end ShannonKEM.KEM.Simulation.LockStep
