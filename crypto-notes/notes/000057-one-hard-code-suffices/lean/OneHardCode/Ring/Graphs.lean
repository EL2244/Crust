import OneHardCode.Ring.Programs

/-!
# The graph of a program

Put any mask on each node and on each output. The *defect* of a node is its mask plus the masks that its open edges lead to. Over
the active nodes the defects cancel, except for the masks of the start and of the outputs. The ring and the garbling use nothing
else about programs: they arrange that each defect is a short sum of entries of a list.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Fintype

variable {P K α β : Type} [AddCommGroup P] [Fintype α] [Fintype β] {s c : ℕ}

/-- An acyclic graph with two labelled edges out of each node, which computes `F`. -/
structure Graph (F : P × (K → F2) → α → F2) (size cost : ℕ) : Type 1 where
  Node : Type
  [fintype : Fintype Node]
  start : Node
  next : Node → Bool → Node ⊕ α
  label : Node → Bool → P × (K → F2) → F2
  rank : Node → ℕ
  /-- The parity of the number of open paths from the start to a node. -/
  active : P × (K → F2) → Node → F2
  card_le : card Node ≤ size
  literal : ∀ a e, Literal (label a e)
  acyclic : ∀ a e b, next a e = .inl b → rank a < rank b
  sparse : ∀ x, Sparse cost (active x)
  efficient : Ands (fun q : (P × (K → F2)) × F2 => (q.2 • active q.1, q.2 • F q.1)) (2 * size)
  telescopes : ∀ x (V : Type) [AddCommGroup V] [Module F2 V] (mask : Node ⊕ α → V),
    codeword (fun a => mask (.inl a) + ∑ e, label a e x • mask (next a e)) (active x) =
      mask (.inl start) + codeword (fun o => mask (.inr o)) (F x)

attribute [instance] Graph.fintype

theorem Literal.affine {f : P × (K → F2) → F2} (h : Literal f) : Affine f := by
  cases h with
  | data h => exact (AffineIn.refl _).fst.map h
  | key i => affine

theorem ands_sum {X Y ι : Type} [AddCommGroup X] [AddCommGroup Y] (T : Finset ι) {f : X → ι → Y} {n : ι → ℕ}
    (h : ∀ i, Ands (fun x => f x i) (n i)) : Ands (fun x => ∑ i ∈ T, f x i) (∑ i ∈ T, n i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact .of_affine (.const 0)
  | insert i T hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- A single node. -/
def Graph.node {label : Bool → P × (K → F2) → F2} (target : Bool → α) (literal : ∀ e, Literal (label e)) :
    Graph (fun x => ∑ e, label e x • unit (target e)) 1 1 where
  Node := Unit
  start := ()
  next _ e := .inr (target e)
  label _ := label
  rank _ := 0
  active _ := unit ()
  card_le := by simp
  literal _ := literal
  acyclic := by simp
  sparse _ := sparse_unit _
  efficient := by
    have products : Ands (fun (q : (P × (K → F2)) × F2) e => q.2 * label e q.1) _ :=
      .pi fun e => (Ands.affine fun q : (P × (K → F2)) × F2 => q.2).mul (.affine _ ((AffineIn.refl _).fst.map (literal e).affine))
    exact ((products.share (.affine fun r => (r.1.2 • unit (), ∑ e, r.2 e • unit (target e)))).mono (by simp)).congr
      fun q => by simp only [Finset.smul_sum, mul_smul]
  telescopes := by simp [codeword_add, codeword_smul]

/-- The graph `A`, with each of its outputs `b` replaced by the start of the graph `B b`. -/
def Graph.bind {F : P × (K → F2) → β → F2} {G : β → P × (K → F2) → α → F2} {total : ℕ} {s' c' : β → ℕ} (A : Graph F s c)
    (B : ∀ b, Graph (G b) (s' b) (c' b)) (cost : ∀ x, ∑ b with F x b ≠ 0, c' b ≤ total) :
    Graph (fun x => codeword (fun b => G b x) (F x)) (s + ∑ b, s' b) (c + total) where
  Node := A.Node ⊕ Σ b, (B b).Node
  start := .inl A.start
  next := Sum.elim (fun a e => .inl ((A.next a e).map id fun b => ⟨b, (B b).start⟩))
    fun a e => ((B a.1).next a.2 e).map (fun n => .inr ⟨a.1, n⟩) id
  label := Sum.elim A.label fun a => (B a.1).label a.2
  rank := Sum.elim A.rank fun a => Finset.univ.sup A.rank + 1 + (B a.1).rank a.2
  active x := codeword (fun a => unit (.inl a)) (A.active x) +
    codeword (fun b => codeword (fun a => unit (.inr ⟨b, a⟩)) ((B b).active x)) (F x)
  card_le := by
    rw [card_sum, card_sigma]
    exact Nat.add_le_add A.card_le (Finset.sum_le_sum fun b _ => (B b).card_le)
  literal := Sum.rec A.literal fun a => (B a.1).literal a.2
  acyclic := by
    rintro (a | ⟨b, a⟩) e n
    · have top : A.rank a ≤ Finset.univ.sup A.rank := Finset.le_sup (Finset.mem_univ a)
      rcases h : A.next a e with a' | b <;> simp only [Sum.elim_inl, h, Sum.inl.injEq] <;> rintro rfl
      exacts [A.acyclic _ _ _ h, by simp; omega]
    · rcases h : (B b).next a e with a' | o <;> simp only [Sum.elim_inr, h] <;> rintro ⟨⟩
      simpa using (B b).acyclic _ _ _ h
  sparse x := by
    refine (((A.sparse x).combination fun _ => sparse_unit _).mono (by omega)).add ?_
    rw [codeword_eq_sum_support]
    exact (SumOf.sum _ fun b => ((B b).sparse x).combination fun _ => sparse_unit _).mono (by simpa using cost x)
  efficient := by
    have rest := ands_sum Finset.univ fun b =>
      ((B b).efficient.pre fun r : ((P × (K → F2)) × F2) × (A.Node → F2) × (β → F2) => (r.1.1, r.2.2 b)).post
        fun v => (codeword (fun a => unit (.inr ⟨b, a⟩ : A.Node ⊕ Σ b, (B b).Node)) v.1, v.2)
    refine ((A.efficient.share ((Ands.affine fun r : ((P × (K → F2)) × F2) × (A.Node → F2) × (β → F2) =>
      (codeword (fun a => unit (.inl a : A.Node ⊕ Σ b, (B b).Node)) r.2.1, (0 : α → F2))).add rest)).mono
      (by rw [← Finset.mul_sum]; omega)).congr fun q => Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, codeword_smul, smul_add, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rfl
    · simp only [Prod.snd_add, Prod.snd_sum, zero_add, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rfl
  telescopes x V _ _ mask := by
    have first := A.telescopes x V fun n => mask (.inl (n.map id fun b => ⟨b, (B b).start⟩))
    have second (b) := (B b).telescopes x V fun n => mask (n.map (fun n => .inr ⟨b, n⟩) id)
    simp only [Sum.map_inl, Sum.map_inr, id] at first second
    simp only [codeword_add, codeword_codeword, codeword_unit, Sum.elim_inl, Sum.elim_inr, first, second]
    rw [codeword_plus, add_assoc, add_add_cancel_left]

theorem Program.graph {F : P × (K → F2) → α → F2} (h : Program F s c) : Nonempty (Graph F s c) := by
  induction h with
  | node target literal => exact ⟨.node target literal⟩
  | bind _ _ cost ih ih' => exact ⟨ih.some.bind (fun b => (ih' b).some) cost⟩
  | mono _ hs hc ih =>
    obtain ⟨G⟩ := ih
    exact ⟨{ G with
      card_le := G.card_le.trans hs, sparse := fun x => (G.sparse x).mono hc, efficient := G.efficient.mono (by omega) }⟩

/-- The output of a cheap program is sparse. -/
theorem Graph.sparse_output {F : P × (K → F2) → α → F2} (G : Graph F s c) (x : P × (K → F2)) : Sparse (c * 2) (F x) := by
  have each (n : G.Node ⊕ α) : Sparse 1 (n.elim 0 unit) := by
    cases n
    exacts [.zero _, sparse_unit _]
  have := G.telescopes x _ (Sum.elim 0 unit)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add, codeword_units] at this
  exact ((G.sparse x).combination fun a => SumOf.sum_univ fun e => (each _).smul _).congr this

end OneHardCode.Planting
