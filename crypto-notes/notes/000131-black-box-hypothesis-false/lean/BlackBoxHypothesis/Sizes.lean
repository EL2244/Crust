import BlackBoxHypothesis.Circuits

/-! # Polynomial bounds on the sizes of circuits and of their descriptions -/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography

/-- A small circuit has a short description. -/
theorem exists_codeLength_le : ∃ c, ∀ C : BoolCircuit, codeLength C ≤ poly c C.size := by
  let shape (C : BoolCircuit) : Tree := enc (C.1, C.2.1)
  have inputs : PTime shape fun C => C.1 := PTree.self.fst
  have gates : PTime shape fun C => C.2.1 := PTree.self.snd
  have short : PSize shape fun C => (C.1, C.2.1, C.2.2) := inputs.size.pair (gates.size.pair (Bounded.psize (by ptime) _))
  have size : PTime (fun C : BoolCircuit => enc C.size) fun C => C.size := PTree.self
  obtain ⟨c, -, le⟩ := (PBound.pull_of_size short id (PSize.pair
    (size.pbound.of_le (m := fun C => C.1) fun C => by simp only [BoolCircuit.size]; omega).size_enc_nat
    (size.pbound.of_le (m := fun C => C.2.1) fun C => by simp only [BoolCircuit.size]; omega).size_enc_nat)).exists_le_poly 0
  exact ⟨c, fun C => (codeLength_eq C).trans_le (le C)⟩

/-- The same in the library's terms: `SmallIf enc P` says that whatever satisfies `P s` has a code of length `poly(s)`. -/
theorem smallIf_size_le : SmallIf enc fun (s : ℕ) (C : BoolCircuit) => C.size ≤ s :=
  let ⟨c, short⟩ := exists_codeLength_le
  ⟨poly c, by ptime, fun s C (small : C.size ≤ s) => (codeLength_eq C).ge.trans ((short C).trans (by unfold poly; gcongr))⟩

/-- A function that can be evaluated in polynomial time from a short description has a small circuit. -/
theorem exists_size_bound {X : Type} [Coded X] {P : ℕ → X → Prop} (short : SmallIf enc P) {N : X → ℕ}
    (g : ∀ x, Str (N x) → F2) (inputs : PTime enc N) (eval : PTime (ext enc fun x => Str (N x)) fun p => g p.1 p.2) :
    ∃ c, ∀ s x, P s x → BoolFun.HasSize ⟨N x, g x⟩ (poly c s) := by
  obtain ⟨gates, few, circ⟩ := PTime.hasCirc (Y := fun _ => F2) (f := g) eval (by ptime) (.const F2)
  obtain ⟨length, polynomial, length_le⟩ := short
  have size : PBound (fun p : {p : ℕ × X // P p.1 p.2} => enc p.1.1) fun p => N p.1.2 + gates p.1.2 + 1 :=
    ((inputs.pbound.add few).add (.const 1)).pull_of_size (fun p : {p : ℕ × X // P p.1 p.2} => p.1.2)
      ((polynomial.pull (fun p : {p : ℕ × X // P p.1 p.2} => p.1.1) .self).of_le fun p => length_le _ _ p.2)
  obtain ⟨c, -, le⟩ := size.exists_le_poly 0
  exact ⟨c, fun s x hx => BoolFun.hasSize_iff.2 ⟨_, circ x, le ⟨(s, x), hx⟩⟩⟩

/-! ## Padding a description -/

/-- The length of a table. -/
private theorem size_enc_table {ι β : Type} [Fintype ι] [Coded ι] [Coded β] (f : ι → β) :
    (enc f).size = ∑ i, ((enc i).size + (enc (f i)).size + 2) + 1 := by
  refine (size_enc_list ((allOf ι).map fun i => (⟨i, f i⟩ : Σ _, β))).trans ?_
  rw [List.map_map, allOf_eq, sum_map_sorted]
  rfl

private theorem odd_size (x : Tree) : ∃ u, x.size = 2 * u + 1 := by
  induction x with
  | nil => exact ⟨0, rfl⟩
  | node l r hl hr =>
    obtain ⟨u, hu⟩ := hl
    obtain ⟨v, hv⟩ := hr
    exact ⟨u + v + 1, by simp only [Tree.size]; omega⟩

/-- The circuit with `t` idle gates at its end. The first `k` of them read the constant 1, whose code is longer than that of 0. -/
private def BoolCircuit.idle (C : BoolCircuit) (t k : ℕ) : BoolCircuit :=
  let wire : Fin C.1 ⊕ F2 ⊕ Fin C.2.1 → Fin C.1 ⊕ F2 ⊕ Fin (C.2.1 + t) := Sum.map id (Sum.map id (Fin.castAdd t))
  ⟨C.1, C.2.1 + t, Fin.append C.2.2.op 0, Fin.append (wire ∘ C.2.2.left) fun i => .inr (.inl (if i.val < k then 1 else 0)),
    Fin.append (wire ∘ C.2.2.right) fun _ => .inr (.inl 0), wire ∘ C.2.2.out⟩

private theorem BoolCircuit.fn_idle (C : BoolCircuit) (t k : ℕ) : (C.idle t k).fn = C.fn := by
  obtain ⟨n, g, C⟩ := C
  have value (x : Fin n → F2) : (BoolCircuit.idle ⟨n, g, C⟩ t k).2.2.value x = Fin.append (C.value x) 0 := by
    refine Gates.value_unique _ _ fun j => ?_
    induction j using Fin.addCases with
    | left j =>
      have read (v : Fin n ⊕ F2 ⊕ Fin g) : Gates.read x (Fin.append (C.value x) (0 : Fin t → F2)) (j.castAdd t)
          (v.map id (Sum.map id (Fin.castAdd t))) = Gates.read x (C.value x) j v := by
        rcases v with i | c | j'
        exacts [rfl, rfl, by simp only [Gates.read, Sum.map_inr, Sum.elim_inr, Fin.append_left]; rfl]
      simp only [BoolCircuit.idle, Fin.append_left, Function.comp_apply, read]
      exact C.value_eq x j
    | right j => simp [BoolCircuit.idle]
  refine congrArg (BoolFun.mk n) (funext fun x : Fin n → F2 => ?_)
  change Sum.elim x (Sum.elim id ((BoolCircuit.idle ⟨n, g, C⟩ t k).2.2.value x))
    ((C.out ()).map id (Sum.map id (Fin.castAdd t))) = Sum.elim x (Sum.elim id (C.value x)) (C.out ())
  rw [value]
  rcases C.out () with i | c | j
  exacts [rfl, rfl, Fin.append_left (C.value x) 0 j]

private theorem BoolCircuit.codeLength_idle : ∃ c, ∀ (C : BoolCircuit) (t k : ℕ), k ≤ t →
    codeLength (C.idle t k) = codeLength C + ∑ i ∈ Finset.range t, (6 * (C.2.1 + i) + c) + 2 * k := by
  refine ⟨(enc (0 : F2 → F2 → F2)).size + 25, fun ⟨n, g, C⟩ t k le => ?_⟩
  have parts {s : ℕ} (G : Gates (Fin n) Unit s) : codeLength (⟨n, s, G⟩ : BoolCircuit) = (enc n).size + ((enc s).size +
      ((enc G.op).size + ((enc G.left).size + ((enc G.right).size + (enc G.out).size + 1) + 1) + 1) + 1) + 1 := codeLength_eq _
  have wire (v : Fin n ⊕ F2 ⊕ Fin g) : (enc (v.map id (Sum.map id (Fin.castAdd t)))).size = (enc v).size := by
    rcases v with i | c | j <;> rfl
  have index {s : ℕ} (i : Fin s) : (enc i).size = 2 * i + 1 := size_enc_nat _
  have const (i : Fin t) : (enc (.inr (.inl (if i.val < k then 1 else 0)) : Fin n ⊕ F2 ⊕ Fin (g + t))).size =
      7 + if i.val < k then 2 else 0 := by split_ifs <;> rfl
  have zero : (enc (.inr (.inl 0) : Fin n ⊕ F2 ⊕ Fin (g + t))).size = 7 := rfl
  have count : ∑ i : Fin t, (if i.val < k then 2 else 0) = 2 * k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 2 else 0), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [show (Finset.range t).filter (· < k) = Finset.range k by ext; simp; omega, Finset.card_range]
  rw [BoolCircuit.idle, parts, parts, ← Fin.sum_univ_eq_sum_range (fun i => 6 * (g + i) + _), ← count]
  simp only [size_enc_table, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply, wire, index, const, zero,
    size_enc_nat, Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Pi.zero_apply, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Descriptions can be padded: all functions with `n` inputs and circuits of size `s` have descriptions of one common length, which
is easy to compute. -/
theorem exists_common_codeLength : ∃ length : ℕ × ℕ → ℕ, PolyTime length ∧
    ∀ (h : BoolFun) (s : ℕ), h.HasSize s → ∃ C : BoolCircuit, C.fn = h ∧ codeLength C = length (h.inputs, s) := by
  obtain ⟨c, short⟩ := exists_codeLength_le
  obtain ⟨d, idle⟩ := BoolCircuit.codeLength_idle
  refine ⟨fun p => 2 * poly c p.2 + 1 + ∑ i ∈ Finset.range (poly c p.2), (6 * (p.2 - p.1 - 1 + i) + d),
    PTime.polyTime (by ptime), fun h s small => ?_⟩
  obtain ⟨C, rfl, rfl⟩ := BoolCircuit.exists_of_hasSize small
  obtain ⟨u, odd⟩ := odd_size (enc C)
  have short := short C
  have gates : C.size - C.fn.inputs - 1 = C.2.1 := by simp only [BoolCircuit.size, BoolCircuit.fn]; omega
  refine ⟨C.idle (poly c C.size) (poly c C.size - u), C.fn_idle .., ?_⟩
  rw [codeLength_eq, odd] at short
  rw [idle _ _ _ (Nat.sub_le ..), codeLength_eq, odd]
  simp only [gates]
  omega

theorem BoolCircuit.size_le_codeLength (C : BoolCircuit) : C.size ≤ codeLength C := by
  have : codeLength C = (enc C.1).size + ((enc C.2.1).size + (enc C.2.2).size + 1) + 1 := codeLength_eq C
  simp only [size_enc_nat] at this
  unfold BoolCircuit.size
  omega

end BlackBoxHypothesis
