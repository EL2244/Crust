import OneWayActions.Sanity.Circuits
import OneWayActions.LinearGroups.Sizes
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# An action that a machine inverts is not one-way

Machines write a group element by its code, and circuits by its bits. For permutations and for matrices the bits can be
computed from the code, so an efficient inverter gives a small circuit. A finite group has few generators, which a circuit
can have wired in. So no transporter algorithm for a one-way action covers the whole group.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter

variable {O : Oracle} {G : ℕ → Type} [∀ n, Coded (G n)] [∀ n, Bits (G n)]

/-! ## From codes to bits -/

variable (G) in
/-- A machine turns the code of an element into a string that contains all of its bits, at fixed places. -/
def Printable : Prop :=
  ∃ (k : ℕ → ℕ) (print : ∀ n, G n → Str (k n)) (place : ∀ n, Idx (G n) → Fin (k n)),
    Efficient print ∧ ∀ n g i, print n g (place n i) = bit i g

/-- It is enough to compute a table of the bits. -/
theorem printable_of_table {I : ℕ → Type} [∀ n, Coded (I n)] [∀ n, Fintype (I n)] (listed : Listed enc I)
    (table : ∀ n, G n → I n → F2) (computed : PTime (ext (ext enc G) fun p => I p.1) fun p => table p.1.1 p.1.2 p.2)
    (place : ∀ n, Idx (G n) → I n) (right : ∀ n g i, table n g (place n i) = bit i g) : Printable G := by
  obtain ⟨φ, -, numbering⟩ := listed.exists_equivFin
  refine ⟨_, fun n g j => table n g ((φ n).symm j), fun n i => φ n (place n i), efficient_iff.2 ?_, by simpa using right⟩
  refine .lam numbering.listed.weaken (computed.pull
    (fun p : Σ p : Σ n, G n, Fin (Fintype.card (I p.1)) => ⟨p.1, (φ p.1.1).symm p.2⟩) (ptree_ext.node ?_))
  exact numbering.weaken.unlam

theorem printable_perm : Printable fun n => Equiv.Perm (Fin n) := by
  refine printable_of_table (I := fun n => Fin n × Fin (Nat.clog 2 n)) (by ptime)
    (fun _ σ p => if (σ p.1).val.testBit p.2 then 1 else 0) ?_ (fun _ i => (i.1, i.2)) fun n σ i => ?_
  · have value := PTime.app (e := ext (ext enc fun n => Equiv.Perm (Fin n)) fun p => Fin p.1 × Fin (Nat.clog 2 p.1))
      (fun p => ⇑p.1.2) (fun p => p.2.1) PTime.var.equivCoe.weaken PTime.var.fst
    exact (PTime.cond (value.finVal.testBit PTime.var.snd.finVal) (.const 1) (.const 0)).congr fun _ =>
      (Bool.cond_eq_ite ..).symm
  · change _ = (((σ i.1).val / 2 ^ i.2.val : ℕ) : F2)
    rw [Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one ((σ i.1).val / 2 ^ i.2.val) with h | h <;> simp [h]

theorem printable_generalLinear {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] : Printable fun n => GL (Fin n) F := by
  have := Fintype.ofFinite (Idx F)
  let number := Fintype.equivFin (Idx F)
  refine printable_of_table (I := fun n => Fin n × Fin n × Fin (Fintype.card (Idx F))) (by ptime)
    (fun _ g p => bit (number.symm p.2.2) (g.val p.1 p.2.1)) ?_ (fun _ i => (i.1, i.2.1, number i.2.2)) fun n g i => ?_
  · let e := ext (ext enc fun n => GL (Fin n) F) fun p => Fin p.1 × Fin p.1 × Fin (Fintype.card (Idx F))
    have rows : PTime (ext enc fun n => GL (Fin n) F) (β := fun p => Fin p.1 → Fin p.1 → F) fun p i j => p.2.val i j :=
      PTree.self.snd
    have entry := PTime.app (e := e) _ (fun p => p.2.2.1) (PTime.app _ (fun p => p.2.1) rows.weaken PTime.var.fst)
      PTime.var.snd.fst
    exact PTime.app (fun _ (q : F × Fin (Fintype.card (Idx F))) => bit (number.symm q.2) q.1) _ (.const _)
      (entry.pair PTime.var.snd.snd)
  · simp only [Equiv.symm_apply_apply]
    rfl

/-! ## Inverters -/

variable [∀ n, Group (G n)] [∀ n, Finite (G n)] {A : ∀ n, Action (G n)}

/-- Let a machine invert the action at the parameter `n a`, given some advice `a`. Then the action is not one-way against
circuits of a size polynomial in the advice. -/
theorem Action.not_oneWay_of_advice (printable : Printable G) (length : PolyTime fun n => (A n).length) {α : Type} [Coded α]
    {n : α → ℕ} (parameter : PolyTime n) {invert : ∀ a, Str (A (n a)).length × Str (A (n a)).length → G (n a)}
    (efficient : O.Efficient invert) :
    ∃ c : ℕ, ∀ a, (∀ x g, (A (n a)).act (invert a (x, (A (n a)).act g x)) x = (A (n a)).act g x) →
      ∀ S > (codeLength a + 1 : ℝ) ^ c, ¬(A (n a)).OneWay O S := by
  obtain ⟨k, print, place, prints, right⟩ := printable
  replace parameter := parameter.ptime
  replace length := length.ptime.pull n parameter
  have found := efficient.call (e := ext enc fun a => Str ((A (n a)).length + (A (n a)).length)) (n := fun p => p.1)
    (x := fun p => (left p.2, Complexity.right p.2)) ptree_ext (PTime.oTime (by ptime))
  have printed : O.Efficient fun a (z : Str ((A (n a)).length + (A (n a)).length)) =>
      print (n a) (invert a (left z, Complexity.right z)) :=
    Oracle.efficient_iff.2 (found.apply (fun p g => print (n p.1) g) (prints.call parameter.weaken.weaken .var))
  obtain ⟨c, circuits⟩ := printed.hasCircuit (length.addNat length).polyTime
  refine ⟨c, fun a inverts S large hard => ?_⟩
  obtain ⟨C, small, computes⟩ := circuits a S large.le
  let l := (A (n a)).length
  let source (j : Idx (Str (l + l))) : Idx (Str l × Str l) := Fin.addCases (fun i => .inl ⟨i, ()⟩) (fun i => .inr ⟨i, ()⟩) j.1
  have wiring (p : Str l × Str l) : (fun j => bitsOf p (source j)) = bitsOf (Fin.append p.1 p.2) := by
    funext ⟨j, _⟩
    change _ = decide (Fin.append p.1 p.2 j = 1)
    induction j using Fin.addCases with
    | left i => simp only [source, Fin.append_left, Fin.addCases_left]; rfl
    | right i => simp only [source, Fin.append_right, Fin.addCases_right]; rfl
  have rarely := hard.1 _ ((MapInSize.rename small source).reindex fun i => ⟨place _ i, ()⟩)
  have one : 1 < S := (one_le_pow₀ (by simp)).trans_lt large
  rw [Law.pr_eq_one_iff.2, le_div_iff₀ (by linarith)] at rarely
  · linarith
  intro p mem
  obtain ⟨x, -, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨g, rfl⟩ := mem_support_law.1 mem
  refine ⟨invert a (x, (A (n a)).act g x), funext fun i => ?_, inverts x g⟩
  refine (congrArg (C · _) (wiring _)).trans ((congrFun (computes _) _).trans ?_)
  rw [left_append, right_append]
  exact congrArg (fun b => decide (b = 1)) (right _ _ i)

/-- **An action of the symmetric groups that a machine inverts is not one-way.** -/
theorem Action.not_oneWay_of_inverter {A : ∀ n, Action (Equiv.Perm (Fin n))} (length : PolyTime fun n => (A n).length)
    {invert : ∀ n, Str (A n).length × Str (A n).length → Equiv.Perm (Fin n)} (efficient : O.Efficient invert)
    (inverts : ∀ n x g, (A n).act (invert n (x, (A n).act g x)) x = (A n).act g x) :
    ∃ c : ℕ, ∀ n, ∀ S > (codeLength n + 1 : ℝ) ^ c, ¬(A n).OneWay O S :=
  (not_oneWay_of_advice printable_perm length (n := id) PTime.self.polyTime efficient).imp fun _ h n => h n (inverts n)

/-! ## Transporter algorithms -/

/-- Each new generator at least doubles the subgroup, so a finite group has logarithmically many. -/
theorem exists_few_generators (H : Type) [Group H] [Finite H] :
    ∃ l : List H, 2 ^ l.length ≤ Nat.card H ∧ Subgroup.closure {g | g ∈ l} = ⊤ := by
  let size (l : List H) := Nat.card (Subgroup.closure {g | g ∈ l})
  have bounded (l : List H) : size l ≤ Nat.card H := Subgroup.card_le_card_group _
  have grow (k : ℕ) : ∃ l : List H, 2 ^ l.length ≤ size l ∧ (l.length = k ∨ Subgroup.closure {g | g ∈ l} = ⊤) := by
    induction k with
    | zero => exact ⟨[], Nat.card_pos, .inl rfl⟩
    | succ k ih =>
      obtain ⟨l, large, long⟩ := ih
      by_cases whole : Subgroup.closure {g | g ∈ l} = ⊤
      · exact ⟨l, large, .inr whole⟩
      obtain ⟨g, -, new⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 whole)
      have le : Subgroup.closure {h | h ∈ l} ≤ Subgroup.closure {h | h ∈ g :: l} :=
        Subgroup.closure_mono fun _ => List.mem_cons_of_mem g
      have ne : size l ≠ size (g :: l) := fun same =>
        new (Subgroup.eq_of_le_of_card_ge le same.ge ▸ Subgroup.subset_closure List.mem_cons_self)
      obtain ⟨t, times⟩ : size l ∣ size (g :: l) := Subgroup.card_dvd_of_le le
      have pos : 0 < size (g :: l) := Nat.card_pos
      have two : 2 ≤ t := by
        rcases t with _ | _ | t
        · omega
        · omega
        · omega
      refine ⟨g :: l, ?_, .inl (congrArg (· + 1) (long.resolve_right whole))⟩
      rw [List.length_cons, pow_succ, times]
      exact Nat.mul_le_mul large two
  obtain ⟨l, large, long | whole⟩ := grow (Nat.card H)
  · exact absurd (large.trans (bounded l)) (long ▸ Nat.lt_two_pow_self.not_ge)
  · exact ⟨l, large.trans (bounded l), whole⟩

/-- **A transporter algorithm for the whole group leaves the action easy.** -/
theorem Action.InvertsWithin.not_oneWay {C : ∀ n, Subgroup (G n) → Prop} (inverts : Action.InvertsWithin O A C)
    (whole : ∀ n, C n ⊤) (printable : Printable G) (short : HasShortElements G) (one : PolyTime fun n => (1 : G n))
    (length : PolyTime fun n => (A n).length) : ∃ c : ℕ, ∀ n : ℕ, ∀ S > (n ^ c + c : ℝ), ¬(A n).OneWay O S := by
  obtain ⟨find, efficient, right⟩ := inverts
  have parameter : PTime enc fun a : Σ n, List (G n) => a.1 := PTree.self.fst
  have generators : PTime enc fun a : Σ n, List (G n) => a.2 := PTree.self.snd
  have found := efficient.call (e := ext enc fun a : Σ n, List (G n) => Str (A a.1).length × Str (A a.1).length)
    (n := fun p => p.1.1) (x := fun p => (p.2.1, p.2.2, p.1.2)) parameter.weaken
    (PTime.var.fst.pair (PTime.var.snd.pair generators.weaken)).oTime
  have element : O.Efficient fun (a : Σ n, List (G n)) (p : Str (A a.1).length × Str (A a.1).length) =>
      (find a.1 (p.1, p.2, a.2)).getD 1 := Oracle.efficient_iff.2
    (found.apply (fun _ h => h.getD 1) (PTime.var.optionGetD (one.ptime.pull _ parameter).weaken.weaken))
  obtain ⟨c, easy⟩ := not_oneWay_of_advice (A := A) printable length parameter.polyTime element
  choose l few generate using fun n => exists_few_generators (G n)
  have count (n : ℕ) : (l n).length ≤ len (G n) := by
    have := short.faithful n
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 ((few n).trans ?_)
    exact (Nat.card_le_card_of_injective _ (bitsOf_injective (X := G n))).trans_eq (by rw [Nat.card_fun, len]; simp)
  have small : PSize enc l := short.code.psize_list ((pbound_of_polyBounded short.bits).of_le count)
  obtain ⟨d, le⟩ := polyBounded_of_pbound (((PBound.size.add small).add (.const 2)).pow c)
  refine ⟨d, fun n S large => easy ⟨n, l n⟩ (fun x g => ?_) S (lt_of_le_of_lt ?_ large)⟩
  · have correct := right n x ((A n).act g x) (l n) ⊤ (generate n).symm (whole n)
    dsimp only
    cases h : find n (x, (A n).act g x, l n) with
    | none => rw [h] at correct; exact absurd rfl (correct g trivial)
    | some h' => rw [h] at correct; exact correct.2
  · rw [codeLength_eq]
    exact_mod_cast le n

/-- So the transporter algorithm of Theorem 6.1(b) could not cover all the subgroups of `GLₙ(F)`. -/
theorem Action.InvertsWithin.not_oneWay_generalLinear {F : Type} [Field F] [Fintype F] [Coded F] [Bits F]
    (faithful : (bitsOf : F → _).Injective) {A : ∀ n, Action (GL (Fin n) F)}
    (inverts : Action.InvertsWithin O A fun _ _ => True) (length : PolyTime fun n => (A n).length) :
    ∃ c : ℕ, ∀ n : ℕ, ∀ S > (n ^ c + c : ℝ), ¬(A n).OneWay O S := by
  have one : PTime enc fun n => (1 : Matrix (Fin n) (Fin n) F) := by ptime
  exact inverts.not_oneWay (fun _ => trivial) printable_generalLinear (LinearGroups.short_generalLinear faithful)
    (PTime.polyTime one) length

end OneWayActions
