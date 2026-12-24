import Shared.Complexity.Boolean.GateSets

/-! # Counting circuits, and the hierarchy of circuit sizes -/

noncomputable section

namespace Complexity

open Finset

variable {ι κ : Type} [Fintype ι]

/-- **There are few small circuits.** With `N = n + 2 + s` inputs, constants and gates, circuits of `s` gates of two arguments
compute at most `(4 N) ^ (2 s) · N ^ m` maps from `n` bits to `m` bits. -/
theorem exists_finset_mapInSize (ι κ : Type) [Fintype ι] [Fintype κ] (s : ℕ) : ∃ A : Finset ((ι → Bool) → κ → Bool),
    A.card ≤ (4 * (Fintype.card ι + 2 + s)) ^ (2 * s) * (Fintype.card ι + 2 + s) ^ Fintype.card κ ∧
      ∀ F, MapInSize .binary F s → F ∈ A := by
  classical
  -- `W` lists the possible sets of wires after `k` gates.
  have key (k : ℕ) (le : k ≤ s) : ∃ W : Finset (Finset ((ι → Bool) → Bool)), W.card ≤ (4 * (Fintype.card ι + 2 + s)) ^ (2 * k) ∧
      (∀ S ∈ W, S.card ≤ Fintype.card ι + 2 + k) ∧ ∀ C : Circuit ι κ, C.Over .binary →
        ∃ S ∈ W, ∀ w, (∀ j, w = .gate j → j.val < k) → (fun x => C.wire x w) ∈ S := by
    induction k with
    | zero =>
      refine ⟨{univ.image fun (w : ι ⊕ Bool) x => w.elim x id}, by simp,
        fun S hS => mem_singleton.1 hS ▸ card_image_le.trans (by simp), fun C _ => ⟨_, mem_singleton_self _, ?_⟩⟩
      rintro (i | b | j) h
      exacts [mem_image.2 ⟨.inl i, mem_univ _, rfl⟩, mem_image.2 ⟨.inr b, mem_univ _, rfl⟩, absurd (h j rfl) (Nat.not_lt_zero _)]
    | succ k ih =>
      obtain ⟨W, few, small, all⟩ := ih (by omega)
      refine ⟨W.biUnion fun S => ((univ : Finset (Bool → Bool → Bool)) ×ˢ S ×ˢ S).image fun g =>
        insert (fun x => g.1 (g.2.1 x) (g.2.2 x)) S, ?_, fun T hT => ?_, fun C kinds => ?_⟩
      · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => (4 * (Fintype.card ι + 2 + s)) ^ 2) fun S hS =>
          card_image_le.trans ?_).trans ?_)
        · have le : S.card ≤ Fintype.card ι + 2 + s := (small S hS).trans (by omega)
          rw [card_product, card_product, show (univ : Finset (Bool → Bool → Bool)).card = 16 by simp]
          exact (Nat.mul_le_mul_left 16 (Nat.mul_le_mul le le)).trans (le_of_eq (by ring))
        · rw [sum_const, smul_eq_mul, Nat.mul_succ 2, Nat.pow_add]
          exact Nat.mul_le_mul_right _ few
      · obtain ⟨S, hS, hT⟩ := mem_biUnion.1 hT
        obtain ⟨g, -, rfl⟩ := mem_image.1 hT
        exact (card_insert_le _ _).trans (Nat.succ_le_succ (small S hS))
      obtain ⟨S, hS, has⟩ := all C kinds
      obtain ⟨op, a, ha, b, hb, new⟩ : ∃ op : Bool → Bool → Bool, ∃ a ∈ S, ∃ b ∈ S,
          ∀ (h : k < C.size) x, C.value x ⟨k, h⟩ = op (a x) (b x) := by
        have one := has (.const true) nofun
        by_cases h : k < C.size
        · have arg (a) := has (C.arg ⟨k, h⟩ a) fun j e => C.acyclic _ a j e
          rcases (kinds ⟨k, h⟩).cases with ⟨c, e⟩ | ⟨op, a, b, e⟩
          exacts [⟨fun _ _ => c, _, one, _, one, fun _ x => (C.value_eq x _).trans (e _)⟩,
            ⟨op, _, arg a, _, arg b, fun _ x => (C.value_eq x _).trans (e _)⟩]
        · exact ⟨and, _, one, _, one, fun lt => absurd lt h⟩
      refine ⟨_, mem_biUnion.2 ⟨S, hS, mem_image.2 ⟨(op, a, b), by simp [ha, hb], rfl⟩⟩, fun w hw => mem_insert.2 ?_⟩
      refine or_iff_not_imp_left.2 fun ne => has w fun ⟨j, lt⟩ e => lt_of_le_of_ne (Nat.le_of_lt_succ (hw _ e)) ?_
      rintro (rfl : j = k)
      exact ne (e ▸ funext (new lt))
  obtain ⟨W, few, small, all⟩ := key s le_rfl
  refine ⟨W.biUnion fun S => (Fintype.piFinset fun _ : κ => S).image fun out x k => out k x, ?_, ?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => (Fintype.card ι + 2 + s) ^ Fintype.card κ) fun S hS =>
      card_image_le.trans ?_).trans ?_)
    · rw [Fintype.card_piFinset, prod_const]
      exact Nat.pow_le_pow_left (small S hS) _
    · rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ few
  · rintro _ ⟨C, kinds, size, rfl⟩
    obtain ⟨S, hS, has⟩ := all C kinds
    exact mem_biUnion.2 ⟨S, hS, mem_image.2 ⟨fun k x => C.wire x (C.out k),
      Fintype.mem_piFinset.2 fun k => has _ fun j _ => j.2.trans_le size, funext fun x => funext fun k => (C.eval_eq x k).symm⟩⟩

theorem exists_finset_inSize (ι : Type) [Fintype ι] (s : ℕ) : ∃ A : Finset ((ι → Bool) → Bool),
    A.card ≤ (4 * (Fintype.card ι + 2 + s)) ^ (2 * s + 1) ∧ ∀ f, InSize .binary f s → f ∈ A := by
  classical
  obtain ⟨A, few, all⟩ := exists_finset_mapInSize ι Unit s
  exact ⟨A.image fun F x => F x (), card_image_le.trans (few.trans (Nat.mul_le_mul_left _ (by simp only [Fintype.card_unit, Nat.pow_one]; omega))),
    fun f hf => mem_image.2 ⟨_, all _ hf, rfl⟩⟩

/-- **Shannon's counting argument.** -/
theorem exists_not_inSize {s : ℕ} (few : (4 * (Fintype.card ι + 2 + s)) ^ (2 * s + 1) < 2 ^ 2 ^ Fintype.card ι) :
    ∃ f : (ι → Bool) → Bool, ¬InSize .binary f s := by
  classical
  obtain ⟨A, card, all⟩ := exists_finset_inSize ι s
  refine not_forall.1 fun h => (card.trans_lt few).not_ge ?_
  simpa using card_le_card (s := univ) fun f _ => all f (h f)

/-- Some function of `n ≥ 8` bits needs more than `2 ^ n / (2 n)` gates. The sharp bound `2 ^ n / n` would need the count to be
divided by the number of orders of the gates. -/
theorem exists_hard_function (large : 8 ≤ Fintype.card ι) :
    ∃ f : (ι → Bool) → Bool, ¬InSize .binary f (2 ^ Fintype.card ι / (2 * Fintype.card ι)) := by
  refine exists_not_inSize ?_
  generalize Fintype.card ι = n at large
  have growth : (n + 2) * (2 * n) ≤ 2 ^ n := by
    induction n, large using Nat.le_induction with
    | base => decide
    | succ n large ih => rw [Nat.pow_succ]; nlinarith
  have lower := (Nat.le_div_iff_mul_le (by omega)).2 growth
  have upper := Nat.div_mul_le_self (2 ^ n) (2 * n)
  generalize 2 ^ n / (2 * n) = s at lower upper ⊢
  have sixteen := (Nat.mul_le_mul_left s (by omega : 16 ≤ 2 * n)).trans upper
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine (Nat.pow_le_pow_left (by omega : 4 * (m + 1 + 2 + s) ≤ 2 ^ m) _).trans_lt ?_
  rw [← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by omega) (lt_of_lt_of_le (by linarith) upper)

/-- The test whether the input is a given string. -/
theorem inSize_eq (z : ι → Bool) : InSize .binary (fun x => decide (x = z)) (Fintype.card ι) := by
  classical
  have key (S : Finset ι) : InSize .binary (fun x : ι → Bool => decide (∀ i ∈ S, x i = z i)) S.card := by
    induction S using Finset.induction_on with
    | empty => exact (InSize.const true).congr (by simp)
    | insert i S new ih =>
      exact ((InSize.op (fun u v => decide (u = z i) && v) (.input (s := 0) i) ih).mono (by simp [new])).congr
        fun x => Bool.eq_iff_iff.2 (by simp)
  exact (key univ).congr fun x => decide_eq_decide.2 (by simp [funext_iff])

/-- **The size hierarchy.** If some function of `n` bits needs more than `s` gates, then one of them needs more than `s` and at most
`s + n + 1`. Change its truth table one entry at a time. -/
theorem exists_inSize_not_inSize {s : ℕ} (hard : ∃ f : (ι → Bool) → Bool, ¬InSize .binary f s) :
    ∃ f : (ι → Bool) → Bool, InSize .binary f (s + Fintype.card ι + 1) ∧ ¬InSize .binary f s := by
  classical
  by_contra none
  obtain ⟨f, hard⟩ := hard
  have key (S : Finset (ι → Bool)) : InSize .binary (fun x => decide (x ∈ S)) s := by
    induction S using Finset.induction_on with
    | empty => exact (InSize.const false).congr (by simp)
    | insert z S _ ih =>
      exact not_not.1 fun h => none ⟨_, (InSize.op (· || ·) ih (inSize_eq z)).congr fun x => Bool.eq_iff_iff.2 (by simp [or_comm]), h⟩
  exact hard ((key (univ.filter fun x => f x = true)).congr (by simp))

end Complexity
