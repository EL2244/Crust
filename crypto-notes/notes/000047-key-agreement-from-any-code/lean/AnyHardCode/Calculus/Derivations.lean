import AnyHardCode.Calculus.Time

/-! # Putting derivations end to end -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {A B C : Line F}

namespace Derivation

theorem premise_done (d : A ⊢ B) {j : ℕ} (h : d.length ≤ j) : (d.round j).premise = B :=
  congrArg Round.premise (d.done j h)

theorem conclusion_done (d : A ⊢ B) {j : ℕ} (h : d.length ≤ j + 1) : (d.round j).conclusion = B :=
  (d.linked j).trans (d.premise_done h)

/-- The derivation with no rounds, between two descriptions of one line. -/
@[efficient] def ofEq (same : A = B) : A ⊢ B := ⟨0, fun _ => .id B, same.symm, fun _ => rfl, fun _ _ => rfl⟩

/-- The derivation with no rounds. -/
@[efficient] def refl (A : Line F) : A ⊢ A := ofEq rfl

/-- The same derivation, with its two ends described in other ways. -/
@[efficient] def cast {A' B' : Line F} (d : A ⊢ B) (source : A = A') (target : B = B') : A' ⊢ B' :=
  ⟨d.length, fun j => d.round j, d.first.trans source, d.linked, fun j h => (d.done j h).trans (congrArg _ target)⟩

/-- Two derivations as a family. -/
@[efficient] def onBool (A B : Bool → Line F) (d : A true ⊢ B true) (d' : A false ⊢ B false) (b : Bool) : A b ⊢ B b :=
  if h : b = true then d.cast (by rw [h]) (by rw [h]) else d'.cast (by simp [h]) (by simp [h])

/-- Two families of derivations as one. -/
@[efficient] def onSum {ι κ : Type} [Coded ι] [Coded κ] {A B : ι ⊕ κ → Line F} (d : ∀ i, A (.inl i) ⊢ B (.inl i))
    (d' : ∀ k, A (.inr k) ⊢ B (.inr k)) (s : ι ⊕ κ) : A s ⊢ B s :=
  match s with
  | .inl i => d i
  | .inr k => d' k

/-- The derivation with one round. -/
@[efficient] def ofRound (R : Round F) (source : R.premise = A) (target : R.conclusion = B) : A ⊢ B where
  length := 1
  round j := if j = 0 then R else .id R.conclusion
  first := source
  linked j := by cases j <;> rfl
  done j h := by rw [ite_eq_right (by omega), target]

/-- One derivation after another. -/
@[efficient] def trans (d : A ⊢ B) (d' : B ⊢ C) : A ⊢ C where
  length := d.length + d'.length
  round j := if j < d.length then d.round j else d'.round (j - d.length)
  first := by
    split_ifs with h
    · exact d.first
    · rw [Nat.zero_sub, d'.first, ← d.premise_done (not_lt.1 h), d.first]
  linked j := by
    split_ifs with h h' h'
    · exact d.linked j
    · rw [d.conclusion_done (not_lt.1 h'), show j + 1 - d.length = 0 by omega, d'.first]
    · omega
    · rw [d'.linked, show j + 1 - d.length = j - d.length + 1 by omega]
  done j h := by rw [ite_eq_right (by omega), d'.done _ (by omega)]

end Derivation

@[inherit_doc] scoped notation:60 d:61 " ≫ " d':min => Derivation.trans d d'

namespace Derivation

/-- The derivations `d 0, …, d (m - 1)` in turn, each padded to `M` rounds. -/
@[efficient] def inTurn (L : ℕ → Line F) (m M : ℕ) (d : ∀ k : Fin m, L k ⊢ L (k + 1)) (pos : 0 < M)
    (short : ∀ k, (d k).length ≤ M) : L 0 ⊢ L m where
  length := m * M
  round j := if h : j / M < m then (d ⟨j / M, h⟩).round (j % M) else .id (L m)
  first := by
    split_ifs with h
    · rw [Nat.zero_mod, (d _).first]
      exact congrArg L (Nat.zero_div M)
    · exact congrArg L (by simpa using h)
  linked j := by
    let R (k i : ℕ) : Round F := if h : k < m then (d ⟨k, h⟩).round i else .id (L m)
    show (R (j / M) (j % M)).conclusion = (R ((j + 1) / M) ((j + 1) % M)).premise
    have := Nat.mod_add_div j M
    rcases (Nat.succ_le_of_lt (Nat.mod_lt j pos)).lt_or_eq with within | last
    · obtain ⟨hk, hi⟩ := (Nat.div_mod_unique (a := j + 1) (d := j / M) (c := j % M + 1) pos).2 ⟨by omega, within⟩
      rw [hk, hi]
      by_cases h : j / M < m <;> simp only [R, h, dite_true, dite_false]
      exacts [(d _).linked _, rfl]
    · obtain ⟨hk, hi⟩ := (Nat.div_mod_unique (a := j + 1) (d := j / M + 1) (c := 0) pos).2
        ⟨by rw [Nat.mul_succ]; omega, pos⟩
      rw [hk, hi]
      by_cases h : j / M < m <;> by_cases h' : j / M + 1 < m <;> simp only [R, h, h', dite_true, dite_false]
      · rw [(d _).conclusion_done ((short _).trans last.ge), (d _).first]
      · exact ((d _).conclusion_done ((short _).trans last.ge)).trans (congrArg L (show j / M + 1 = m by omega))
      · omega
      · rfl
  done j h := dite_eq_right (not_lt.2 ((Nat.le_div_iff_mul_le pos).2 h))

/-- Induction on a number. -/
@[efficient] def iterate (L : ℕ → Line F) (m : ℕ) (d : ∀ k : Fin m, L k ⊢ L (k + 1)) : L 0 ⊢ L m :=
  inTurn L m (Finset.univ.sup (fun k => (d k).length) + 1) d (Nat.succ_pos _) fun k =>
    Nat.le_succ_of_le (Finset.le_sup (f := fun k => (d k).length) (Finset.mem_univ k))

variable {ι : Type} [Coded ι] [DecidableEq ι]

/-- The first `k` members of `T`. -/
@[efficient] def firstOf (T : Finset ι) (k : ℕ) : Finset ι := ((sorted T).take k).toFinset

theorem get_notMem_firstOf (T : Finset ι) (k : Fin (sorted T).length) : (sorted T).get k ∉ firstOf T k := by
  simp [firstOf, List.mem_take_iff_idxOf_lt (List.getElem_mem k.2), (nodup_sorted T).idxOf_getElem]

theorem firstOf_succ (T : Finset ι) (k : Fin (sorted T).length) :
    insert ((sorted T).get k) (firstOf T k) = firstOf T (k + 1) := by
  rw [firstOf, firstOf, ← List.take_append_getElem k.2, List.toFinset_append]
  simp

/-- Induction on a finite set. -/
@[efficient] def induct (L : Finset ι → Line F) (T : Finset ι)
    (d : ∀ (S : Finset ι) (i : T), i.1 ∉ S → (L S ⊢ L (insert i.1 S))) :
    L ∅ ⊢ L T :=
  ofEq (congrArg L (by simp [firstOf])) ≫
  iterate (fun k => L (firstOf T k)) (sorted T).length (fun k =>
    d (firstOf T k) ⟨(sorted T).get k, mem_sorted.1 (List.get_mem ..)⟩ (get_notMem_firstOf T k) ≫
      ofEq (congrArg L (firstOf_succ T k))) ≫
  ofEq (congrArg L (by rw [firstOf, List.take_length, toFinset_sorted]))

/-- An inference that Bob could make by himself. -/
@[efficient] def convert (A B : Line F) (f : A.Data → Law B.Data)
    (holds : ∀ v d, A.Holds v d → ∀ d' ∈ (f d).support, B.Holds v d') : A ⊢ B :=
  ofRound (.convert A B f holds) rfl rfl

end Derivation

/-- Everything follows from the false line. -/
@[efficient] def exFalso (A : Line F) : .clear F ⊢ A :=
  .convert _ _ (fun v : F => A.write v) fun v d h => by
    obtain rfl : d = v := Finset.mem_singleton.1 (Law.support_pure v ▸ h)
    exact fun _ h => h

/-- The true line follows from everything. -/
def toBlank (A : Line F) : A ⊢ .blank F := .convert _ _ (fun _ => (.pure () : Law Unit)) fun _ _ _ _ h => h

efficient toBlank by
  polytime
  exact PTree.const _

end AnyHardCode
