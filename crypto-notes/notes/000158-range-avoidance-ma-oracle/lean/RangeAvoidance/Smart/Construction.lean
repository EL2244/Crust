import RangeAvoidance.Smart.Stable

/-!
# Writing truth tables into an oracle

At any moment the oracle is fixed except on the strings that begin with one prefix. To deal with a procedure, colour
these strings by their next `b` bits and pin down its truth table while one colour is still free. Write the table on half
of that colour, and leave the other half free. The prefix has grown by `b + 1` bits.

The paper keeps a set of free strings of each length. With a single prefix there is nothing to count but its length.
-/

noncomputable section

namespace RangeAvoidance.Smart

/-- An oracle whose values are final except on the strings that begin with `free`. -/
structure Partial : Type where
  free : List Bool
  value : List Bool → Bool

namespace Partial

/-- The ways of completing it. -/
def completions (P : Partial) : Set (List Bool → Bool) := {A | ∀ s, ¬P.free <+: s → A s = P.value s}

/-- `P'` has the final values of `P`, and its prefix is longer by at most `k`. -/
structure Extends (P' P : Partial) (k : ℕ) : Prop where
  free : P.free <+: P'.free
  value : P'.value ∈ P.completions
  length : P'.free.length ≤ P.free.length + k

variable {P P' P'' : Partial} {k k' : ℕ}

theorem Extends.refl : P.Extends P k := ⟨List.prefix_rfl, fun _ _ => rfl, Nat.le_add_right _ _⟩

theorem Extends.subset (h : P'.Extends P k) : P'.completions ⊆ P.completions :=
  fun _ mem s fixed => (mem s fun free => fixed (h.free.trans free)).trans (h.value s fixed)

theorem Extends.trans (h : P'.Extends P k) (h' : P''.Extends P' k') : P''.Extends P (k + k') :=
  ⟨h.free.trans h'.free, h.subset h'.value, by have := h.length; have := h'.length; omega⟩

/-- A chain of extensions has a common completion. -/
theorem exists_limit {P : ℕ → Partial} {k : ℕ → ℕ} (step : ∀ m, (P (m + 1)).Extends (P m) (k m)) :
    ∃ A, ∀ m, A ∈ (P m).completions := by
  classical
  have later {m n : ℕ} (le : m ≤ n) : (P n).completions ⊆ (P m).completions := by
    induction le with
    | refl => exact subset_rfl
    | step _ ih => exact (step _).subset.trans ih
  refine ⟨fun s => if h : ∃ n, ¬(P n).free <+: s then (P h.choose).value s else false, fun m s fixed => ?_⟩
  have h : ∃ n, ¬(P n).free <+: s := ⟨m, fixed⟩
  exact (dite_eq_left h).trans ((later (le_max_left h.choose m) (fun _ _ => rfl) s h.choose_spec).symm.trans
    (later (le_max_right h.choose m) (fun _ _ => rfl) s fixed))

end Partial

variable {m b n : ℕ}

/-- If the procedure is smart on `A`, then its truth table stands in `A` after a prefix of at most `l` bits. -/
def Stored (Out : (List Bool → Bool) → ((Fin m → Bool) → Bool) → Prop) (A : List Bool → Bool) (l : ℕ) : Prop :=
  ∀ z, Out A z → ∃ u : List Bool, u.length ≤ l ∧ ∀ x, A (u ++ List.ofFn x) = z x

theorem Stored.mono {Out : (List Bool → Bool) → ((Fin m → Bool) → Bool) → Prop} {A : List Bool → Bool} {l l' : ℕ}
    (h : Stored Out A l) (le : l ≤ l') : Stored Out A l' := fun z out => (h z out).imp fun _ h => ⟨h.1.trans le, h.2⟩

/-- Dealing with one procedure. -/
theorem Stable.store {Out : (List Bool → Bool) → ((Fin m → Bool) → Bool) → Prop} (h : Stable n Out) (many : n < 2 ^ b)
    (P : Partial) : ∃ P' : Partial, P'.Extends P (b + 1) ∧ ∀ A ∈ P'.completions, Stored Out A P'.free.length := by
  let after (k : ℕ) (u s : List Bool) (i : Fin k) : Bool := s.getD (u.length + i) false
  have reads {k : ℕ} (u : List Bool) (x : Fin k → Bool) {s : List Bool} (begins : u ++ List.ofFn x <+: s) : after k u s = x := by
    obtain ⟨t, rfl⟩ := begins
    funext i
    simp [after, List.getElem?_append_right, List.getElem?_append_left]
  obtain ⟨G, mem, c, z, forced⟩ := h.force (𝒢 := P.completions) (after b P.free) (by simpa using many) ⟨P.value, fun _ _ => rfl⟩
  let half (side : Bool) := P.free ++ List.ofFn c ++ [side]
  have length (side : Bool) : (half side).length = P.free.length + (b + 1) := by simp [half]
  have inside (side : Bool) : P.free <+: half side := (List.prefix_append _ _).trans (List.prefix_append _ _)
  have coloured {side : Bool} {s : List Bool} (begins : half side <+: s) : after b P.free s = c :=
    reads _ _ ((List.prefix_append _ _).trans begins)
  let P' : Partial := ⟨half true, fun s => if half false <+: s then z (after m (half false) s) else G s⟩
  have extension : P'.Extends P (b + 1) :=
    ⟨inside true, fun s fixed => (ite_eq_right fun begins => fixed ((inside false).trans begins)).trans (mem s fixed), (length true).le⟩
  refine ⟨P', extension, fun A hA z' out => ⟨half false, ((length false).trans (length true).symm).le, fun x => ?_⟩⟩
  obtain rfl := forced A (extension.subset hA)
    (fun s ne => (hA s (ne ∘ coloured)).trans (ite_eq_right (ne ∘ coloured))) z' out
  rw [hA _ (by simp [P', half])]
  exact (ite_eq_left (List.prefix_append _ _)).trans (congrArg z' (reads _ _ List.prefix_rfl))

/-- Dealing with a finite set of procedures. Those that are not stable enough are skipped. -/
theorem store_all {I : Type} (Out : I → (List Bool → Bool) → ((Fin m → Bool) → Bool) → Prop) (b : ℕ) (s : Finset I)
    (P : Partial) : ∃ P' : Partial, P'.Extends P (s.card * (b + 1)) ∧
      ∀ i ∈ s, (∃ n < 2 ^ b, Stable n (Out i)) → ∀ A ∈ P'.completions, Stored (Out i) A P'.free.length := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨P, .refl, by simp⟩
  | insert i s new ih =>
    obtain ⟨P', extension, stored⟩ := ih
    obtain ⟨P'', extension', stored'⟩ : ∃ P'' : Partial, P''.Extends P' (b + 1) ∧
        ((∃ n < 2 ^ b, Stable n (Out i)) → ∀ A ∈ P''.completions, Stored (Out i) A P''.free.length) := by
      by_cases stable : ∃ n < 2 ^ b, Stable n (Out i)
      · obtain ⟨n, many, stable⟩ := stable
        exact (stable.store many P').imp fun _ h => ⟨h.1, fun _ => h.2⟩
      · exact ⟨P', .refl, fun h => (stable h).elim⟩
    rw [Finset.card_insert_of_notMem new, Nat.add_one_mul]
    exact ⟨P'', extension.trans extension', fun k hk => (Finset.mem_insert.1 hk).elim (· ▸ stored')
      fun hk stable A hA => (stored k hk stable A (extension'.subset hA)).mono extension'.free.length_le⟩

/-- **The construction.** The stage `m` deals with the procedures `Out m i`, using `b m` bits for the colour. -/
theorem exists_oracle {I : ℕ → Type} [∀ m, Fintype (I m)] (Out : ∀ m, I m → (List Bool → Bool) → ((Fin m → Bool) → Bool) → Prop)
    (b : ℕ → ℕ) : ∃ A, ∀ m i, (∃ n < 2 ^ b m, Stable n (Out m i)) →
      Stored (Out m i) A (∑ k ∈ Finset.range (m + 1), Fintype.card (I k) * (b k + 1)) := by
  choose next extension stored using fun m => store_all (Out m) (b m) Finset.univ
  let P (m : ℕ) : Partial := Nat.rec ⟨[], fun _ => false⟩ next m
  have length (m : ℕ) : (P m).free.length ≤ ∑ k ∈ Finset.range m, Fintype.card (I k) * (b k + 1) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact (extension m (P m)).length.trans (by rw [Finset.sum_range_succ, Finset.card_univ]; omega)
  obtain ⟨A, mem⟩ := Partial.exists_limit (P := P) fun m => extension m (P m)
  exact ⟨A, fun m i stable => (stored m (P m) i (Finset.mem_univ i) stable A (mem (m + 1))).mono (length (m + 1))⟩

end RangeAvoidance.Smart
