import Mathlib
import Shared.ProofSystems.Derivation.Basic
import Shared.ProofSystems.ParityResolution.Basic
import Shared.ProofSystems.Resolution.Basic

/-!
# Tests of derivations, resolution and resolution over parities

This file tests `Derivation`, `HeightAtMost`, `Resolution.Refutation` and `ParityResolution.Refutation`. Derivations are not circular
and may reuse lines. Weakening changes neither the size nor the width of resolution, and the semantic rule over parities is within
a factor of four of the rules of Itsykson and Sokolov. Soundness and completeness are proved beside the definitions.
-/

namespace ProofSystems.Sanity.ProofSystemsResolution

/-! ## Derivations -/

/-- A line cannot be its own justification: without axioms nothing is derived. -/
theorem no_lines_without_axioms {Line : Type} {R : List Line → Line → Prop} (h : ∀ l, ¬R [] l) {lines : List Line}
    (hd : Derivation R lines) : lines = [] := by
  induction hd with
  | nil => rfl
  | cons _ hr hs ih =>
    subst ih
    cases List.subset_nil.1 hs
    exact absurd hr (h _)

/-- The number 1 is given, and two numbers may be added. -/
inductive Adds : List ℕ → ℕ → Prop
  | one : Adds [] 1
  | add (a b : ℕ) : Adds [a, b] (a + b)

/-- Lines can be reused: doubling reaches `2 ^ n` in `n + 1` lines, where a tree needs `2 ^ n` leaves. -/
theorem reuse (n : ℕ) : ∃ lines, Derivation Adds lines ∧ 2 ^ n ∈ lines ∧ lines.length = n + 1 := by
  induction n with
  | zero => exact ⟨[1], Derivation.nil.cons .one (by simp), by simp, rfl⟩
  | succ n ih =>
    obtain ⟨lines, hd, hm, hl⟩ := ih
    exact ⟨(2 ^ n + 2 ^ n) :: lines, hd.cons (.add _ _) (by simp [hm]), by simp [pow_succ, mul_two], by simp [hl]⟩

/-- Every step is paid for: no shorter derivation reaches `2 ^ n`. -/
theorem reuse_optimal {lines : List ℕ} (hd : Derivation Adds lines) : ∀ a ∈ lines, 2 * a ≤ 2 ^ lines.length := by
  induction hd with
  | nil => simp
  | @cons old ps l _ hr hs ih =>
    have pos : 0 < 2 ^ old.length := Nat.two_pow_pos _
    rw [List.length_cons, pow_succ]
    refine List.forall_mem_cons.2 ⟨?_, fun a ha => by have := ih a ha; omega⟩
    cases hr with
    | one => omega
    | add a b =>
      have := ih a (hs (by simp))
      have := ih b (hs (by simp))
      omega

section
variable {Line : Type} {R : List Line → Line → Prop} {lines : List Line}

/-- Height 0 means that all the lines are axioms. -/
theorem heightAtMost_zero_iff : HeightAtMost R lines 0 ↔ ∀ l ∈ lines, R [] l := by
  refine ⟨fun ⟨level, h⟩ l hl => ?_, fun h => ⟨fun _ => 0, fun l hl => ⟨le_rfl, [], h l hl, by simp⟩⟩⟩
  obtain ⟨low, ps, hr, hps⟩ := h l hl
  cases ps with
  | nil => exact hr
  | cons p ps => have := (hps p (.head _)).2; omega

/-- A bound on the height excludes circular reasoning: every line has a derivation. -/
theorem derivable_of_heightAtMost {h : ℕ} (H : HeightAtMost R lines h) : ∀ l ∈ lines, Derivable R l := by
  obtain ⟨level, H⟩ := H
  suffices ∀ n, ∀ l ∈ lines, level l < n → Derivable R l from fun l hl => this _ l hl (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro l hl hn
    obtain ⟨-, ps, hr, hps⟩ := H l hl
    exact .infer hr fun p hp => ih p (hps p hp).1 (by have := (hps p hp).2; omega)

end

/-! ## Resolution -/

section
variable {V : Type} [DecidableEq V]

/-- Resolution as in the textbooks: clauses are sets, there is no weakening, and the variable must occur in both premises. -/
inductive PlainResolution (Φ : CNF V) : List (Finset (Literal V)) → Finset (Literal V) → Prop
  | clause {A : Clause V} : A ∈ Φ → PlainResolution Φ [] A.toFinset
  | resolve {A B : Finset (Literal V)} (v : V) : (v, true) ∈ A → (v, false) ∈ B →
      PlainResolution Φ [A, B] (A.erase (v, true) ∪ B.erase (v, false))

private theorem remove_weakening {Φ lines : CNF V} (h : Derivation (Resolution.Infers Φ) lines) :
    ∃ plain, Derivation (PlainResolution Φ) plain ∧ plain.length ≤ lines.length ∧
      (∀ C ∈ lines, ∃ D ∈ plain, D ⊆ List.toFinset C) ∧ ∀ D ∈ plain, ∃ C ∈ lines, D ⊆ List.toFinset C := by
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | @cons old ps C _ hr hs ih =>
    obtain ⟨plain, hd, hlen, down, up⟩ := ih
    have keep (D) (hD : D ∈ plain) (hC : D ⊆ List.toFinset C) : ∃ plain, Derivation (PlainResolution Φ) plain ∧
        plain.length ≤ (C :: old).length ∧ (∀ B ∈ C :: old, ∃ D ∈ plain, D ⊆ List.toFinset B) ∧
        ∀ D ∈ plain, ∃ B ∈ C :: old, D ⊆ List.toFinset B :=
      ⟨plain, hd, Nat.le_succ_of_le hlen, List.forall_mem_cons.2 ⟨⟨D, hD, hC⟩, down⟩,
        fun D hD => (up D hD).imp fun _ h => ⟨.tail _ h.1, h.2⟩⟩
    have add (D qs) (hD : PlainResolution Φ qs D) (hqs : qs ⊆ plain) (hC : D ⊆ List.toFinset C) :
        ∃ plain, Derivation (PlainResolution Φ) plain ∧
        plain.length ≤ (C :: old).length ∧ (∀ B ∈ C :: old, ∃ D ∈ plain, D ⊆ List.toFinset B) ∧
        ∀ D ∈ plain, ∃ B ∈ C :: old, D ⊆ List.toFinset B :=
      ⟨D :: plain, hd.cons hD hqs, Nat.succ_le_succ hlen,
        List.forall_mem_cons.2 ⟨⟨D, .head _, hC⟩, fun B hB => (down B hB).imp fun _ h => ⟨.tail _ h.1, h.2⟩⟩,
        List.forall_mem_cons.2 ⟨⟨C, .head _, hC⟩, fun D hD => (up D hD).imp fun _ h => ⟨.tail _ h.1, h.2⟩⟩⟩
    cases hr with
    | clause hA hAC => exact add _ _ (.clause hA) (by simp) fun l hl => List.mem_toFinset.2 (hAC (List.mem_toFinset.1 hl))
    | weaken hAC =>
      obtain ⟨D, hD, sub⟩ := down _ (hs (.head _))
      exact keep D hD fun l hl => List.mem_toFinset.2 (hAC (List.mem_toFinset.1 (sub hl)))
    | resolve v hA hB =>
      obtain ⟨D, hD, subD⟩ := down _ (hs (.head _))
      obtain ⟨E, hE, subE⟩ := down _ (hs (.tail _ (.head _)))
      have inD (l) (hl : l ∈ D) (ne : l ≠ (v, true)) : l ∈ List.toFinset C :=
        List.mem_toFinset.2 ((List.mem_cons.1 (hA (List.mem_toFinset.1 (subD hl)))).resolve_left ne)
      have inE (l) (hl : l ∈ E) (ne : l ≠ (v, false)) : l ∈ List.toFinset C :=
        List.mem_toFinset.2 ((List.mem_cons.1 (hB (List.mem_toFinset.1 (subE hl)))).resolve_left ne)
      by_cases hvD : (v, true) ∈ D
      · by_cases hvE : (v, false) ∈ E
        · refine add _ _ (.resolve v hvD hvE) (by simp [hD, hE]) fun l hl => ?_
          rcases Finset.mem_union.1 hl with hl | hl
          · exact inD l (Finset.mem_erase.1 hl).2 (Finset.mem_erase.1 hl).1
          · exact inE l (Finset.mem_erase.1 hl).2 (Finset.mem_erase.1 hl).1
        · exact keep E hE fun l hl => inE l hl fun e => hvE (e ▸ hl)
      · exact keep D hD fun l hl => inD l hl fun e => hvD (e ▸ hl)

/-- **Weakening changes neither the size nor the width.** A CNF has a refutation with at most `s` lines of width at most `w`
exactly if it has one in textbook resolution. -/
theorem resolution_iff_plain (Φ : CNF V) (s w : ℕ) :
    (∃ lines, Resolution.Refutation Φ lines ∧ lines.length ≤ s ∧ lines.WidthAtMost w) ↔
      ∃ plain, Derivation (PlainResolution Φ) plain ∧ ∅ ∈ plain ∧ plain.length ≤ s ∧ ∀ D ∈ plain, D.card ≤ w := by
  constructor
  · rintro ⟨lines, ⟨hd, empty⟩, hs, hw⟩
    obtain ⟨plain, hd, hlen, down, up⟩ := remove_weakening hd
    obtain ⟨D, hD, sub⟩ := down _ empty
    obtain rfl : D = ∅ := by simpa using sub
    refine ⟨plain, hd, hD, hlen.trans hs, fun D hD => ?_⟩
    obtain ⟨C, hC, sub⟩ := up D hD
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le C).trans (hw C hC))
  · rintro ⟨plain, hd, empty, hs, hw⟩
    refine ⟨plain.map Finset.toList, ⟨hd.map _ fun ps l hr => ⟨_, ?_, List.Subset.refl _⟩,
      List.mem_map.2 ⟨∅, empty, by simp⟩⟩, by simpa using hs, List.forall_mem_map.2 fun D hD => by simpa using hw D hD⟩
    cases hr with
    | clause hA => exact .clause hA fun l hl => by simpa using hl
    | resolve v hA hB =>
      refine .resolve v (fun l hl => ?_) fun l hl => ?_
      · by_cases e : l = (v, true) <;> simp_all
      · by_cases e : l = (v, false) <;> simp_all

/-- The contradiction `x ∧ ¬x` takes three lines, the two clauses and the empty one. -/
theorem resolution_three_lines :
    IsLeast {s | ∃ lines, Resolution.Refutation [[((), true)], [((), false)]] lines ∧ lines.length = s} 3 := by
  refine ⟨⟨[[], [((), false)], [((), true)]], ⟨.cons (.cons (.cons .nil (.clause (A := [((), true)]) (by simp) (by simp))
    (by simp)) (.clause (A := [((), false)]) (by simp) (by simp)) (by simp))
    (.resolve (A := [((), true)]) (B := [((), false)]) () (by simp) (by simp)) (by simp), by simp⟩, rfl⟩, ?_⟩
  rintro _ ⟨lines, ⟨hd, empty⟩, rfl⟩
  have leaf {C : Clause Unit} (h : Resolution.Infers [[((), true)], [((), false)]] [] C) : ∃ x, C.Holds x := by
    cases h with
    | clause hA hAC =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl
      · exact ⟨fun _ => true, _, hAC (.head _), rfl⟩
      · exact ⟨fun _ => false, _, hAC (.head _), rfl⟩
  by_contra short
  cases hd with
  | nil => simp at empty
  | cons hd hr hs =>
    cases hd with
    | nil =>
      obtain rfl := List.subset_nil.1 hs
      obtain rfl := List.mem_singleton.1 empty
      simpa using leaf hr
    | @cons _ _ B hd hr' hs' =>
      cases hd with
      | cons => simp at short
      | nil =>
        obtain rfl := List.subset_nil.1 hs'
        obtain ⟨x, hx⟩ := leaf hr'
        rcases List.mem_cons.1 empty with rfl | e
        · cases hr with
          | clause hA hAC => simpa using leaf (.clause hA hAC)
          | weaken h => obtain rfl := List.mem_singleton.1 (hs (.head _)); simpa using hx.mono h
          | resolve v h h' =>
            obtain rfl := List.mem_singleton.1 (hs (.head _))
            obtain rfl := List.mem_singleton.1 (hs (.tail _ (.head _)))
            obtain ⟨l, hl, -⟩ := hx
            have := (List.mem_singleton.1 (h hl)).symm.trans (List.mem_singleton.1 (h' hl))
            simp at this
        · obtain rfl := List.mem_singleton.1 e
          simp at hx

end

/-! ## Resolution over parities -/

section
variable {V : Type}

/-- The rules of Itsykson and Sokolov's system Res-Lin: weakening to any consequence of one line, and resolution on a linear
form. The shared definition is their semantic system Sem-Lin. -/
inductive ResLin (Φ : List (LinearClause V)) : List (LinearClause V) → LinearClause V → Prop
  | clause {C} : C ∈ Φ → ResLin Φ [] C
  | weaken {A C : LinearClause V} : (∀ x, A.Holds x → C.Holds x) → ResLin Φ [A] C
  | resolve (f : List V) (A B : LinearClause V) : ResLin Φ [(f, false) :: A, (f, true) :: B] (A ++ B)

private theorem not_holds_sum {C : LinearClause V} {x y z : V → Bool} (hx : ¬C.Holds x) (hy : ¬C.Holds y) (hz : ¬C.Holds z) :
    ¬C.Holds fun v => (x v ^^ y v) ^^ z v := by
  rintro ⟨e, he, h⟩
  have a : parity x e.1 ≠ e.2 := fun h => hx ⟨e, he, h⟩
  have b : parity y e.1 ≠ e.2 := fun h => hy ⟨e, he, h⟩
  have c : parity z e.1 ≠ e.2 := fun h => hz ⟨e, he, h⟩
  rw [parity_xor, parity_xor] at h
  revert a b c h
  cases parity x e.1 <;> cases parity y e.1 <;> cases parity z e.1 <;> cases e.2 <;> simp

/-- An affine space that two others cover lies in one of them, or a linear form splits it between them. -/
private theorem split_cases {A B C : LinearClause V} (h : ∀ x, A.Holds x → B.Holds x → C.Holds x) :
    (∀ x, A.Holds x → C.Holds x) ∨ (∀ x, B.Holds x → C.Holds x) ∨ ∃ f b,
      (∀ x, A.Holds x → LinearClause.Holds ((f, b) :: C) x) ∧ ∀ x, B.Holds x → LinearClause.Holds ((f, !b) :: C) x := by
  by_contra none
  simp only [not_or, not_forall] at none
  obtain ⟨⟨u, ⟨e, he, eu⟩, Cu⟩, ⟨v, Bv, Cv⟩, none⟩ := none
  refine none ⟨e.1, e.2, fun w Aw => ?_, fun w Bw => ?_⟩
  · by_contra fails
    rw [LinearClause.holds_cons, not_or] at fails
    have Bu : ¬B.Holds u := fun b => Cu (h u ⟨e, he, eu⟩ b)
    have Bw : ¬B.Holds w := fun b => fails.2 (h w Aw b)
    have ev : parity v e.1 ≠ e.2 := fun a => Cv (h v ⟨e, he, a⟩ Bv)
    have Cs := not_holds_sum Cu Cv fails.2
    have As : A.Holds fun i => (u i ^^ v i) ^^ w i := ⟨e, he, by
      rw [parity_xor, parity_xor, eu]
      have := fails.1
      revert ev this
      cases parity v e.1 <;> cases parity w e.1 <;> cases e.2 <;> simp⟩
    have := not_holds_sum Bu Bw fun b => Cs (h _ As b)
    exact this (by convert Bv using 2 with i; cases u i <;> cases w i <;> simp)
  · rw [LinearClause.holds_cons]
    by_cases a : parity w e.1 = e.2
    · exact .inr (h w ⟨e, he, a⟩ Bw)
    · exact .inl (Bool.eq_not_iff.2 a)

/-- A derivation in Res-Lin is a derivation with the semantic rule. -/
theorem parity_of_resLin {Φ lines : List (LinearClause V)} (h : Derivation (ResLin Φ) lines) :
    Derivation (ParityResolution.Infers Φ) lines := by
  simpa using h.map (S := ParityResolution.Infers Φ) id fun ps l hr => by
    cases hr with
    | clause h => exact ⟨[], .clause h, by simp⟩
    | @weaken A _ h => exact ⟨[A, A], .implied fun x a _ => h x a, by simp⟩
    | resolve f A B =>
      refine ⟨_, .implied (A := (f, false) :: A) (B := (f, true) :: B) fun x a b => ?_, by simp⟩
      rw [LinearClause.holds_cons] at a b
      rcases a with a | ⟨e, he, a⟩
      · rcases b with b | ⟨e, he, b⟩
        · simp [a] at b
        · exact ⟨e, List.mem_append_right _ he, b⟩
      · exact ⟨e, List.mem_append_left _ he, a⟩

/-- **The semantic rule saves at most a factor of four** against the rules of Res-Lin. -/
theorem resLin_of_parity {Φ lines : List (LinearClause V)} (h : ParityResolution.Refutation Φ lines) :
    ∃ new, Derivation (ResLin Φ) new ∧ [] ∈ new ∧ new.length ≤ 4 * lines.length := by
  obtain ⟨new, hd, mem, hlen⟩ := h.1.simulate (S := ResLin Φ) id 4 fun ps C hr old hold hps => by
    cases hr with
    | clause h => exact ⟨C :: old, hold.cons (.clause h) (by simp), by simp, by simp, by simp⟩
    | @implied A B _ h =>
      have hA : A ∈ old := hps A (by simp)
      have hB : B ∈ old := hps B (by simp)
      have twice : ∀ x, LinearClause.Holds (C ++ C) x → C.Holds x := fun x ⟨e, he, h⟩ => ⟨e, by simpa using he, h⟩
      rcases split_cases h with h | h | ⟨f, b, h, h'⟩
      · exact ⟨C :: old, hold.cons (.weaken h) (by simp [hA]), by simp, by simp, by simp⟩
      · exact ⟨C :: old, hold.cons (.weaken h) (by simp [hB]), by simp, by simp, by simp⟩
      · refine ⟨C :: (C ++ C) :: ((f, !b) :: C) :: ((f, b) :: C) :: old,
          (((hold.cons (.weaken h) (by simp [hA])).cons (.weaken h') (by simp [hB])).cons (.resolve f C C) ?_).cons
            (.weaken twice) (by simp), fun _ h => by simp [h], by simp, by simp⟩
        cases b <;> simp
  exact ⟨new, hd, mem _ h.2, hlen⟩

/-- The semantic rule has only two premises: a line at height `h` follows from at most `2 ^ h` clauses. -/
theorem few_clauses_of_height {Φ lines : List (LinearClause V)} {h : ℕ}
    (H : HeightAtMost (ParityResolution.Infers Φ) lines h) {C : LinearClause V} (hC : C ∈ lines) :
    ∃ S ⊆ Φ, S.length ≤ 2 ^ h ∧ ∀ x, (∀ A ∈ S, A.Holds x) → C.Holds x := by
  obtain ⟨level, H⟩ := H
  suffices ∀ n, ∀ C ∈ lines, level C ≤ n → ∃ S ⊆ Φ, S.length ≤ 2 ^ n ∧ ∀ x, (∀ A ∈ S, A.Holds x) → C.Holds x from
    this h C hC (H C hC).1
  intro n
  induction n with
  | zero =>
    intro C hC hn
    obtain ⟨-, ps, hr, hps⟩ := H C hC
    cases hr with
    | clause h => exact ⟨[C], by simp [h], by simp, fun x hx => hx C (by simp)⟩
    | @implied P Q _ _ => have := (hps P (by simp)).2; omega
  | succ n ih =>
    intro C hC hn
    obtain ⟨-, ps, hr, hps⟩ := H C hC
    cases hr with
    | clause h => exact ⟨[C], by simp [h], Nat.one_le_two_pow, fun x hx => hx C (by simp)⟩
    | @implied P Q _ follows =>
      obtain ⟨S, hS, lS, iS⟩ := ih P (hps P (by simp)).1 (by have := (hps P (by simp)).2; omega)
      obtain ⟨T, hT, lT, iT⟩ := ih Q (hps Q (by simp)).1 (by have := (hps Q (by simp)).2; omega)
      exact ⟨S ++ T, by simp [hS, hT], by rw [List.length_append, pow_succ]; omega,
        fun x hx => follows x (iS x fun A hA => hx A (by simp [hA])) (iT x fun A hA => hx A (by simp [hA]))⟩

/-- Variables that do not occur in the formula do not help, since they can be set to 0. -/
theorem parity_further_variables {W : Type} (f : V ↪ W) {Φ : List (LinearClause V)} {lines : List (LinearClause W)}
    (h : ParityResolution.Refutation (Φ.map fun C => C.map fun e => (e.1.map f, e.2)) lines) :
    ∃ new, ParityResolution.Refutation Φ new ∧ new.length = lines.length := by
  classical
  let back : LinearClause W → LinearClause V := List.map fun e => (e.1.filterMap (Function.partialInv f), e.2)
  have value (x : V → Bool) (ws : List W) : parity x (ws.filterMap (Function.partialInv f)) =
      parity (fun w => (Function.partialInv f w).any x) ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih => cases h : Function.partialInv f w <;> simp [h, parity, ih]
  have holds (x : V → Bool) (C : LinearClause W) : (back C).Holds x ↔ C.Holds fun w => (Function.partialInv f w).any x := by
    simp only [back, LinearClause.Holds, List.mem_map, exists_exists_and_eq_and, value]
  refine ⟨lines.map back, ⟨h.1.map back fun ps C hr => ⟨_, ?_, List.Subset.refl _⟩, List.mem_map.2 ⟨_, h.2, rfl⟩⟩, by simp⟩
  cases hr with
  | clause h =>
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 h
    refine .clause ?_
    simpa [back, Function.comp_def, List.filterMap_map, Function.partialInv_left f.injective] using hC
  | implied h => exact .implied fun x a b => (holds x _).2 (h _ ((holds x _).1 a) ((holds x _).1 b))

/-- A repeated variable cancels, so a list of variables stands for a linear form modulo 2. -/
theorem parity_cancels (x : V → Bool) (v : V) (vs : List V) : parity x (v :: v :: vs) = parity x vs := by
  simp [parity]

/-- The rule is not trivial: `x = 0` and `y = 0` do not give `x + y + z = 0`. -/
theorem parity_rule_can_fail :
    ¬ParityResolution.Infers [] [[([0], false)], [([1], false)]] ([([0, 1, 2], false)] : LinearClause (Fin 3)) := by
  intro h
  cases h with
  | implied h => simpa [parity] using h ![false, false, true]

end

end ProofSystems.Sanity.ProofSystemsResolution
