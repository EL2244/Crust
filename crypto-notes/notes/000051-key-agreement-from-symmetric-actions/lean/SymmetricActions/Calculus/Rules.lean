import SymmetricActions.Calculus.Steps

/-! # Natural deduction for explicit derivations (Lemma 8.5)

Each rule turns families of derivations that can be written down in polynomial time into another such family, so lengths
and sizes need never be counted. -/

noncomputable section
namespace SymmetricActions
open Complexity Formula

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {n : α → ℕ} {A B C D : ∀ a, Formula (n a)} {ι κ : α → Type}
  [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] {Z Z' : ∀ a, ι a → Formula (n a)}

/-- Shows that a formula, or anything else, can be written down in polynomial time. -/
macro "writable" : tactic => `(tactic| ptime [Listed.coeFinset])

namespace Derives

/-! ## Putting lines together -/

theorem source (h : Derives e A B) : PTime e A :=
  let ⟨_, line, _, hl, h⟩ := h
  (PTime.subst (f := line) hl (.const 0)).congr fun a => (h a).1.symm

theorem target (h : Derives e A B) : PTime e B :=
  let ⟨_, line, hn, hl, h⟩ := h
  (PTime.subst (f := line) hl hn).congr fun a => ((h a).2.2 _ le_rfl).symm

theorem congr (h : Derives e A B) (hA : ∀ a, C a = A a) (hB : ∀ a, D a = B a) : Derives e C D := by
  rwa [funext hA, funext hB]

theorem pull (h : Derives e A B) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Derives e' (fun a => A (φ a)) fun a => B (φ a) :=
  let ⟨_, line, hn, hl, h⟩ := h
  ⟨_, fun a => line (φ a), hn.pull φ hφ, hl.pull _ (hφ.ext_map fun _ => ℕ), fun a => h (φ a)⟩

theorem step (hA : PTime e A) (hB : PTime e B) (h : ∀ a, Step (A a) (B a)) : Derives e A B := by
  refine ⟨fun _ => 1, fun a i => if i = 0 then A a else B a, .const _, by ptime,
    fun a => ⟨rfl, ?_, fun i hi => ite_eq_right (Nat.one_le_iff_ne_zero.1 hi)⟩⟩
  rintro (_ | _)
  exacts [h a, Entails.rfl.step]

theorem steps {A : ∀ a, ℕ → Formula (n a)} {N : α → ℕ} (hN : PTime e N) (hA : PTime (ext e fun _ => ℕ) fun p => A p.1 p.2)
    (h : ∀ a, ∀ i < N a, Step (A a i) (A a (i + 1))) : Derives e (fun a => A a 0) fun a => A a (N a) := by
  refine ⟨N, fun a i => A a (min i (N a)), hN, hA⟪fun p => ⟨p.1, min p.2 (N p.1)⟩⟫, fun a =>
    ⟨congrArg _ (Nat.zero_min _), fun i => ?_, fun i hi => congrArg _ (min_eq_right hi)⟩⟩
  by_cases hi : i < N a
  · simpa only [min_eq_left hi.le, min_eq_left (Nat.add_one_le_of_lt hi)] using h a i hi
  · simpa only [min_eq_right (show N a ≤ i by omega), min_eq_right (show N a ≤ i + 1 by omega)] using Entails.rfl.step

theorem trans (h : Derives e A B) (h' : Derives e B C) : Derives e A C := by
  obtain ⟨m, line, hm, hl, h⟩ := h
  obtain ⟨m', line', hm', hl', h'⟩ := h'
  refine ⟨fun a => m a + m' a, fun a i => if i < m a then line a i else line' a (i - m a), by ptime,
    .ite (by ptime) hl hl'⟪fun p => ⟨p.1, p.2 - m p.1⟩⟫, fun a => ?_⟩
  have early (i) (hi : i ≤ m a) : (if i < m a then line a i else line' a (i - m a)) = line a i := by
    split
    · rfl
    · rw [Nat.sub_eq_zero_of_le hi, (h' a).1, (h a).2.2 i (by omega)]
  dsimp only
  refine ⟨(early 0 (Nat.zero_le _)).trans (h a).1, fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : i < m a
    · rw [early i hi.le, early (i + 1) hi]
      exact (h a).2.1 i
    · rw [ite_eq_right hi, ite_eq_right (by omega), Nat.sub_add_comm (by omega)]
      exact (h' a).2.1 _
  · rw [ite_eq_right (by omega), (h' a).2.2 _ (by omega)]

/-- Polynomially many derivations, one after another. -/
theorem iterate {A : ∀ a, ℕ → Formula (n a)} {N : α → ℕ} (hN : PTime e N)
    (h : Derives (ext e fun _ => ℕ) (fun p => A p.1 p.2) fun p => A p.1 (p.2 + 1)) :
    Derives e (fun a => A a 0) fun a => A a (N a) := by
  obtain ⟨m, line, hm, hl, h⟩ := h
  obtain ⟨L, hL, long⟩ : ∃ L : α → ℕ, PTime e L ∧ ∀ a, 0 < L a ∧ ∀ j < N a, m ⟨a, j⟩ ≤ L a :=
    ⟨fun a => ∑ j ∈ Finset.range (N a), m ⟨a, j⟩ + 1, (PTime.sumNat hN.finsetRange hm).succ, fun a =>
      ⟨Nat.succ_pos _, fun j hj => Nat.le_succ_of_le
        (Finset.single_le_sum_of_canonicallyOrdered (f := fun j => m ⟨a, j⟩) (Finset.mem_range.2 hj))⟩⟩
  refine ⟨fun a => N a * L a, fun a i => line ⟨a, min i (N a * L a) / L a⟩ (min i (N a * L a) % L a), by ptime,
    hl⟪fun p => ⟨⟨p.1, min p.2 (N p.1 * L p.1) / L p.1⟩, min p.2 (N p.1 * L p.1) % L p.1⟩⟫, fun a => ?_⟩
  obtain ⟨pos, long⟩ := long a
  dsimp only
  refine ⟨by rw [Nat.zero_min, Nat.zero_div, Nat.zero_mod, (h _).1], fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : i < N a * L a
    · have next : line ⟨a, (i + 1) / L a⟩ ((i + 1) % L a) = line ⟨a, i / L a⟩ (i % L a + 1) := by
        have split := Nat.mod_add_div i (L a)
        obtain lt | eq := (Nat.succ_le_of_lt (Nat.mod_lt i pos)).lt_or_eq
        · obtain ⟨div, mod⟩ := (Nat.div_mod_unique (a := i + 1) (d := i / L a) pos).2 ⟨by omega, lt⟩
          rw [div, mod]
        · obtain ⟨div, mod⟩ := (Nat.div_mod_unique (a := i + 1) (d := i / L a + 1) pos).2 ⟨by rw [Nat.mul_succ]; omega, pos⟩
          rw [div, mod, (h _).1, (h _).2.2 _ ((long _ ((Nat.div_lt_iff_lt_mul pos).2 hi)).trans eq.ge)]
      rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi), next]
      exact (h ⟨a, i / L a⟩).2.1 _
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      exact Entails.rfl.step
  · rw [min_eq_right hi, Nat.mul_div_cancel _ pos, Nat.mul_mod_left, (h _).1]

/-- Polynomially many derivations side by side, at the inputs of a gate. -/
theorem gate {coef : ∀ a, κ a → ι a → F2} {target : ∀ a, κ a → F2} (hι : Listed e ι) (hc : PTime e coef)
    (ht : PTime e target) (h : Derives (ext e ι) (fun p => Z p.1 p.2) fun p => Z' p.1 p.2) :
    Derives e (fun a => gate (coef a) (target a) (Z a)) fun a => gate (coef a) (target a) (Z' a) := by
  obtain ⟨m, line, hm, hl, h⟩ := h
  refine ⟨fun a => ∑ i, m ⟨a, i⟩, fun a j => .gate (coef a) (target a) fun i => line ⟨a, i⟩ j, .sumNat (.univ hι) hm,
    ptime_gate (by ptime) ht.weaken.listed hc.weaken ht.weaken (.lam (by ptime) hl⟪fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩⟫),
    fun a => ⟨congrArg _ (funext fun i => (h ⟨a, i⟩).1), fun j => .gate fun i => (h ⟨a, i⟩).2.1 j, fun j hj => ?_⟩⟩
  exact congrArg _ (funext fun i => (h ⟨a, i⟩).2.2 j
    ((Finset.single_le_sum_of_canonicallyOrdered (f := fun i => m ⟨a, i⟩) (Finset.mem_univ i)).trans hj))

/-- A parameter with finitely many values may be treated one value at a time. -/
theorem each {I : Type} [Coded I] [Finite I] {A B : ∀ a, I → Formula (n a)} (h : ∀ i, Derives e (A · i) (B · i)) :
    Derives (ext e fun _ => I) (fun p => A p.1 p.2) fun p => B p.1 p.2 := by
  choose m line hm hl h using h
  exact ⟨fun p => m p.2 p.1, fun p => line p.2 p.1, .constCases (fun i => (hm i).weaken) .var,
    PTime.constCases (f := fun i (p : Σ _ : Σ _ : α, I, ℕ) => line i p.1.1 p.2) (fun i => (hl i)⟪fun p => ⟨p.1.1, p.2⟩⟫)
      (by ptime), fun p => h p.2 p.1⟩

/-! ## Conjunction and disjunction -/

theorem entails (h : ∀ a, Entails (A a) (B a)) (hA : PTime e A := by writable) (hB : PTime e B := by writable) : Derives e A B :=
  step hA hB fun a => (h a).step

theorem weaken (h : Derives e A B) (h' : ∀ a, Entails (B a) (C a)) (hC : PTime e C := by writable) : Derives e A C :=
  h.trans (entails h' h.target hC)

theorem strengthen (h : Derives e B C) (h' : ∀ a, Entails (A a) (B a)) (hA : PTime e A := by writable) : Derives e A C :=
  (entails h' hA h.source).trans h

theorem all_mono (hι : Listed e ι) (h : Derives (ext e ι) (fun p => Z p.1 p.2) fun p => Z' p.1 p.2) :
    Derives e (fun a => all (Z a)) fun a => all (Z' a) := gate hι (by ptime) (by ptime) h

theorem any_mono (hι : Listed e ι) (h : Derives (ext e ι) (fun p => Z p.1 p.2) fun p => Z' p.1 p.2) :
    Derives e (fun a => any (Z a)) fun a => any (Z' a) := gate (κ := fun _ => Unit) hι (by ptime) (by ptime) h

theorem all (hA : PTime e A) (hι : Listed e ι) (h : Derives (ext e ι) (fun p => A p.1) fun p => Z p.1 p.2) :
    Derives e A fun a => all (Z a) :=
  (all_mono (Z := fun a _ => A a) hι h).strengthen (fun _ => .all fun _ => .rfl) hA

theorem and (h : Derives e A B) (h' : Derives e A C) : Derives e A fun a => B a ⋏ C a :=
  all (ι := fun _ => Bool) h.source (.const _)
    (each (A := fun a _ => A a) (B := fun a b => cond b (B a) (C a)) fun | true => h | false => h')

theorem give (h : Derives e A B) (h' : Derives e A C) (give : ∀ a, Give (B a) (C a) (D a)) (hD : PTime e D := by writable) :
    Derives e A D :=
  (h.and h').trans (step (h.and h').target hD fun a => (give a).step)

theorem refl (hA : PTime e A) : Derives e A A := entails (fun _ => .rfl) hA hA

/-- Case analysis. What was known before remains known in each case. -/
theorem cases (h : Derives e A fun a => any (Z a)) (hι : Listed e ι) (hB : PTime e B)
    (each : Derives (ext e ι) (fun p => A p.1 ⋏ Z p.1 p.2) fun p => B p.1) : Derives e A B :=
  have inside := any_mono (Z := fun a i => A a ⋏ Z a i) (Z' := fun a _ => B a) hι each
  (((refl h.source).give h (fun _ => .cases fun i => .any i .both) inside.source).trans inside).weaken
    (fun _ => .cases fun _ => .rfl) hB

theorem or_cases (h : Derives e A fun a => B a ⋎ C a) (left : Derives e (fun a => A a ⋏ B a) D)
    (right : Derives e (fun a => A a ⋏ C a) D) : Derives e A D :=
  cases (ι := fun _ => Bool) h (.const _) left.target
    (each (A := fun a b => A a ⋏ cond b (B a) (C a)) (B := fun a _ => D a) fun | true => left | false => right)

theorem any_elim (hι : Listed e ι) (hB : PTime e B) (h : Derives (ext e ι) (fun p => Z p.1 p.2) fun p => B p.1) :
    Derives e (fun a => any (Z a)) B :=
  (any_mono (Z' := fun a _ => B a) hι h).weaken (fun _ => .cases fun _ => .rfl) hB

theorem or_elim (left : Derives e A C) (right : Derives e B C) : Derives e (fun a => A a ⋎ B a) C :=
  any_elim (ι := fun _ => Bool) (.const _) left.target
    (each (A := fun a b => cond b (A a) (B a)) (B := fun a _ => C a) fun | true => left | false => right)

/-- Case analysis on two disjunctions at once (Lemma 8.5(d)). -/
theorem pairs {Z' : ∀ a, κ a → Formula (n a)} (hZ : PTime e Z) (hZ' : PTime e Z') (hB : PTime e B)
    (h : Derives (ext e fun a => ι a × κ a) (fun p => Z p.1 p.2.1 ⋏ Z' p.1 p.2.2) fun p => B p.1) :
    Derives e (fun a => any (Z a) ⋏ any (Z' a)) B :=
  have joined := any_elim (Z := fun a (x : ι a × κ a) => Z a x.1 ⋏ Z' a x.2) (hZ.listed.prod hZ'.listed) hB h
  .trans (step (ptime_and (ptime_any hZ.listed hZ.unlam) (ptime_any hZ'.listed hZ'.unlam)) joined.source fun _ =>
    Give.step (.cases fun k => .symm (.cases fun i => .any (i, k) Give.both.symm))) joined

/-- Case analysis on a condition that the parties can test. -/
theorem by_cases {c : α → Prop} (hc : PDec e c) (yes : Derives (sub e c) (fun p => A p.1) fun p => B p.1)
    (no : Derives (sub e fun a => ¬c a) (fun p => A p.1) fun p => B p.1) : Derives e A B := by
  classical
  obtain ⟨m, line, hm, hl, h⟩ := yes
  obtain ⟨m', line', hm', hl', h'⟩ := no
  refine ⟨fun a => if h : c a then m ⟨a, h⟩ else m' ⟨a, h⟩, fun a i => if h : c a then line ⟨a, h⟩ i else line' ⟨a, h⟩ i,
    .dite hc hm hm', .dite hc.weaken (hl.pull _ (ptree_sub_ext (β := fun _ => ℕ)))
      (hl'.pull _ (ptree_sub_ext (β := fun _ => ℕ))), fun a => ?_⟩
  by_cases ha : c a
  · simpa only [dite_eq_left ha] using h ⟨a, ha⟩
  · simpa only [dite_eq_right ha] using h' ⟨a, ha⟩

/-- If each `Z i` holds unless `B` does, then all of them hold unless `B` does. They are collected one at a time. -/
theorem or_all (hA : PTime e A) (hB : PTime e B) (hZ : PTime e Z)
    (h : Derives (ext e ι) (fun p => A p.1) fun p => B p.1 ⋎ Z p.1 p.2) : Derives e A fun a => B a ⋎ .all (Z a) := by
  classical
  have hι := hZ.listed
  let upTo (a : α) (j : ℕ) := ⋀ i : {i // (allOf (ι a)).idxOf i < j}, Z a i
  have next (a : α) (j : ℕ) : Give (⋀ i, B a ⋎ Z a i) (upTo a j) (B a ⋎ upTo a (j + 1)) := by
    by_cases ex : ∃ i, (allOf (ι a)).idxOf i = j
    · obtain ⟨i, rfl⟩ := ex
      have more : Entails (upTo a ((allOf (ι a)).idxOf i) ⋏ Z a i) (upTo a ((allOf (ι a)).idxOf i + 1)) := .all fun i' => by
        obtain lt | eq := Nat.lt_succ_iff_lt_or_eq.1 i'.2
        · exact Entails.left.trans (.at_subtype (Z a) lt)
        · rw [(List.idxOf_inj (mem_allOf _)).1 eq]
          exact .right
      have : Give (upTo a ((allOf (ι a)).idxOf i)) (B a ⋎ Z a i) (B a ⋎ upTo a ((allOf (ι a)).idxOf i + 1)) := .cases fun
        | true => .right .inl
        | false => ⟨fun r _ _ hs ht => (more.trans .inr).carries (Give.both.carries r hs ht)⟩
      exact .at' i this.symm
    · exact .right <| .any false <| .all fun i =>
        .at_subtype (Z a) ((Nat.le_of_lt_succ i.2).lt_of_ne fun eq => ex ⟨_, eq⟩)
  have loop := iterate (A := fun a j => (⋀ i, B a ⋎ Z a i) ⋏ (B a ⋎ upTo a j)) (PTime.length (PTime.allOf hι))
    (step (by dsimp only [upTo]; ptime) (by dsimp only [upTo]; ptime) fun p =>
      ((Give.left .rfl).and (.cases fun | true => .right .inl | false => next p.1 p.2)).step)
  refine (((all (Z := fun a i => B a ⋎ Z a i) hA hι h).weaken (fun a => ?_) loop.source).trans loop).weaken fun a => ?_
  · exact Entails.rfl.and (.any false (.all fun i => nomatch i.2))
  · exact Entails.right.trans (.or .inl (.any false (.all fun i =>
      .at_subtype (Z a) (List.idxOf_lt_length_of_mem (mem_allOf i)))))

end Derives
end SymmetricActions
