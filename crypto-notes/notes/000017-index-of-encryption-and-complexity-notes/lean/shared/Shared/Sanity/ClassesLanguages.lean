import Shared.Sanity.ClassesTime
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Machines.StackEquivalence

/-!
# P, NP, codes, hardness and advice

Tests of `P`, `NP`, `SigmaP`, `language`, `Lang.ofFamily`, `HardFor`, `withAdvice`, `SAT`, `kSAT` and `CircuitSAT`. The classes
agree with their textbook forms, advice decides some undecidable languages and not all languages, and a type of instances
acts as a promise.
-/

noncomputable section

namespace Complexity.Sanity.ClassesLanguages

open TuringMachine PromiseProblem ProofSystems Filter ClassesTime

/-! ## The textbook forms of P, NP and the second level of the hierarchy -/

open Classical in
/-- `P` is polynomial time on Mathlib's stack machines. -/
theorem mem_P_iff_tm2 {L : Lang} :
    L ∈ P ↔ Nonempty (Turing.TM2ComputableInPolyTime encode encode fun x => decide (x ∈ L)) :=
  mem_P_iff.trans polyTime_iff_tm2

/-- `NP`: a witness of polynomial length, and a relation that is decided in polynomial time. -/
theorem mem_NP_iff {L : Lang} : L ∈ NP ↔ ∃ (R : Set (List Bool × List Bool)) (p : Polynomial ℕ),
    PolyDecidable R ∧ ∀ x, x ∈ L ↔ ∃ w, w.length ≤ p.eval x.length ∧ (x, w) ∈ R := by
  constructor
  · rintro ⟨V, hV, c, h⟩
    exact ⟨{p | encode p ∈ V}, .X ^ c + .C c, ((mem_P_iff.1 hV).pdec.pull encode PTime.self.encode).polyDecidable,
      by simpa [poly] using h⟩
  · rintro ⟨R, p, hR, h⟩
    have eval : PTime (enc : List Bool → Tree) fun x => p.eval x.length := by
      clear h
      induction p using Polynomial.induction_on' with
      | add p q hp hq => exact (hp.addNat hq).congr fun _ => by simp
      | monomial k a => exact ((PTime.const a).mulNat (PTime.self.length.powConst k)).congr fun _ => by simp
    exact mem_iff_pIn.2 ((PIn.exists_length_le (C := P) (q := fun x w => (x, w) ∈ R) eval
      (hR.pdec.pull (fun x : Σ _ : List Bool, List Bool => (x.1, x.2)) .self).pIn).congr h)

/-- `Σ₂`: there is a short `u` such that all short `v` pass a test in polynomial time. -/
theorem mem_SigmaP_two_iff {L : Lang} : L ∈ SigmaP 2 ↔ ∃ (R : Set (List Bool × List Bool × List Bool)) (c : ℕ),
    PolyDecidable R ∧ ∀ x, x ∈ L ↔
      ∃ u, u.length ≤ poly c x.length ∧ ∀ v, v.length ≤ poly c x.length → (x, u, v) ∈ R := by
  constructor
  · intro h
    obtain ⟨q, b, hq, hb, short, outer⟩ := PIn.verifier (C := PiP 1) (mem_iff_pIn.1 h)
    obtain ⟨q', b', hq', hb', short', inner⟩ := PIn.verifier (C := co P) (pIn_co.1 hq)
    obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun x u => b' ⟨x, u⟩) (k := fun x => 4 * b x + 1) hb'.pbound (by ptime)
    obtain ⟨c, hc⟩ := PBound.le_poly_length (x := fun x => x) (hb.pbound.add hB)
    have test : PDec (enc : List Bool × List Bool × List Bool → Tree) fun p => ¬q' ⟨p.1, p.2.1⟩ p.2.2 :=
      (pIn_P.1 (pIn_co.1 hq')).pull (fun p : List Bool × List Bool × List Bool => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
        ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)
    refine ⟨{p | p.2.1.length ≤ b p.1 ∧ ¬q' ⟨p.1, p.2.1⟩ p.2.2}, c, PDec.polyDecidable
      ((PDec.leNat PTime.self.snd.fst.length (hb.pull Prod.fst PTime.self.fst)).and test), fun x => (outer x).trans
        ⟨fun ⟨u, hu⟩ => ⟨u, ?_, fun v _ => ⟨short x u hu, fun hv => (inner ⟨x, u⟩).2 ⟨v, hv⟩ hu⟩⟩, fun ⟨u, _, all⟩ => ⟨u, ?_⟩⟩⟩
    · exact (short x u hu).trans ((Nat.le_add_right ..).trans (hc x))
    · by_contra no
      obtain ⟨v, hv⟩ := (inner ⟨x, u⟩).1 no
      have small : u.length ≤ b x := (all [] (Nat.zero_le _)).1
      have size : (enc u).size ≤ _ := Tree.size_ofBits_le u
      exact (all v ((short' _ _ hv).trans ((le x u (by omega)).trans ((Nat.le_add_left ..).trans (hc x))))).2 hv
  · rintro ⟨R, c, hR, h⟩
    have test : PIn (ext (ext enc fun _ : List Bool => List Bool) fun _ => List Bool)
        (fun x => (x.1.1, x.1.2, x.2) ∈ R) P :=
      (hR.pdec.pull (fun x : Σ _ : Σ _ : List Bool, List Bool, List Bool => (x.1.1, x.1.2, x.2))
        (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))).pIn
    have inner := PIn.forall_length_le (q := fun (p : Σ _ : List Bool, List Bool) v => (p.1, p.2, v) ∈ R)
      (PTime.self.length.poly c).weaken test
    exact mem_iff_pIn.2 ((PIn.exists_length_le (C := PiP 1)
      (q := fun x u => ∀ v, v.length ≤ poly c x.length → (x, u, v) ∈ R) (PTime.self.length.poly c) inner).congr h)

/-! ## Codes -/

/-- Coding the members of a language once more does not move it into or out of a `Robust` class, such as `P` or `NP`. -/
theorem language_mem_iff {C : Set Lang} [Robust C] {L : Lang} : language L ∈ C ↔ L ∈ C :=
  ⟨(karpReduces_language L).mem, fun h => PIn.language_mem (mem_iff_pIn.1 h)⟩

/-- Every code has odd length, so `language A` has no members at even lengths. -/
theorem odd_length_of_mem_language {X : Type} [Coded X] {A : Set X} {x : List Bool} (h : x ∈ language A) : Odd x.length := by
  obtain ⟨a, -, rfl⟩ := h
  unfold encode
  induction enc a with
  | nil => exact odd_one
  | node l r hl hr => simpa [Tree.word] using (hl.add_odd hr).add_one

/-- `Lang.ofFamily f` is `f n` on the strings of length `n`. -/
theorem ofFn_mem_ofFamily {f : ∀ n, (Fin n → Bool) → Bool} {n : ℕ} (y : Fin n → Bool) :
    List.ofFn y ∈ Lang.ofFamily f ↔ f n y = true := by
  have same (x : List Bool) (n : ℕ) (h : x.length = n) (y : Fin n → Bool) (hy : ∀ i, y i = x.get (i.cast h.symm)) :
      f x.length x.get = f n y := by
    subst h
    exact congrArg _ (funext hy).symm
  exact Iff.of_eq (congrArg (· = true) (same _ n List.length_ofFn y (by simp)))

/-- The pairs `(n, h n)`. For most `h`, no machine recognizes their codes. -/
abbrev Graph (h : ℕ → Bool) : Type := {p : ℕ × Bool // p.2 = h p.1}

/-- A map from the sequences of bits to a countable type identifies two of them. -/
theorem not_injective {X : Type} [Countable X] (f : (ℕ → Bool) → X) : ¬Function.Injective f := fun inj => by
  have := inj.countable
  obtain ⟨g, onto⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, h⟩ := onto fun n => !g n n
  simpa using congrFun h n

/-- A type acts as a promise: a machine is asked nothing about strings that are not codes. So a set can be decided in
polynomial time while the language of its codes is undecidable. -/
theorem polyDecidable_is_promise : ∃ (h : ℕ → Bool) (A : Set (Graph h)), PolyDecidable A ∧ language A ∉ recursive := by
  by_contra! all
  have := countable_recursive.to_subtype
  have mem (h : ℕ → Bool) := all h {p | p.val.2 = true}
    (PDec.polyDecidable (.eq (PTime.self (α := Graph h)).subtypeVal.snd (.const _)))
  have spec (h : ℕ → Bool) (n : ℕ) : encode (n, true) ∈ language {p : Graph h | p.val.2 = true} ↔ h n = true :=
    ⟨fun ⟨p, _, eq⟩ => by
      have : p.val = (n, true) := encode_injective eq
      simpa [this] using p.2.symm, fun yes => ⟨⟨(n, true), yes.symm⟩, rfl, rfl⟩⟩
  exact not_injective (fun h => (⟨_, mem h⟩ : recursive)) fun h h' same => funext fun n =>
    Bool.eq_iff_iff.2 (by rw [← spec, ← spec, Subtype.mk.inj same])

/-- A code can hold the answer: every language is decided in polynomial time under some code. So the instances of `Coded`
that a statement uses are a part of the statement. -/
theorem exists_code_polyDecidable (L : Lang) : ∃ code : Coded (List Bool), @PolyDecidable _ code L := by
  classical
  have read : PTime (fun x : List Bool => enc (x, decide (x ∈ L))) fun x => decide (x ∈ L) :=
    PTime.snd (f := fun x : List Bool => (x, decide (x ∈ L))) PTree.self
  exact ⟨.comap (fun x => (x, decide (x ∈ L))) fun _ _ h => congrArg Prod.fst h,
    @PTime.polyTime _ (.comap (fun x => (x, decide (x ∈ L))) fun _ _ h => congrArg Prod.fst h) _ _ _ read⟩

/-! ## Hardness -/

/-- A set that is hard for NP has members and non-members. -/
theorem HardFor.nontrivial {X : Type} [Coded X] {A : Set X} (h : HardFor NP A) : A.Nonempty ∧ Aᶜ.Nonempty :=
  let ⟨f, _, yes⟩ := h Set.univ (Robust.mem (PDec.const True).pIn)
  let ⟨g, _, no⟩ := h ∅ (Robust.mem (PDec.const False).pIn)
  ⟨⟨f [], (yes []).1 trivial⟩, g [], (no []).2⟩

/-- Under reductions of polynomial time, every set with a member and a non-member is hard for P. -/
theorem hardFor_P {X : Type} [Coded X] {A : Set X} {a b : X} (ha : a ∈ A) (hb : b ∉ A) : HardFor P A := fun L h => by
  classical
  exact ⟨fun x => if x ∈ L then a else b, (PTime.ite (mem_P_iff.1 h).pdec (.const a) (.const b)).polyTime,
    fun x => by by_cases mem : x ∈ L <;> simp [*]⟩

/-! ## Advice -/

/-- One bit of advice tells whether the length is in `S`. -/
theorem ofLengths_mem_withAdvice (S : Set ℕ) : ofLengths S ∈ withAdvice P := by
  classical
  refine ⟨language {p : List Bool × List Bool | p.2 = [true]},
    PIn.language_mem (PDec.pIn (.eq PTime.self.snd (.const _))), fun n => [decide (n ∈ S)], 1,
    fun n => by simp [poly], fun x => by simp [ofLengths]⟩

/-- `P/poly` contains undecidable languages. -/
theorem not_withAdvice_subset_recursive : ¬withAdvice P ⊆ recursive := fun h =>
  let ⟨S, out⟩ := exists_ofLengths_notMem countable_recursive
  out (h (ofLengths_mem_withAdvice S))

/-- Polynomial advice to a countable class does not decide everything. This covers `P/poly` and `NP/poly`. -/
theorem exists_notMem_withAdvice {C : Set Lang} (countable : C.Countable) : ∃ L, L ∉ withAdvice C := by
  classical
  obtain ⟨V, all⟩ : ∃ V : ℕ → Lang, C ⊆ Set.range V := Set.countable_iff_exists_subset_range.1 countable
  have avoid (n : ℕ) : ∃ g : (Fin n → Bool) → Bool, poly n.unpair.1.unpair.2 n + 1 < 2 ^ n →
      ∀ a : List Bool, a.length ≤ poly n.unpair.1.unpair.2 n →
        g ≠ fun y => decide (encode (List.ofFn y, a) ∈ V n.unpair.1.unpair.1) := by
    generalize poly n.unpair.1.unpair.2 n = m
    by_contra! every
    have onto : Function.Surjective fun (i : Fin (2 ^ (m + 1))) (y : Fin n → Bool) =>
        decide (encode (List.ofFn y, stringAt i) ∈ V n.unpair.1.unpair.1) := fun g => by
      obtain ⟨-, a, short, eq⟩ := every g
      have := (stringRank_bounds a).2.trans_le (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ short))
      exact ⟨⟨stringRank a, by omega⟩, by simp [eq]⟩
    have few := Fintype.card_le_of_surjective _ onto
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at few
    exact absurd (every fun _ => false).1 (not_lt.2 ((Nat.pow_le_pow_iff_right one_lt_two).1 few))
  choose g hg using avoid
  refine ⟨Lang.ofFamily g, fun ⟨W, hW, a, c, short, spec⟩ => ?_⟩
  obtain ⟨j, rfl⟩ := all hW
  obtain ⟨N, large⟩ := eventually_atTop.1 (eventually_poly_lt c)
  have := hg ((j.pair c).pair N)
  simp only [Nat.unpair_pair] at this
  refine this (large _ (Nat.right_le_pair ..)) _ (short _) (funext fun y => ?_)
  have iff := (ofFn_mem_ofFamily y).symm.trans (spec _)
  rw [List.length_ofFn] at iff
  simp [← iff]

/-- Some language is outside `NP/poly`. -/
theorem exists_notMem_withAdvice_NP : ∃ L, L ∉ withAdvice NP :=
  exists_notMem_withAdvice (countable_recursive.mono (subset_recursive NP (by simp)))

/-! ## Satisfiability -/

/-- The empty formula is satisfiable, and so is `x₀ ∨ ¬x₀`. An empty clause is not, and neither is `x₀ ∧ ¬x₀`. -/
theorem SAT_examples : [] ∈ SAT ∧ [[(0, true), (0, false)]] ∈ SAT ∧ [[]] ∉ SAT ∧ [[(0, true)], [(0, false)]] ∉ SAT := by
  refine ⟨?_, ⟨fun _ => true, ?_⟩, ?_, ?_⟩ <;> simp [SAT, CNF.Satisfiable, CNF.Holds, Clause.Holds]

/-- The bound on the width counts: `x₀ ∨ x₁` is in `kSAT 2` and not in `kSAT 1`. -/
theorem kSAT_examples : [[(0, true), (1, true)]] ∈ kSAT 2 ∧ [[(0, true), (1, true)]] ∉ kSAT 1 :=
  ⟨⟨by simp [CNF.WidthAtMost], fun _ => true, by simp [CNF.Holds, Clause.Holds]⟩, fun h => by
    simpa [CNF.WidthAtMost] using h.1⟩

/-- With one literal in each clause the problem is in `P`. -/
theorem kSAT_one_mem_P : language (kSAT 1) ∈ P := by
  classical
  refine PIn.language_mem (A := kSAT 1) (PDec.pIn (PDec.congr (p := fun Φ : CNF ℕ => (∀ C ∈ Φ, C.length = 1) ∧
    ∀ l ∈ Φ.flatten, ∀ l' ∈ Φ.flatten, ¬l.1 = l'.1 ∨ l.2 = l'.2) (by ptime) fun Φ => ⟨?_, ?_⟩))
  · rintro ⟨width, x, holds⟩
    have unit (C) (hC : C ∈ Φ) : ∃ l, C = [l] ∧ x l.1 = l.2 := by
      obtain ⟨l, mem, value⟩ := holds C hC
      have := width C hC
      match C, mem, this with
      | [l'], mem, _ => exact ⟨l', rfl, List.mem_singleton.1 mem ▸ value⟩
    have value (l) (hl : l ∈ Φ.flatten) : x l.1 = l.2 := by
      obtain ⟨C, hC, mem⟩ := List.mem_flatten.1 hl
      obtain ⟨_, rfl, h⟩ := unit C hC
      exact List.mem_singleton.1 mem ▸ h
    refine ⟨fun C hC => let ⟨_, eq, _⟩ := unit C hC; eq ▸ rfl, fun l hl l' hl' => or_iff_not_imp_left.2 fun same => ?_⟩
    rw [← value l hl, ← value l' hl', not_not.1 same]
  · rintro ⟨width, agree⟩
    refine ⟨fun C hC => (width C hC).le, fun v => decide ((v, true) ∈ Φ.flatten), fun C hC => ?_⟩
    obtain ⟨⟨v, b⟩, rfl⟩ := List.length_eq_one_iff.1 (width C hC)
    have mem : (v, b) ∈ Φ.flatten := List.mem_flatten.2 ⟨_, hC, List.mem_singleton_self _⟩
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    cases b with
    | true => exact decide_eq_true mem
    | false => exact decide_eq_false fun other => by simpa using agree _ mem _ other

/-- Variables are named in unary, so the length of a formula grows with the names of its variables. -/
theorem codeLength_unit_clause (i : ℕ) : codeLength ([[(i, true)]] : CNF ℕ) = 2 * i + 9 := by
  rw [codeLength_eq]
  change (enc i).size + 3 + 1 + 1 + 1 + 1 + 1 = _
  rw [size_enc_nat]

/-- The circuit with one input and one gate that applies `op` to two copies of it. -/
abbrev oneGate (op : F2 → F2 → F2) : Σ n, Netlist (Fin n) Unit :=
  ⟨1, 1, fun _ => op, fun _ => .inl 0, fun _ => .inl 0, fun _ => .inr (.inr 0)⟩

/-- The circuit for `x ∧ x` is satisfiable, and the one for `x ∧ ¬x` is not. -/
theorem circuitSAT_examples : oneGate (· * ·) ∈ CircuitSAT ∧ oneGate (fun a b => a * (1 + b)) ∉ CircuitSAT := by
  have run (op) (x : Fin 1 → F2) : (oneGate op).2.run x () = op (x 0) (x 0) := by
    change Gates.value _ x 0 = _
    rw [Gates.value]
    rfl
  refine ⟨⟨fun _ => 1, by rw [run]; rfl⟩, fun ⟨x, h⟩ => ?_⟩
  rw [run] at h
  revert h
  generalize x 0 = a
  revert a
  decide

end Complexity.Sanity.ClassesLanguages
