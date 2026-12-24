import Shared.Sanity.ClassesTime

/-!
# Coins and promise problems

Tests of `coinProb`, `PromiseProblem`, `RP`, `BPP`, `MA`, `AM`, `NPHard` and the randomized reductions. `BPP`, `MA` and `AM`
agree with their textbook forms, and `RandomlyReducesWith p q` says nothing for `p = q = 1 / 2`.
-/

noncomputable section

namespace Complexity.Sanity.ClassesRandomized

open TuringMachine PromiseProblem ProofSystems Filter ClassesTime

/-- Probabilities worked out by hand. -/
theorem coinProb_examples : coinProb 0 (fun _ => True) = 1 ∧ coinProb 1 (· = [true]) = 1 / 2 ∧
    coinProb 2 (true ∈ ·) = 3 / 4 ∧ coinProb 3 (·.length ≠ 3) = 0 := by
  have one : Nat.card {r : Fin 1 → Bool // List.ofFn r = [true]} = 1 := by rw [Nat.card_eq_fintype_card]; decide
  have three : Nat.card {r : Fin 2 → Bool // true ∈ List.ofFn r} = 3 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨coinProb_eq_one fun _ => trivial, ?_, ?_, by simp [coinProb]⟩
  · rw [coinProb, one]; norm_num
  · rw [coinProb, three]; norm_num

/-- The first of any positive number of coins is fair. -/
theorem coinProb_first {m : ℕ} (pos : 0 < m) (b : Bool) : (coinProb m fun r => r.getD 0 false = b) = 1 / 2 := by
  have := coinProb_select (ι := Unit) (N := m) (fun _ => 0) (fun _ _ _ => rfl) (fun _ => pos) fun r => r () = b
  rw [this, pr_unif', Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  cases b <;> norm_num <;> decide

/-- `coinProb` is the probability under Mathlib's uniform distribution. -/
theorem coinProb_eq_uniform (m : ℕ) (F : List Bool → Prop) :
    coinProb m F = ((PMF.uniformOfFintype (Fin m → Bool)).toOuterMeasure {r | F (List.ofFn r)}).toReal := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, coinProb, Nat.card_eq_fintype_card]
  simp [ENNReal.toReal_div, Fintype.card_subtype]

/-- Without a promise, promise-P is `P`. -/
theorem inP_ofSet {L : Lang} : (ofSet L).InP ↔ L ∈ P := inP_iff.trans (separatedIn_ofSet.trans mem_iff_pIn.symm)

/-- Without a promise, promise-NP is `NP`. -/
theorem inNP_ofSet {L : Lang} : (ofSet L).InNP ↔ L ∈ NP := inNP_iff.trans (separatedIn_ofSet.trans mem_iff_pIn.symm)

/-- Bounded error in the textbook form, where the number of coins depends on the length of the input. -/
theorem inBP_ofSet {C : Set Lang} [Robust C] [Thresholds C] {L : Lang} : (ofSet L).InBP C ↔
    ∃ V ∈ C, ∃ c, ∀ x, 2 / 3 ≤ coinProb (poly c x.length) fun r => (encode (x, r) ∈ V ↔ x ∈ L) := by
  constructor
  · rintro ⟨q, c, hq, yes, no⟩
    obtain ⟨d, le⟩ := PBound.le_poly_length (x := fun x => x) (PTime.self.codeLength.poly c).pbound
    have coins : PTime enc fun p : List Bool × List Bool => coinBlock (poly c (codeLength p.1)) 0 p.2 := by
      unfold coinBlock; ptime
    obtain ⟨V, hV, spec⟩ := (hq.pull (e' := (enc : List Bool × List Bool → Tree))
      (fun p => ⟨p.1, coinBlock (poly c (codeLength p.1)) 0 p.2⟩) (PTree.self.fst.node coins)).exists_lang
    refine ⟨V, hV, d, fun x => le_trans ?_ ((coinProb_coinBlock (le x) fun r => (q x r ↔ x ∈ L)).ge.trans
      (coinProb_mono fun r _ h => (spec (x, r)).symm.trans h))⟩
    by_cases mem : x ∈ L
    · exact (yes x mem).trans (coinProb_mono fun _ _ h => iff_of_true h mem)
    · refine le_trans ?_ (coinProb_mono (F := fun r => ¬q x r) fun _ _ h => iff_of_false h mem)
      rw [coinProb_not]
      linarith [no x mem]
  · rintro ⟨V, hV, c, h⟩
    refine .of_gap (fun x r => encode (x, r) ∈ V) (.of_mem hV (by ptime)) (PTime.self.length.poly c) (.const 3) (.const 1)
      (fun _ => by decide) (fun x mem => ?_) fun x out => ?_
    · exact le_trans (by norm_num) ((h x).trans (coinProb_mono fun _ _ h => h.2 mem))
    · have := (h x).trans (coinProb_mono (G := fun r => ¬encode (x, r) ∈ V) fun _ _ h yes => out (h.1 yes))
      rw [coinProb_not] at this
      push_cast
      linarith

/-- `BPP`: a test in `P` gives the right answer for two thirds of the coins. -/
theorem mem_BPP_iff {L : Lang} :
    L ∈ BPP ↔ ∃ V ∈ P, ∃ c, ∀ x, 2 / 3 ≤ coinProb (poly c x.length) fun r => (encode (x, r) ∈ V ↔ x ∈ L) :=
  inBPP_iff.trans inBP_ofSet

/-- `AM`: a test in `NP` gives the right answer for two thirds of the coins. -/
theorem mem_AM_iff {L : Lang} :
    L ∈ AM ↔ ∃ V ∈ NP, ∃ c, ∀ x, 2 / 3 ≤ coinProb (poly c x.length) fun r => (encode (x, r) ∈ V ↔ x ∈ L) :=
  inAM_iff.trans inBP_ofSet

/-- `MA`: a short witness is accepted for two thirds of the coins, or every short witness for at most one third. -/
theorem mem_MA_iff {L : Lang} : L ∈ MA ↔ ∃ (R : Set (List Bool × List Bool × List Bool)) (c : ℕ), PolyDecidable R ∧ ∀ x,
    (x ∈ L → ∃ w, w.length ≤ poly c x.length ∧ 2 / 3 ≤ coinProb (poly c x.length) fun r => (x, w, r) ∈ R) ∧
    (x ∉ L → ∀ w, w.length ≤ poly c x.length → (coinProb (poly c x.length) fun r => (x, w, r) ∈ R) ≤ 1 / 3) := by
  constructor
  · rintro ⟨V, c, hV, yes, no⟩
    obtain ⟨d, le⟩ := PBound.le_poly_length (x := fun x => x) (PTime.self.codeLength.poly c).pbound
    have cut : PTime enc fun p : List Bool × List Bool × List Bool =>
        (p.1, p.2.1, coinBlock (poly c (codeLength p.1)) 0 p.2.2) := by unfold coinBlock; ptime
    have same (x w : List Bool) := coinProb_coinBlock (le x) fun r => (x, w, r) ∈ V
    exact ⟨{p | (p.1, p.2.1, coinBlock (poly c (codeLength p.1)) 0 p.2.2) ∈ V}, d, (hV.pdec.pull _ cut).polyDecidable,
      fun x => ⟨fun mem => (yes x mem).imp fun w h => ⟨h.1.trans (le x), h.2.trans (same x w).ge⟩,
        fun out w _ => (same x w).le.trans (no x out w)⟩⟩
  · rintro ⟨R, c, hR, h⟩
    exact InMA.of_gap (fun x w r => (x, w, r) ∈ R)
      (hR.pdec.pull (fun x : Σ _ : Σ _ : List Bool, List Bool, List Bool => (x.1.1, x.1.2, x.2))
        (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd)))
      (PTime.self.length.poly c) (PTime.self.length.poly c) (.const 3) (.const 1) (fun _ => by decide)
      (fun x mem => ((h x).1 mem).imp fun _ h => ⟨h.1, le_trans (by norm_num) h.2⟩)
      fun x out w short => ((h x).2 out w short).trans (by norm_num)

/-- `RP` contains `P` and lies in `NP` and in `BPP`. -/
theorem RP_between : P ⊆ RP ∧ RP ⊆ NP ∩ BPP := by
  refine ⟨fun L h => ⟨{p | p.1 ∈ L}, 0, ((mem_P_iff.1 h).pdec.pull Prod.fst PTime.self.fst).polyDecidable,
    fun a yes => ?_, fun a no _ => no⟩, fun L ⟨V, c, hV, yes, no⟩ => ⟨?_, ?_⟩⟩
  · exact le_of_le_of_eq (by norm_num) (coinProb_eq_one fun _ => yes).symm
  · refine inNP_ofSet.1 ⟨V, c, hV, fun x h => ?_, no⟩
    obtain ⟨r, length, accepts⟩ := exists_not_of_coinProb_lt (m := poly c (codeLength x)) (F := fun r => ¬(x, r) ∈ V)
      (by rw [coinProb_not]; linarith [yes x h])
    exact ⟨r, length.le, not_not.1 accepts⟩
  · exact inBPP_iff.2 (.of_gap (fun a r => (a, r) ∈ V)
      (hV.pdec.pull (fun x : Σ _ : List Bool, List Bool => (x.1, x.2)) .self).pIn (PTime.self.codeLength.poly c) (.const 2)
      (.const 0) (fun _ => Nat.two_pos) (fun a h => le_trans (by norm_num) (yes a h))
      fun a h => (coinProb_eq_zero (no a h)).trans_le (by norm_num))

/-- AM consists of the languages that have a randomized reduction to 3-SAT. -/
theorem mem_AM_iff_randomlyReducesTo {L : Lang} : L ∈ AM ↔ (ofSet L).RandomlyReducesTo (ofSet (kSAT 3)) := by
  refine inAM_iff.trans ⟨fun ⟨q, c, hq, yes, no⟩ => ?_,
    fun h => h.inBP (separatedIn_ofSet.2 (.of_language (kSAT_mem_NP 3) PTime.self))⟩
  obtain ⟨f, hf, spec⟩ := (hardFor_NP_kSAT le_rfl).exists_reduction hq
  refine .of_coins (fun x r => f ⟨x, r⟩) (PTime.self.codeLength.poly c) hf
    (fun x mem => (yes x mem).trans (coinProb_mono fun r _ => (spec ⟨x, r⟩).1)) fun x out => ?_
  refine le_trans ?_ (coinProb_mono (F := fun r => ¬q x r) fun r _ => mt (spec ⟨x, r⟩).2)
  rw [coinProb_not]
  linarith [no x out]

section
variable {X Y : Type} [Coded X] [Coded Y]

/-- An NP-hard promise problem has instances of both kinds. -/
theorem NPHard.nonempty {B : PromiseProblem Y} (h : B.NPHard) : B.yes.Nonempty ∧ B.no.Nonempty :=
  let ⟨f, _, yes, _⟩ := h Set.univ (Robust.mem (PDec.const True).pIn)
  let ⟨g, _, _, no⟩ := h ∅ (Robust.mem (PDec.const False).pIn)
  ⟨⟨f [], yes [] trivial⟩, g [], no [] id⟩

/-- With `p = q = 1 / 2` the reduction says nothing: tossing a coin reduces any problem to any problem with instances of both
kinds. -/
theorem randomlyReducesWith_half (A : PromiseProblem X) {B : PromiseProblem Y} {y n : Y} (yes : y ∈ B.yes) (no : n ∈ B.no) :
    RandomlyReducesWith (fun _ => 1 / 2) (fun _ => 1 / 2) A B := by
  have half := coinProb_examples.2.1
  refine ⟨fun p => if p.2 = [true] then y else n, 0,
    (PTime.ite (.eq PTime.self.snd (.const _)) (.const y) (.const n)).polyTime, fun a _ => ?_, fun a _ => ?_⟩
  · exact half.ge.trans (coinProb_mono fun r _ h => by simpa [h] using yes)
  · refine le_trans ?_ (coinProb_mono (F := fun r => ¬r = [true]) fun r _ h => by simpa [h] using no)
    rw [coinProb_not, show poly 0 (codeLength a) = 1 from rfl, half]
    norm_num

/-- With `q = 1` and `p > 0` the reduction has content: a language that reduces to a problem in promise-P is in NP. -/
theorem mem_NP_of_oneSided {L : Lang} {B : PromiseProblem Y} {p : List Bool → ℝ} (pos : ∀ x, 0 < p x)
    (h : RandomlyReducesWith p (fun _ => 1) (ofSet L) B) (easy : B.InP) : L ∈ NP := by
  obtain ⟨f, c, hf, yes, no⟩ := h
  obtain ⟨g, hg, accepts, rejects⟩ := easy
  refine inNP_ofSet.1 ⟨{v | v.2.length = poly c (codeLength v.1) ∧ g (f v) = true}, c, PDec.polyDecidable
    ((PDec.eq PTime.self.snd.length (PTime.self.fst.codeLength.poly c)).and (.eq (hg.ptime.pull f hf.ptime) (.const _))),
    fun x mem => ?_, fun x out r ⟨length, accepted⟩ => ?_⟩
  · obtain ⟨r, length, good⟩ := exists_not_of_coinProb_lt (m := poly c (codeLength x)) (F := fun r => ¬f (x, r) ∈ B.yes)
      (by rw [coinProb_not]; linarith [yes x mem, pos x])
    exact ⟨r, length.le, length, accepts _ (not_not.1 good)⟩
  · have bad : f (x, r) ∉ B.no := fun h => by simp [rejects _ h] at accepted
    have some : 0 < coinProb (poly c (codeLength x)) fun r => f (x, r) ∉ B.no := by
      obtain ⟨v, rfl⟩ : ∃ v : Fin (poly c (codeLength x)) → Bool, List.ofFn v = r :=
        ⟨fun i => r[i.val]'(i.2.trans_eq (Eq.symm length)), List.ext_getElem (List.length_ofFn.trans (Eq.symm length)) (by simp)⟩
      exact div_pos (Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨⟨v, bad⟩⟩, inferInstance⟩)) (by positivity)
    rw [coinProb_not] at some
    linarith [no x out]

variable {A : PromiseProblem X} {B : PromiseProblem Y}

/-- A deterministic reduction is a randomized one that never errs. -/
theorem ReducesTo.randomlyReducesWith (h : A.ReducesTo B) : RandomlyReducesWith (fun _ => 1) (fun _ => 1) A B :=
  let ⟨f, hf, yes, no⟩ := h
  ⟨fun p => f p.1, 0, by polytime, fun a mem => (coinProb_eq_one fun _ => yes a mem).ge,
    fun a mem => (coinProb_eq_one fun _ => no a mem).ge⟩

/-- A randomized reduction to a problem in promise-P is an algorithm in promise-BPP. -/
theorem RandomlyReducesTo.inBPP (h : A.RandomlyReducesTo B) (hB : B.InP) : A.InBPP :=
  inBPP_iff.2 (h.inBP (inP_iff.1 hB))

/-- Some language has no randomized reduction to a given problem in promise-P. -/
theorem exists_not_randomlyReducesTo (hB : B.InP) : ∃ L : Lang, ¬(ofSet L).RandomlyReducesTo B :=
  exists_notMem_EXP.imp fun _ out h => out (PSPACE_subset_EXP (BPP_subset_PSPACE (RandomlyReducesTo.inBPP h hB)))

end

end Complexity.Sanity.ClassesRandomized
