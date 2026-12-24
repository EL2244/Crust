import Shared.Complexity.Classes.Amplification
import Shared.Complexity.Classes.Advice

/-!
# Promise problems, BPP, MA and AM

BPP and AM are both "bounded error, then a test in `C`", for `C = P` and `C = NP`. Any gap of an inverse polynomial
suffices, the error can be made exponentially small, and the coins can be replaced by advice.
-/

noncomputable section

namespace Complexity

namespace PromiseProblem

variable {X Y Z : Type} [Coded X] [Coded Y] [Coded Z] {A : PromiseProblem X} {B : PromiseProblem Y}
  {B' : PromiseProblem Z} {C D : Set Lang}

/-! ## Problems that a language of a class separates -/

/-- A predicate in `C` holds on the yes-instances and fails on the no-instances. -/
def SeparatedIn (A : PromiseProblem X) (C : Set Lang) : Prop :=
  ∃ p, PIn enc p C ∧ (∀ a ∈ A.yes, p a) ∧ ∀ a ∈ A.no, ¬p a

theorem SeparatedIn.mono (h : A.SeparatedIn C) (le : C ⊆ D) : A.SeparatedIn D := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem SeparatedIn.compl (h : A.SeparatedIn C) : A.compl.SeparatedIn (co C) :=
  let ⟨_, hp, yes, no⟩ := h
  ⟨_, hp.not, no, fun a h => not_not.2 (yes a h)⟩

theorem separatedIn_ofSet {S : Set X} : (ofSet S).SeparatedIn C ↔ PIn enc (· ∈ S) C :=
  ⟨fun ⟨_, hp, yes, no⟩ => hp.congr fun a => ⟨yes a, fun h => not_not.1 fun out => no a out h⟩,
    fun h => ⟨_, h, fun _ h => h, fun _ h => h⟩⟩

theorem inP_iff : A.InP ↔ A.SeparatedIn P := by
  classical
  exact ⟨fun ⟨f, hf, yes, no⟩ => ⟨_, (PDec.eq hf.ptime (.const true)).pIn, yes, by simpa using no⟩,
    fun ⟨p, hp, yes, no⟩ => ⟨fun a => decide (p a), (PTime.decide (pIn_P.1 hp)).polyTime, by simpa using yes, by simpa using no⟩⟩

private theorem test {W : Type} [Coded W] {V : Set (X × W)} (h : PolyDecidable V) :
    PIn (ext enc fun _ : X => W) (fun x => (x.1, x.2) ∈ V) P := (h.pdec.pull (fun x : Σ _ : X, W => (x.1, x.2)) .self).pIn

private theorem verifier {W : Type} [Coded W] {q : X → W → Prop} (h : PIn (ext enc fun _ : X => W) (fun x => q x.1 x.2) P) :
    PolyDecidable {x : X × W | q x.1 x.2} := ((pIn_P.1 h).pull (fun x : X × W => ⟨x.1, x.2⟩) .self).polyDecidable

private theorem test₂ {V : Set (X × List Bool × List Bool)} (h : PolyDecidable V) :
    PIn (ext (ext enc fun _ : X => List Bool) fun _ => List Bool) (fun x => (x.1.1, x.1.2, x.2) ∈ V) P :=
  (h.pdec.pull (fun x : Σ _ : Σ _ : X, List Bool, List Bool => (x.1.1, x.1.2, x.2))
    (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))).pIn

private theorem verifier₂ {q : (Σ _ : X, List Bool) → List Bool → Prop}
    (h : PIn (ext (ext enc fun _ : X => List Bool) fun _ => List Bool) (fun x => q x.1 x.2) P) :
    PolyDecidable {x : X × List Bool × List Bool | q ⟨x.1, x.2.1⟩ x.2.2} :=
  ((pIn_P.1 h).pull (e' := enc) (fun x : X × List Bool × List Bool => ⟨⟨x.1, x.2.1⟩, x.2.2⟩)
    ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)).polyDecidable

theorem inNP_iff : A.InNP ↔ A.SeparatedIn NP := by
  refine ⟨fun ⟨V, c, hV, yes, no⟩ => ⟨_, PIn.exists_length_le (q := fun a w => (a, w) ∈ V) (PTime.self.codeLength.poly c)
    (test hV), yes, fun a ha ⟨w, _, h⟩ => no a ha w h⟩, fun ⟨p, hp, yes, no⟩ => ?_⟩
  obtain ⟨q, b, hq, hb, short, eq⟩ := PIn.verifier (C := P) hp
  obtain ⟨c, hc⟩ := hb.pbound.le_poly_size
  exact ⟨_, c, verifier hq, fun a ha => ((eq a).1 (yes a ha)).imp fun w h => ⟨(short a w h).trans (hc a), h⟩,
    fun a ha w h => no a ha ((eq a).2 ⟨w, h⟩)⟩

/-! ## Reductions -/

theorem ReducesTo.trans (h : A.ReducesTo B) (h' : B.ReducesTo B') : A.ReducesTo B' :=
  let ⟨f, hf, yes, no⟩ := h
  let ⟨_, hg, yes', no'⟩ := h'
  ⟨_, (hg.ptime.pull f hf.ptime).polyTime, fun a h => yes' _ (yes a h), fun a h => no' _ (no a h)⟩

theorem ReducesTo.compl (h : A.ReducesTo B) : A.compl.ReducesTo B.compl := h.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩

theorem reducesTo_ofSet {S : Set X} {T : Set Y} : (ofSet S).ReducesTo (ofSet T) ↔ S ≤ₚ T :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h a => ⟨h.1 a, fun k => not_not.1 fun out => h.2 a out k⟩, fun h => ⟨fun a => (h a).1, fun a => mt (h a).2⟩⟩

theorem ReducesTo.separatedIn (h : A.ReducesTo B) (hB : B.SeparatedIn C) : A.SeparatedIn C :=
  let ⟨f, hf, yes, no⟩ := h
  let ⟨_, hp, yes', no'⟩ := hB
  ⟨_, hp.pull f hf.ptime, fun a h => yes' _ (yes a h), fun a h => no' _ (no a h)⟩

theorem npHard_ofSet {S : Set X} : (ofSet S).NPHard ↔ HardFor NP S := forall₂_congr fun _ _ => reducesTo_ofSet

theorem NPHard.trans (h : A.NPHard) (r : A.ReducesTo B) : B.NPHard := fun L hL => (h L hL).trans r

theorem NPHard.subset [Robust C] (h : A.NPHard) (hA : A.SeparatedIn C) : NP ⊆ C :=
  fun L hL => Robust.mem (separatedIn_ofSet.1 ((h L hL).separatedIn hA))

theorem NPHard.P_eq_NP (h : A.NPHard) (hA : A.InP) : P = NP := P_subset.antisymm (h.subset (inP_iff.1 hA))

theorem _root_.Complexity.coinProb_coinBlock {m N : ℕ} (h : m ≤ N) (F : List Bool → Prop) :
    (coinProb N fun r => F (coinBlock m 0 r)) = coinProb m F :=
  (coinProb_select Fin.val Fin.val_injective (fun i : Fin m => i.2.trans_le h) fun r => F (List.ofFn r)).trans
    (coinProb_eq_pr m F).symm

/-- A randomized reduction may use any computed number of coins. -/
theorem RandomlyReducesWith.of_coins {p q : X → ℝ} {m : X → ℕ} (f : X → List Bool → Y) (hm : PTime enc m)
    (hf : PTime (ext enc fun _ : X => List Bool) fun x => f x.1 x.2)
    (yes : ∀ a ∈ A.yes, p a ≤ coinProb (m a) fun r => f a r ∈ B.yes)
    (no : ∀ a ∈ A.no, q a ≤ coinProb (m a) fun r => f a r ∈ B.no) : RandomlyReducesWith p q A B := by
  obtain ⟨c, hc⟩ := hm.pbound.le_poly_size
  have count := hm.pull (e' := (enc : X × List Bool → Tree)) Prod.fst PTree.self.fst
  have coins : PTime enc fun x : X × List Bool => coinBlock (m x.1) 0 x.2 := by unfold coinBlock; ptime
  exact ⟨fun x => f x.1 (coinBlock (m x.1) 0 x.2), c,
    (hf.pull (fun x : X × List Bool => ⟨x.1, coinBlock (m x.1) 0 x.2⟩) (PTree.self.fst.node coins)).polyTime,
    fun a h => (yes a h).trans (coinProb_coinBlock (hc a) _).ge, fun a h => (no a h).trans (coinProb_coinBlock (hc a) _).ge⟩

theorem RandomlyReducesWith.trans {p q : X → ℝ} (h : RandomlyReducesWith p q A B) (h' : B.ReducesTo B') :
    RandomlyReducesWith p q A B' :=
  let ⟨f, c, hf, yes, no⟩ := h
  let ⟨_, hg, yes', no'⟩ := h'
  ⟨_, c, (hg.ptime.pull f hf.ptime).polyTime, fun a h => (yes a h).trans (coinProb_mono fun _ _ => yes' _),
    fun a h => (no a h).trans (coinProb_mono fun _ _ => no' _)⟩

theorem ReducesTo.trans_randomly {p q : ℝ} (h : A.ReducesTo B) (h' : RandomlyReducesWith (fun _ => p) (fun _ => q) B B') :
    RandomlyReducesWith (fun _ => p) (fun _ => q) A B' :=
  let ⟨f, hf, yes, no⟩ := h
  let ⟨g, c, hg, yes', no'⟩ := h'
  .of_coins (fun a r => g (f a, r)) (hf.ptime.codeLength.poly c)
    (hg.ptime.pull (fun x : Σ _ : X, List Bool => (f x.1, x.2)) (hf.ptime.weaken.pair PTime.var))
    (fun a h => yes' _ (yes a h)) fun a h => no' _ (no a h)

theorem NPHard.randomlyNPHard (h : A.NPHard) (r : A.RandomlyReducesTo B) : B.RandomlyNPHard :=
  fun L hL => (h L hL).trans_randomly r

/-! ## Bounded error -/

/-- Polynomially many coins are tossed, and then a test in `C` gives the right answer with probability `2 / 3`. -/
def InBP (A : PromiseProblem X) (C : Set Lang) : Prop :=
  ∃ (q : X → List Bool → Prop) (c : ℕ), PIn (ext enc fun _ : X => List Bool) (fun x => q x.1 x.2) C ∧
    (∀ a ∈ A.yes, 2 / 3 ≤ coinProb (poly c (codeLength a)) (q a)) ∧ ∀ a ∈ A.no, coinProb (poly c (codeLength a)) (q a) ≤ 1 / 3

theorem InBP.mono (h : A.InBP C) (le : C ⊆ D) : A.InBP D := let ⟨q, c, hq, rest⟩ := h; ⟨q, c, hq.mono le, rest⟩

/-- A gap from `j / d` to `(j + 1) / d` suffices, where `j` and `d` are computed in unary. -/
theorem InBP.of_gap [Thresholds C] (q : X → List Bool → Prop) {m d j : X → ℕ}
    (hq : PIn (ext enc fun _ : X => List Bool) (fun x => q x.1 x.2) C) (hm : PTime enc m) (hd : PTime enc d)
    (hj : PTime enc j) (pos : ∀ a, 0 < d a) (yes : ∀ a ∈ A.yes, (j a + 1) / d a ≤ coinProb (m a) (q a))
    (no : ∀ a ∈ A.no, coinProb (m a) (q a) ≤ j a / d a) : A.InBP C := by
  obtain ⟨q', hq', error⟩ := hq.amplify hm hd hj (.const 2) pos
  obtain ⟨c, hc⟩ := (show PTime enc fun a => 2 * d a ^ 2 * 2 * m a by ptime).pbound.le_poly_size
  exact ⟨q', c, hq', fun a h => le_trans (by norm_num) ((error a _ (hc a)).1 (yes a h)),
    fun a h => ((error a _ (hc a)).2 (no a h)).trans (by norm_num)⟩

/-- The error can be made `2 ^ -t`, with any large enough number of coins. -/
theorem InBP.amplified [Thresholds C] (h : A.InBP C) {t : X → ℕ} (ht : PTime enc t) :
    ∃ (q : X → List Bool → Prop) (m : X → ℕ), PIn (ext enc fun _ : X => List Bool) (fun x => q x.1 x.2) C ∧ PTime enc m ∧
      ∀ a N, m a ≤ N → (a ∈ A.yes → 1 - 1 / 2 ^ t a ≤ coinProb N (q a)) ∧ (a ∈ A.no → coinProb N (q a) ≤ 1 / 2 ^ t a) := by
  obtain ⟨q, c, hq, yes, no⟩ := h
  obtain ⟨q', hq', error⟩ := hq.amplify (PTime.self.codeLength.poly c) (.const 3) (.const 1) ht fun _ => by decide
  exact ⟨q', fun a => 2 * 3 ^ 2 * t a * poly c (codeLength a), hq', by ptime, fun a N le =>
    ⟨fun h => (error a N le).1 (le_trans (by norm_num) (yes a h)), fun h => (error a N le).2 ((no a h).trans (by norm_num))⟩⟩

theorem SeparatedIn.inBP (h : A.SeparatedIn C) : A.InBP C :=
  let ⟨p, hp, yes, no⟩ := h
  ⟨fun a _ => p a, 0, hp.weaken, fun a h => by rw [coinProb_eq_one fun _ => yes a h]; norm_num,
    fun a h => by rw [coinProb_eq_zero fun _ => no a h]; norm_num⟩

theorem ReducesTo.inBP [Thresholds C] (h : A.ReducesTo B) (hB : B.InBP C) : A.InBP C :=
  let ⟨f, hf, yes, no⟩ := h
  let ⟨q, c, hq, yes', no'⟩ := hB
  .of_gap (fun a => q (f a)) (hq.pull (fun x : Σ _ : X, List Bool => ⟨f x.1, x.2⟩) (hf.ptime.weaken.pair PTime.var))
    (hf.ptime.codeLength.poly c) (.const 3) (.const 1) (fun _ => by decide)
    (fun a h => le_trans (by norm_num) (yes' _ (yes a h))) fun a h => (no' _ (no a h)).trans (by norm_num)

theorem RandomlyReducesTo.inBP (h : A.RandomlyReducesTo B) (hB : B.SeparatedIn C) : A.InBP C := by
  obtain ⟨f, c, hf, yes, no⟩ := h
  obtain ⟨p, hp, yes', no'⟩ := hB
  refine ⟨fun a r => p (f (a, r)), c, (hp.pull f hf.ptime).pull (fun x : Σ _ : X, List Bool => (x.1, x.2)) .self,
    fun a h => (yes a h).trans (coinProb_mono fun _ _ => yes' _), fun a h => ?_⟩
  have : 2 / 3 ≤ coinProb (poly c (codeLength a)) fun r => ¬p (f (a, r)) :=
    (no a h).trans (coinProb_mono fun r _ => no' (f (a, r)))
  rw [coinProb_not] at this
  linarith

theorem inBPP_iff : A.InBPP ↔ A.InBP P :=
  ⟨fun ⟨V, c, hV, rest⟩ => ⟨fun a r => (a, r) ∈ V, c, test hV, rest⟩, fun ⟨_, c, hq, rest⟩ => ⟨_, c, verifier hq, rest⟩⟩

theorem inAM_iff : A.InAM ↔ A.InBP NP := by
  constructor
  · rintro ⟨V, c, hV, yes, no⟩
    have bound : PTime (ext enc fun _ : X => List Bool) fun x => poly c (codeLength x.1) := by ptime
    have merlin := PIn.exists_length_le (C := P) (q := fun (x : Σ _ : X, List Bool) w => (x.1, x.2, w) ∈ V) bound (test₂ hV)
    exact ⟨fun a r => ∃ w : List Bool, w.length ≤ poly c (codeLength a) ∧ (a, r, w) ∈ V, c, merlin, yes, no⟩
  rintro ⟨q, c, hq, yes, no⟩
  obtain ⟨v, b, hv, hb, short, eq⟩ := PIn.verifier (C := P) hq
  let m (a : X) := poly c (codeLength a)
  have hm : PTime enc m := PTime.self.codeLength.poly c
  obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun a r => b ⟨a, r⟩) (k := fun a => 4 * m a + 1) hb.pbound (by ptime)
  obtain ⟨c', hc⟩ := (hm.pbound.add hB).le_poly_size
  have coins : PTime (ext enc fun _ : X => List Bool) fun x => coinBlock (m x.1) 0 x.2 := by unfold coinBlock; ptime
  have same (a : X) : (coinProb (poly c' (codeLength a)) fun r =>
      ∃ w, w.length ≤ poly c' (codeLength a) ∧ v ⟨a, coinBlock (m a) 0 r⟩ w) = coinProb (m a) (q a) := by
    rw [← coinProb_coinBlock ((Nat.le_add_right ..).trans (hc a)) (q a)]
    refine congrArg _ (funext fun r => propext (Iff.trans (exists_congr fun w => and_iff_right_of_imp fun h => ?_)
      (eq ⟨a, _⟩).symm))
    exact (short _ _ h).trans ((le a _ ((Tree.size_ofBits_le _).trans (by simp [coinBlock]))).trans
      ((Nat.le_add_left ..).trans (hc a)))
  exact ⟨_, c', verifier₂ (q := fun x w => v ⟨x.1, coinBlock (m x.1) 0 x.2⟩ w)
    (hv.pull (fun x : Σ _ : Σ _ : X, List Bool, List Bool => ⟨⟨x.1.1, coinBlock (m x.1.1) 0 x.1.2⟩, x.2⟩)
      ((PTree.self.fst.fst.node coins.weaken).node PTree.self.snd)),
    fun a h => (yes a h).trans (same a).ge, fun a h => (same a).le.trans (no a h)⟩

theorem InBP.compl (h : A.InBP C) : A.compl.InBP (co C) :=
  let ⟨q, c, hq, yes, no⟩ := h
  ⟨fun a r => ¬q a r, c, hq.not, fun a h => by rw [coinProb_not]; linarith [no a h],
    fun a h => by rw [coinProb_not]; linarith [yes a h]⟩

theorem InBPP.compl (h : A.InBPP) : A.compl.InBPP := inBPP_iff.2 (co_P ▸ (inBPP_iff.1 h).compl)
theorem ReducesTo.inBPP (h : A.ReducesTo B) (hB : B.InBPP) : A.InBPP := inBPP_iff.2 (h.inBP (inBPP_iff.1 hB))
theorem ReducesTo.inAM (h : A.ReducesTo B) (hB : B.InAM) : A.InAM := inAM_iff.2 (h.inBP (inAM_iff.1 hB))

/-- **Adleman's argument.** Once the error is small, one string of coins is right for all instances of a given length. -/
theorem InBP.separatedIn_withAdvice [Robust C] [Thresholds C] (h : A.InBP C) : A.SeparatedIn (withAdvice C) := by
  obtain ⟨q, m, hq, hm, error⟩ := h.amplified (t := fun a => codeLength a + 2) (by ptime)
  obtain ⟨c, hc⟩ := hm.pbound.le_poly_size
  let wrong (a : X) (r : List Bool) := a ∈ A.yes ∧ ¬q a r ∨ a ∈ A.no ∧ q a r
  have rare (a : X) : coinProb (poly c (codeLength a)) (wrong a) ≤ 1 / 2 ^ (codeLength a + 2) := by
    obtain ⟨yes, no⟩ := error a (poly c (codeLength a)) (hc a)
    by_cases hy : a ∈ A.yes
    · refine (coinProb_mono (G := fun r => ¬q a r) fun r _ h => h.elim (·.2) fun h => (A.disjoint a hy h.1).elim).trans ?_
      rw [coinProb_not]
      linarith [yes hy]
    by_cases hn : a ∈ A.no
    · exact (coinProb_mono fun r _ h => h.elim (fun h => (hy h.1).elim) (·.2)).trans (no hn)
    · rw [coinProb_eq_zero fun r h => h.elim (hy ·.1) (hn ·.1)]
      positivity
  have good (n : ℕ) : ∃ r : List Bool, r.length = poly c n ∧
      ¬∃ w : List Bool, w.length ≤ n ∧ ∃ a, (encode a = w ∧ codeLength a = n) ∧ wrong a r := by
    refine exists_not_of_coinProb_lt ((coinProb_exists_le (ε := 1 / 2 ^ (n + 2)) n fun w _ => ?_).trans_lt ?_)
    · by_cases code : ∃ a : X, encode a = w ∧ codeLength a = n
      · obtain ⟨a, rfl, rfl⟩ := code
        exact (coinProb_mono fun r _ ⟨a', eq, h⟩ => encode_injective eq.1 ▸ h).trans (rare a)
      · rw [coinProb_eq_zero fun r ⟨a, h, _⟩ => code ⟨a, h⟩]
        positivity
    · rw [mul_one_div, div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self _)
  choose τ length right using good
  refine ⟨fun a => q a (τ (codeLength a)), .of_advice τ ((((PBound.const 4).mul (PTime.self.poly c).pbound).add (.const 1)).of_le
    fun n => length n ▸ Tree.size_ofBits_le _) PTime.self.codeLength (hq.pull (fun a => ⟨a, τ (codeLength a)⟩) .self), ?_, ?_⟩
  · exact fun a h => not_not.1 fun k => right _ ⟨encode a, le_rfl, a, ⟨rfl, rfl⟩, .inl ⟨h, k⟩⟩
  · exact fun a h k => right _ ⟨encode a, le_rfl, a, ⟨rfl, rfl⟩, .inr ⟨h, k⟩⟩

/-! ## Merlin and Arthur -/

/-- A gap from `j / d` to `(j + 1) / d` suffices, and soundness is needed only against short witnesses. -/
theorem InMA.of_gap (q : X → List Bool → List Bool → Prop) {b m d j : X → ℕ}
    (hq : PDec (ext (ext enc fun _ : X => List Bool) fun _ => List Bool) fun x => q x.1.1 x.1.2 x.2) (hb : PTime enc b)
    (hm : PTime enc m) (hd : PTime enc d) (hj : PTime enc j) (pos : ∀ a, 0 < d a)
    (yes : ∀ a ∈ A.yes, ∃ w, w.length ≤ b a ∧ (j a + 1) / d a ≤ coinProb (m a) (q a w))
    (no : ∀ a ∈ A.no, ∀ w, w.length ≤ b a → coinProb (m a) (q a w) ≤ j a / d a) : A.InMA := by
  obtain ⟨q', hq', error⟩ := PIn.amplify (C := P) (q := fun x : Σ _ : X, List Bool => q x.1 x.2) hq.pIn hm.weaken hd.weaken
    hj.weaken (.const 2) fun x => pos x.1
  obtain ⟨c, hc⟩ := (show PTime enc fun a => 2 * d a ^ 2 * 2 * m a + b a by ptime).pbound.le_poly_size
  replace error (a w) := error ⟨a, w⟩ (poly c (codeLength a)) ((Nat.le_add_right ..).trans (hc a))
  refine ⟨_, c, verifier₂ (q := fun x r => x.2.length ≤ b x.1 ∧ q' x r) (.guard (by ptime) hq'), fun a h => ?_, fun a h w => ?_⟩
  · obtain ⟨w, short, often⟩ := yes a h
    exact ⟨w, short.trans ((Nat.le_add_left ..).trans (hc a)),
      (le_trans (by norm_num) ((error a w).1 often)).trans (coinProb_mono fun r _ h => ⟨short, h⟩)⟩
  · by_cases short : w.length ≤ b a
    · exact le_trans (coinProb_mono fun r _ h => h.2) (((error a w).2 (no a h w short)).trans (by norm_num))
    · exact (coinProb_eq_zero fun r h => short h.1).trans_le (by norm_num)

/-- The error can be made `2 ^ -t` without lengthening the witness. -/
theorem InMA.amplified (h : A.InMA) : ∃ b : X → ℕ, PTime enc b ∧ ∀ t : X → ℕ, PTime enc t →
    ∃ (q : X → List Bool → List Bool → Prop) (m : X → ℕ),
      (PDec (ext (ext enc fun _ : X => List Bool) fun _ => List Bool) fun x => q x.1.1 x.1.2 x.2) ∧ PTime enc m ∧
      (∀ a ∈ A.yes, ∃ w, w.length ≤ b a ∧ 1 - 1 / 2 ^ t a ≤ coinProb (m a) (q a w)) ∧
      ∀ a ∈ A.no, ∀ w, coinProb (m a) (q a w) ≤ 1 / 2 ^ t a := by
  obtain ⟨V, c, hV, yes, no⟩ := h
  have hb : PTime enc fun a : X => poly c (codeLength a) := PTime.self.codeLength.poly c
  refine ⟨_, hb, fun t ht => ?_⟩
  obtain ⟨q, hq, error⟩ := PIn.amplify (q := fun (x : Σ _ : X, List Bool) r => (x.1, x.2, r) ∈ V) (test₂ hV) hb.weaken
    (.const 3) (.const 1) ht.weaken fun _ => by decide
  exact ⟨fun a w => q ⟨a, w⟩, fun a => 2 * 3 ^ 2 * t a * poly c (codeLength a), pIn_P.1 hq, by ptime,
    fun a h => (yes a h).imp fun w h => ⟨h.1, (error ⟨a, w⟩ _ le_rfl).1 (le_trans (by norm_num) h.2)⟩,
    fun a h w => (error ⟨a, w⟩ _ le_rfl).2 ((no a h w).trans (by norm_num))⟩

theorem ReducesTo.inMA (h : A.ReducesTo B) (hB : B.InMA) : A.InMA := by
  obtain ⟨f, hf, yes, no⟩ := h
  obtain ⟨V, c, hV, yes', no'⟩ := hB
  have := hf.ptime
  exact .of_gap (fun a w r => (f a, w, r) ∈ V)
    (hV.pdec.pull _ (show PTime (ext (ext enc fun _ : X => List Bool) fun _ => List Bool) fun x => (f x.1.1, x.1.2, x.2) by ptime))
    (this.codeLength.poly c) (this.codeLength.poly c) (.const 3) (.const 1) (fun _ => by decide)
    (fun a h => (yes' _ (yes a h)).imp fun w h => ⟨h.1, le_trans (by norm_num) h.2⟩)
    fun a h w _ => (no' _ (no a h) w).trans (by norm_num)

theorem InNP.inMA (h : A.InNP) : A.InMA :=
  let ⟨V, c, hV, yes, no⟩ := h
  ⟨_, c, verifier₂ (q := fun x _ => (x.1, x.2) ∈ V) (test hV).weaken,
    fun a h => (yes a h).imp fun _ h => ⟨h.1, le_trans (by norm_num) (coinProb_eq_one fun _ => h.2).ge⟩,
    fun a h w => (coinProb_eq_zero fun _ => no a h w).trans_le (by norm_num)⟩

theorem InBPP.inMA (h : A.InBPP) : A.InMA :=
  let ⟨V, c, hV, yes, no⟩ := h
  ⟨_, c, verifier₂ (q := fun x r => (x.1, r) ∈ V) ((test hV).pull _ (ptree_ext.ext_map _)),
    fun a h => ⟨[], Nat.zero_le _, yes a h⟩, fun a h _ => no a h⟩

/-- With an error below the inverse of the number of witnesses, Arthur may toss his coins first. -/
theorem InMA.inAM (h : A.InMA) : A.InAM := by
  obtain ⟨b, hb, amplify⟩ := h.amplified
  obtain ⟨q, m, hq, hm, yes, no⟩ := amplify (fun a => b a + 3) (by ptime)
  refine inAM_iff.2 (.of_gap (fun a r => ∃ w, w.length ≤ b a ∧ q a w r)
    (PIn.exists_length_le (C := P) (q := fun (x : Σ _ : X, List Bool) w => q x.1 w x.2) hb.weaken
      (hq.pull (fun x : Σ _ : Σ _ : X, List Bool, List Bool => ⟨⟨x.1.1, x.2⟩, x.1.2⟩) (ptree_ext_swap (γ := fun _ => List Bool))).pIn)
    hm (.const 4) (.const 1) (fun _ => by decide) (fun a h => ?_) fun a h => ?_)
  · obtain ⟨w, short, often⟩ := yes a h
    refine le_trans ?_ (often.trans (coinProb_mono fun r _ h => ⟨w, short, h⟩))
    have : (1 : ℝ) / 2 ^ (b a + 3) ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two (by omega))
    push_cast
    linarith
  · refine (coinProb_exists_le _ fun w _ => no a h w).trans_eq ?_
    push_cast
    field_simp
    ring

/-- If an NP-hard problem is in coAM, then the polynomial hierarchy collapses. -/
theorem NPHard.PH_eq (h : A.NPHard) (hA : A.compl.InAM) : PH = SigmaP 3 :=
  PH_eq_of_coNP_subset_withAdvice (co_subset_comm.2 (h.subset (inAM_iff.1 hA).separatedIn_withAdvice.compl))

end PromiseProblem

open PromiseProblem

theorem P_subset_BPP : P ⊆ BPP := fun _ h => inBPP_iff.2 (separatedIn_ofSet.2 (mem_iff_pIn.1 h)).inBP
theorem BPP_subset_MA : BPP ⊆ MA := fun _ => InBPP.inMA
theorem NP_subset_MA : NP ⊆ MA := fun _ h => (inNP_iff.2 (separatedIn_ofSet.2 (mem_iff_pIn.1 h))).inMA
theorem MA_subset_AM : MA ⊆ AM := fun _ => InMA.inAM

theorem BPP_subset_withAdvice_P : BPP ⊆ withAdvice P :=
  fun _ h => Robust.mem (separatedIn_ofSet.1 (inBPP_iff.1 h).separatedIn_withAdvice)

theorem AM_subset_withAdvice_NP : AM ⊆ withAdvice NP :=
  fun _ h => Robust.mem (separatedIn_ofSet.1 (inAM_iff.1 h).separatedIn_withAdvice)

theorem PH_eq_of_NP_subset_coAM (h : NP ⊆ co AM) : PH = SigmaP 3 :=
  PH_eq_of_coNP_subset_withAdvice ((co_subset_comm.2 h).trans AM_subset_withAdvice_NP)

end Complexity
