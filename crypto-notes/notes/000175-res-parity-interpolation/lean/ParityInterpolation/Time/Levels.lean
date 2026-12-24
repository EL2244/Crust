import ParityInterpolation.Time.Steps
import ParityInterpolation.Time.Recursion
import ParityInterpolation.Games.Exploring
import Shared.Complexity.Machines.Time

/-!
# Where the exponent 8 comes from (Section 3.5)

A level guesses `O(d⁴)` labels among `2 ^ O(d³)`, so apart from its calls it takes time polynomial in `2 ^ d⁷`. There are `d`
levels, so the top one takes time polynomial in `2 ^ d⁸`.
-/

noncomputable section

namespace ParityInterpolation

open Complexity

variable {α : Type} {e : α → Tree} {d : α → ℕ}

/-- `d` is known, and time `2 ^ O(d⁷)` counts as polynomial. -/
structure Affordable (e : α → Tree) (d : α → ℕ) : Prop where
  known : PTime e d
  two : ∀ a, 2 ≤ d a
  bound : PBound e fun a => 2 ^ d a ^ 7

/-- The weights in all calls are of the form `1 / k`, with `k` at most this number. -/
def weightBound (d : ℕ) : ℕ := 2 ^ (parameters d).D * batch d

namespace Affordable

variable (h : Affordable e d)
include h

theorem pull {α' : Type} {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Affordable e' fun a => d (φ a) :=
  ⟨h.known.pull φ hφ, fun _ => h.two _, h.bound.pull φ hφ⟩

theorem two_pow (c k : ℕ) (le : k ≤ 7 := by decide) : PTime e fun a => 2 ^ (c * d a ^ k) :=
  .powNat (.const 2) ((PTime.const c).mulNat (h.known.powConst k)) <| h.bound.two_pow_of_le_mul c fun a =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (h.two a)) le)

theorem shortLength : PTime e fun a => shortLength (d a) := (h.two_pow 32 1).congr fun _ => by rw [pow_one]; rfl

theorem batch : PTime e fun a => batch (d a) := (h.known.addNat (.const 2)).mulNat (h.two_pow 288 3)

theorem size : PTime e fun a => 2 ^ d a := (h.two_pow 1 1).congr fun _ => by simp

theorem questions : PTime e fun a => questions (d a) := h.size.succ.mulNat h.batch

theorem parameters : PTime e fun a => parameters (d a) := by
  have := h.known
  have := h.size
  have := h.two_pow 352 3
  polytime

theorem weightBound : PTime e fun a => weightBound (d a) :=
  .mulNat ((((PTime.const (2 ^ 2)).mulNat h.shortLength).mulNat (h.two_pow 704 3)).congr fun _ => by
    simp only [ParityInterpolation.parameters, ParityInterpolation.shortLength, pow_add]) h.batch

theorem listLength {i : α → ℕ} (hi : PTime e i) (le : ∀ a, i a ≤ d a) :
    PTime (ext e fun a => Fin (d a + 2)) fun p => listLength (d p.1) (i p.1) p.2.val :=
  .powNat h.shortLength.weaken (by ptime) ((h.two_pow 288 3).weaken.pbound.of_le fun p => listLength_le (h.two _) (le _) p.2)

/-- The number of guesses. -/
theorem guesses {n : α → ℕ} (le : ∀ a, n a ≤ (ParityInterpolation.parameters (d a)).N) :
    PBound e fun a => (n a + 1) ^ (ParityInterpolation.parameters (d a)).r :=
  (h.two_pow (353 * 144) 7).pbound.of_le fun a =>
    calc _ ≤ (2 ^ (353 * d a ^ 3)) ^ (144 * d a ^ 4) :=
        Nat.pow_le_pow_left ((le a).trans_lt <| Nat.pow_lt_pow_right one_lt_two <|
          Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (Nat.zero_lt_of_lt (h.two a)))) _
      _ = _ := by rw [← pow_mul]; congr 1; ring

end Affordable

/-- **One level** takes time `2 ^ O(d⁷)`, given an oracle for the level below. -/
theorem oTime_nextLevel {O : α → Tree → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {i n : α → ℕ} {A : ∀ a n, Solver (V a) (Fin (d a + 2)) (Fin n)} {I : ∀ a, Instance (V a) (Fin (n a))} (h : Affordable e d)
    (lower : Callable e O (fun a => weightBound (d a)) fun a => A a (n a))
    (upper : Callable e O (fun a => weightBound (d a)) fun a => A a (n a * (d a + 2)))
    (hV : Listed e V) (hi : PTime e i) (hn : PTime e n) (hI : PTime e I) (i_le : ∀ a, i a ≤ d a)
    (n_le : ∀ a, n a ≤ (parameters (d a)).N) : OTime e (fun a => nextLevel (d a) (i a) (A a) (n a) (I a)) O := by
  have hJ : PTime e fun a => d a + 2 := h.known.addNat (.const 2)
  have doubled := lower.doubleDepth (W₀ := fun a => 2 ^ (parameters (d a)).D) (T := fun a k => listLength (d a) (i a) k.val)
    (upper.renamed hV (.fin hJ) hn hJ) hV (.fin hn) hJ (.lam (.fin hJ) (h.listLength hi i_le)) fun a =>
      ⟨Nat.le_mul_of_pos_right _ (by unfold batch; positivity), fun k =>
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (listLength_le (h.two a) (i_le a) k))⟩
  have lengths : PTime e fun a (k : Fin (d a + 2)) => doubledLength (d a) (i a) k.val :=
    .lam (.fin hJ) ((h.shortLength.weaken.powConst 2).mulNat (h.listLength hi i_le))
  have raised := oTime_raiseQuotas (P := fun a => parameters (d a)) doubled hV (.fin hn) hI (.fin hJ) h.parameters lengths
    (h.guesses fun a => (Fintype.card_fin _).trans_le (n_le a))
  exact raised.apply (fun _ answer => answer.map merge) (.optionMap .var (ptime_merge h.known.weaken.weaken .var))

/-! ## All the levels -/

/-- What stays fixed during the recursion. -/
abbrev Setting := {p : Σ d, Arena (Number d) // 2 ≤ p.1}

abbrev Setting.code : Setting → Tree := paddedBy fun a => 2 ^ a.1.1 ^ 7

theorem Setting.affordable : Affordable Setting.code (·.1.1) := ⟨PTree.self.fst.fst, (·.2), (PTime.paddedBy_bound _).pbound⟩

/-- The arena is no larger than `2 ^ O(d⁷)`, because its positions are numbers and not names. -/
theorem Setting.size_code : PBound (fun a : Setting => enc (2 ^ a.1.1 ^ 7)) fun a => a.code.size := by
  let e (a : Setting) := enc (a.1.1, 2 ^ a.1.1 ^ 7)
  have h : Affordable e (·.1.1) := ⟨PTree.self.fst, (·.2), PTime.pbound PTree.self.snd⟩
  have := h.questions
  have arena : Bounded e fun a => (Number a.1.1 → Bool) × (Number a.1.1 → Bool → Number a.1.1) := by ptime
  have self : PBound (fun a : Setting => enc (2 ^ a.1.1 ^ 7)) fun a => 2 ^ a.1.1 ^ 7 := PTime.pbound PTree.self
  exact ((h.known.size.pair (arena.psize fun a => (a.1.2.owner, a.1.2.child))).pair h.bound.size_enc_nat).pull_of_size id <|
    (self.of_le fun a => (Nat.le_self_pow (by decide) a.1.1).trans Nat.lt_two_pow_self.le).size_enc_nat.pair self.size_enc_nat

/-- The instances on which level `i` is called. -/
abbrev Setting.Argument (a : Setting) (i : ℕ) := {x : Σ n, Instance (Number a.1.1) (Fin n) //
  x.1 * (a.1.1 + 2) ^ i ≤ (parameters a.1.1).N ∧ x.2.SimpleWeights (weightBound a.1.1)}

theorem Setting.Argument.labels_le {a : Setting} {i : ℕ} (x : a.Argument i) : x.1.1 ≤ (parameters a.1.1).N :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))).trans x.2.1

def Setting.result (a : Setting) (i : ℕ) (x : a.Argument i) : Answer (Fin (a.1.1 + 2)) (Fin x.1.1) :=
  level a.1.1 a.1.2 i x.1.1 x.1.2

/-- All arguments and results have length `2 ^ O(d⁷)`. -/
theorem Setting.short : ∃ b, PBound Setting.code b ∧
    ∀ (a : Setting) i (x : a.Argument i), (enc x).size ≤ b a ∧ (enc (a.result i x)).size ≤ b a := by
  let e := ext Setting.code fun a => Fin ((parameters a.1.1).N + 1)
  have h : Affordable e (·.1.1.1) := Setting.affordable.pull Sigma.fst ptree_ext
  have hn : PTime e (·.2.val) := PTree.self.snd
  obtain ⟨b₁, h₁, le₁⟩ := smallIf_simpleWeights (V := fun p => Number p.1.1.1)
    (Listed.fin ((PTime.const 2).mulNat h.questions).succ) (.fin hn) h.weightBound
  obtain ⟨b₂, h₂, le₂⟩ : Bounded e fun p => Answer (Fin (p.1.1.1 + 2)) (Fin p.2.val) :=
    .option (.pi (.fin (h.known.addNat (.const 2))) (.finset (.fin hn.weaken)))
  have hN : PTime Setting.code fun a => (parameters a.1.1).N := Setting.affordable.two_pow 352 3
  obtain ⟨b, hb, le⟩ := (((hn.size.add h₁).add (.const 1)).add h₂).exists_forall_le (Listed.fin hN.succ).bounded
  refine ⟨b, hb, fun a i x => ?_⟩
  let p : Σ a : Setting, Fin ((parameters a.1.1).N + 1) := ⟨a, x.1.1, Nat.lt_succ_of_le x.labels_le⟩
  exact ⟨(Nat.le_add_right_of_le (Nat.succ_le_succ (Nat.add_le_add_left (le₁ p x.1.2 x.2.2) _))).trans (le p),
    (Nat.le_add_left_of_le (le₂ p _)).trans (le p)⟩

theorem Setting.step : OTime (Call.code Setting.code)
    (fun p : Call (fun a : Setting => a.1.1) Setting.result => p.a.result (p.i + 1) p.argument) Call.oracle := by
  let C := Call (fun a : Setting => a.1.1) Setting.result
  have h : Affordable (Call.code Setting.code) fun p : C => p.a.1.1 := Setting.affordable.pull Call.a PTree.self.fst
  have ask {n : C → ℕ} (hn : PTime (Call.code Setting.code) n) (le : ∀ p, n p ≤ p.argument.1.1 * (p.a.1.1 + 2)) :
      Callable (Call.code Setting.code) Call.oracle (fun p : C => weightBound p.a.1.1) fun p =>
        level p.a.1.1 p.a.1.2 p.i (n p) := by
    have few (p : C) : n p * (p.a.1.1 + 2) ^ p.i ≤ (parameters p.a.1.1).N :=
      (Nat.mul_le_mul_right _ (le p)).trans (by rw [mul_assoc, ← pow_succ']; exact p.argument.2.1)
    exact Callable.of_oracle (.fin (h.known.addNat (.const 2))) hn fun p I simple => p.correct ⟨⟨n p, I⟩, few p, simple⟩
  have hn : PTime (Call.code Setting.code) fun p : C => p.argument.1.1 := PTree.self.snd.snd.fst
  exact oTime_nextLevel (A := fun p : C => level p.a.1.1 p.a.1.2 p.i) (i := Call.i) (I := fun p : C => p.argument.1.2) h
    (ask hn fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (ask (hn.mulNat (h.known.addNat (.const 2))) fun _ => le_rfl)
    (Listed.fin ((PTime.const 2).mulNat h.questions).succ) PTree.self.snd.fst hn PTree.self.snd.snd.snd
      (·.lt.le) (·.argument.labels_le)

theorem affordable_of_bound (hd : PTime e d) (two : ∀ a, 2 ≤ d a) (time : PBound e fun a => 2 ^ d a ^ 8) : Affordable e d :=
  ⟨hd, two, time.two_pow_of_le fun a => Nat.pow_le_pow_right (Nat.zero_lt_of_lt (two a)) (by decide)⟩

/-- **The running time in Proposition 6.3.** The top level takes time `2 ^ O(d⁸)`, on arenas of the size that a phase
uses and with weights of the form `1 / k`. -/
theorem ptime_level {n : α → ℕ} {G : ∀ a, Arena (Number (d a))} {I : ∀ a, Instance (Number (d a)) (Fin (n a))} (hd : PTime e d)
    (two : ∀ a, 2 ≤ d a) (time : PBound e fun a => 2 ^ d a ^ 8) (hG : PTime e G) (hn : PTime e n) (hI : PTime e I)
    (labels : ∀ a, n a * (d a + 2) ^ d a ≤ (parameters (d a)).N) (simple : ∀ a, (I a).SimpleWeights (weightBound (d a))) :
    PTime e fun a => level (d a) (G a) (d a) (n a) (I a) := by
  let setting (a : α) : Setting := ⟨⟨d a, G a⟩, two a⟩
  obtain ⟨b, hb, short⟩ := Setting.short
  have padding : PTime e fun a => 2 ^ d a ^ 7 := ((affordable_of_bound hd two time).two_pow 1 7).congr fun _ => by rw [one_mul]
  refine ptime_of_levels Setting.result Setting.affordable.known hb short ?_ Setting.step setting
    ((PTree.node hd hG).node padding)
    (x := fun a => ⟨⟨n a, I a⟩, labels a, simple a⟩) (PTree.node hn hI) ?_
  · exact ptime_oneMove (e := ext Setting.code (·.Argument 0)) (d := (·.1.1.1)) (G := (·.1.1.2)) (I := (·.2.1.2))
      PTree.self.fst.fst.fst PTree.self.fst.fst.snd PTree.self.snd.snd
  · obtain ⟨c, le⟩ := (Setting.size_code.add (.const 1)).exists_le_pow fun a =>
      Nat.le_self_pow (Nat.pow_pos (Nat.zero_lt_of_lt a.2)).ne' 2
    refine (time.pow c).of_le fun a => (Nat.pow_le_pow_left (le (setting a)) _).trans_eq ?_
    simp only [setting, ← pow_mul]
    congr 1
    ring

end ParityInterpolation
