import NoAdvice.Method.Negligible
import Foundations.Prob.Indist

/-! # The advantage of algorithms

`Advantage e ε μ ν` is the relation μ ≈[s, ε] ν of Three XORs with findable advice in place of arbitrary advice. A test
is one polynomial-time program together with a string of advice, and no algorithm finds a parameter and advice with
which the test does noticeably better than ε. The sizes of circuits have disappeared. In return, every map that is
applied must be computed, and every variable that is fixed must be drawn. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Filter

/-- A polynomial-time program that reads advice and a challenge. -/
structure Test : Type where
  run : Unif.Tree × Unif.Tree → Bool
  time : Total run

/-- The advantage of a test with the advice s. -/
def Test.gap {β : Type} [Coded β] (D : Test) (s : Unif.Tree) (μ ν : Law β) : ℝ :=
  |(μ.pr fun x => D.run (s, enc x)) - ν.pr fun x => D.run (s, enc x)|

theorem Test.gap_le_one {β : Type} [Coded β] (D : Test) (s : Unif.Tree) (μ ν : Law β) : D.gap s μ ν ≤ 1 :=
  close_one μ ν _

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {β γ Ξ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] {ε δ : α → ℝ} {μ ν π : ∀ a, Law (β a)}

/-- A decidable property is a test, whose advice is the code of the parameter. -/
theorem exists_test {T : ∀ a, β a → Prop} (h : PDec (ext e β) fun p => T p.1 p.2) :
    ∃ D : Test, ∀ a x, D.run (e a, enc x) ↔ T a x := by
  obtain ⟨G, hG, eq⟩ := exists_total h
  refine ⟨⟨fun p => decide (G (.node p.1 p.2) = enc true), .decide (.eq (hG.call (by ptime)) (.const _))⟩,
    fun a x => ?_⟩
  have : G (.node (e a) (enc x)) = _ := eq ⟨a, x⟩
  simp [this, enc_injective.eq_iff]

variable [HasInput α] [HasInput α']

/-- No algorithm finds a parameter a and a test that tells `μ a` from `ν a` with advantage noticeably above `ε a`. -/
def Advantage (e : α → Unif.Tree) (ε : α → ℝ) (μ ν : ∀ a, Law (β a)) : Prop :=
  ∀ D : Test, Negligible (ext e fun _ => Unif.Tree) fun p => D.gap p.2 (μ p.1) (ν p.1) - ε p.1

namespace Advantage

theorem of_close (h : ∀ a, Close (ε a) (μ a) (ν a)) : Advantage e ε μ ν :=
  fun _ => .of_nonpos fun p => sub_nonpos.2 (h p.1 _)

theorem symm (h : Advantage e ε μ ν) : Advantage e ε ν μ :=
  fun D => (h D).mono fun _ => sub_le_sub_right (abs_sub_comm ..).le _

theorem trans (h : Advantage e ε μ ν) (h' : Advantage e δ ν π) : Advantage e (fun a => ε a + δ a) μ π :=
  fun D => ((h D).add (h' D)).mono fun ⟨a, s⟩ => by
    have : D.gap s (μ a) (π a) ≤ D.gap s (μ a) (ν a) + D.gap s (ν a) (π a) := abs_sub_le ..
    dsimp only
    linarith

/-- The bound may be lowered by a negligible amount. -/
theorem mono_negligible (h : Advantage e ε μ ν) (le : Negligible e fun a => ε a - δ a) : Advantage e δ μ ν :=
  fun D => ((h D).add le.weaken).mono fun _ => (sub_add_sub_cancel ..).ge

theorem mono (h : Advantage e ε μ ν) (le : ∀ a, ε a ≤ δ a) : Advantage e δ μ ν :=
  h.mono_negligible (.of_nonpos fun a => sub_nonpos.2 (le a))

theorem congr {μ' ν' : ∀ a, Law (β a)} (h : Advantage e ε μ ν) (left : ∀ a, μ' a = μ a) (right : ∀ a, ν' a = ν a) :
    Advantage e ε μ' ν' := by
  rwa [funext left, funext right]

/-- The parameter may be computed from another one and from the input. -/
theorem computed (h : Advantage e ε μ ν) (φ : α' → α) (hφ : PTree (withInput e') fun a => e (φ a))
    (same : ∀ a, input (φ a) = input a := by intro; rfl) :
    Advantage e' (fun a => ε (φ a)) (fun a => μ (φ a)) fun a => ν (φ a) := fun D =>
  (h D).computed (fun p : Σ _ : α', Unif.Tree => ⟨φ p.1, p.2⟩)
    ((hφ.pull _ ptree_withInput_ext).node ptime_withInput_var) fun p => same p.1

theorem pull (h : Advantage e ε μ ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a) := by ptree)
    (same : ∀ a, input (φ a) = input a := by intro; rfl) :
    Advantage e' (fun a => ε (φ a)) (fun a => μ (φ a)) fun a => ν (φ a) :=
  h.computed φ (hφ.pull id ptree_withInput) same

/-- Post-processing. The new test gets the code of the parameter as further advice. -/
theorem map (h : Advantage e ε μ ν) (f : ∀ a, β a → γ a) (hf : PTime (ext e β) fun p => f p.1 p.2 := by ptime) :
    Advantage e ε (fun a => (μ a).map (f a)) fun a => (ν a).map (f a) := fun D => by
  obtain ⟨F, hF, eq⟩ := exists_total hf
  let D' : Test := ⟨fun p => D.run (p.1.snd, F (.node p.1.fst p.2)),
    D.time.call (PTime.pair (by ptime) (hF.call (by ptime)))⟩
  refine ((h D').pull (fun p : Σ _ : α, Unif.Tree => ⟨p.1, .node (e p.1) p.2⟩) (ptree_ext.node .self)).mono
    fun ⟨a, s⟩ => ?_
  have same (x : β a) : D'.run (.node (e a) s, enc x) = D.run (s, enc (f a x)) :=
    congrArg (fun y => D.run (s, y)) (eq ⟨a, x⟩)
  simp only [Test.gap, same, Law.pr_map, le_refl]

/-- Where a proof for circuits fixes the value of a random variable, the algorithm draws it. -/
theorem bind [∀ a, Nonempty (Ξ a)] {μ ν : ∀ a, Ξ a → Law (β a)} (hΞ : Coins e Ξ) (pos : ∀ a, 0 ≤ ε a)
    (h : Advantage (ext e Ξ) (fun p => ε p.1) (fun p => μ p.1 p.2) fun p => ν p.1 p.2) :
    Advantage e ε (fun a => (unif (Ξ a)).bind (μ a)) fun a => (unif (Ξ a)).bind (ν a) := fun D => by
  refine (Negligible.ex (Ξ := fun p : Σ _ : α, Unif.Tree => Ξ p.1)
    ((h D).swap (κ := fun _ => Unif.Tree)) hΞ.weaken fun q => ?bounded).mono fun ⟨a, s⟩ => ?_
  case bounded => exact (sub_le_self _ (pos _)).trans (D.gap_le_one ..)
  dsimp only
  rw [Law.ex_sub, Law.ex_const]
  rw [Test.gap, Law.pr_bind, Law.pr_bind]
  exact sub_le_sub_right ((unif (Ξ a)).abs_ex_sub_le (φ := fun ξ => (μ a ξ).pr fun x => D.run (s, enc x))
    (ψ := fun ξ => (ν a ξ).pr fun x => D.run (s, enc x)) (e := fun ξ => D.gap s (μ a ξ) (ν a ξ)) fun _ => le_rfl) _

/-- The hybrid argument. The step that the test notices is guessed. -/
theorem chain {H : ∀ a, ℕ → Law (β a)} {n : α → ℕ} (hn : PTime e n)
    (h : Advantage (ext e fun a => Fin (n a)) (fun p => ε p.1) (fun p => H p.1 p.2) fun p => H p.1 (p.2 + 1)) :
    Advantage e (fun a => n a * ε a) (fun a => H a 0) fun a => H a (n a) := fun D => by
  have steps : PTime (ext e fun _ => Unif.Tree) fun p => n p.1 := hn.weaken
  have each := ((h D).swap (κ := fun _ => Unif.Tree)).mul (steps.weaken (ι := fun p => Fin (n p.1))).pbound
  refine each.of_exists (.fin steps) ?_
  rintro ⟨a, s⟩ pos
  dsimp only at pos ⊢
  have sum (k : ℕ) :
      D.gap s (H a 0) (H a k) - k * ε a ≤ ∑ i ∈ Finset.range k, (D.gap s (H a i) (H a (i + 1)) - ε a) := by
    induction k with
    | zero => simp [Test.gap]
    | succ k ih =>
      have : D.gap s (H a 0) (H a (k + 1)) ≤ D.gap s (H a 0) (H a k) + D.gap s (H a k) (H a (k + 1)) := abs_sub_le ..
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  obtain ⟨i, mem, best⟩ := (Finset.range (n a)).exists_max_image (fun i => D.gap s (H a i) (H a (i + 1)) - ε a)
    (Finset.nonempty_iff_ne_empty.2 fun empty => (pos.trans_le (sum (n a))).ne' (by rw [empty, Finset.sum_empty]))
  exact ⟨⟨i, Finset.mem_range.1 mem⟩, (sum (n a)).trans ((Finset.sum_le_sum best).trans (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))⟩

/-- It is enough to treat the parameters that can be found. The condition need not be decidable. -/
theorem of_eventually {c : α → Prop} (often : ∀ᶠ a in findable e, c a ∨ Close (ε a) (μ a) (ν a))
    (h : Advantage (sub e c) (fun p => ε p.1) (fun p => μ p.1) fun p => ν p.1) : Advantage e ε μ ν := fun D => by
  have inside : ∀ᶠ q in findable (ext (ext e fun _ => Tree) fun _ => ℕ),
      c q.1.1 → q.2 * (D.gap q.1.2 (μ q.1.1) (ν q.1.1) - ε q.1.1) ≤ 1 :=
    eventually_findable.2 fun F => (eventually_findable.1 (h D) F).mono fun _ => Law.pr_mono _ fun _ ⟨q, hi, he, bad⟩ =>
      ⟨⟨⟨⟨q.1.1, (Classical.not_imp.1 bad).1⟩, q.1.2⟩, q.2⟩, hi, he, (Classical.not_imp.1 bad).2⟩
  refine (inside.and (eventually_pull often (·.1.1) (ptree_ext.pull _ ptree_ext))).mono fun q ⟨le, cases⟩ => ?_
  exact cases.elim le fun close =>
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.2 (close _))).trans zero_le_one

/-- Any property that is decided in polynomial time is a test. -/
theorem test (h : Advantage e ε μ ν) (T : ∀ a, β a → Prop) (hT : PDec (ext e β) fun p => T p.1 p.2 := by ptime) :
    Negligible e fun a => |(μ a).pr (T a) - (ν a).pr (T a)| - ε a := by
  obtain ⟨D, eq⟩ := exists_test hT
  refine ((h D).pull (fun a => ⟨a, e a⟩) (PTree.self.node .self)).mono fun a => ?_
  simp only [Test.gap, eq, le_refl]

end Advantage
end NoAdvice
