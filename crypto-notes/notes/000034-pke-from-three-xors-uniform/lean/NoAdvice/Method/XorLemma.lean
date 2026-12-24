import NoAdvice.Method.Levin
import NoAdvice.Method.Secure
import Foundations.PolyTime.Calculus.Finset

/-! # Amplifying without advice

The advice in Levin's proof consists of solved problems and two small numbers, so an algorithm can draw it. This gives
the XOR lemma for algorithms. As usual, it follows that the sum of many weak generators is a strong one. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif Finset

theorem corr_eq {Ω β : Type} [Finite Ω] [Nonempty Ω] (X : Ω → β) (b : Ω → F2) (C : β → F2) :
    corr X b C = 2 * ((unif Ω).pr fun ω => C (X ω) = b ω) - 1 := by
  rw [corr, Law.ex_sign_add, Law.pr_not]
  ring

variable {α : Type} {e : α → Unif.Tree} {β Ω : α → Type} [∀ a, Coded (β a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  {θ ε : α → ℝ} {X : ∀ a, Ω a → β a} {b : ∀ a, Ω a → F2} {ν M : α → ℕ}

theorem Levin.coins_advice [∀ a, Coded (Ω a)] (hΩ : Coins e Ω) (hν : PTime e ν) (hM : PTime e M) :
    Coins e fun a => Levin.Advice (Ω a) (ν a) (M a) := by ptime

theorem Levin.ptime_predictor [∀ a, Coded (Ω a)] {D : ∀ a, (Fin (ν a) → β a) → F2}
    {s : ∀ a, Levin.Advice (Ω a) (ν a) (M a)} {x : ∀ a, β a} (hν : PTime e ν) (hM : PTime e M)
    (hX : PTime (ext e Ω) fun p => X p.1 p.2) (hb : PTime (ext e Ω) fun p => b p.1 p.2)
    (hD : PTime (ext e fun a => Fin (ν a) → β a) fun p => D p.1 p.2) (hs : PTime e s) (hx : PTime e x) :
    PTime e fun a => Levin.predictor (X a) (b a) (D a) (s a) (x a) := by
  unfold Levin.predictor Levin.vote Levin.trial Levin.mix
  ptime

/-- The bit that a test outputs. -/
def Test.guess {β : Type} [Coded β] (D : Test) (s : Unif.Tree) (x : β) : F2 := if D.run (s, enc x) then 1 else 0

@[ptime] theorem Test.ptime_guess (D : Test) {s : α → Unif.Tree} {x : ∀ a, β a} (hs : PTime e s) (hx : PTime e x) :
    PTime e fun a => D.guess (s a) (x a) :=
  PTime.ite (.eq (D.time.call (x := fun a => (s a, enc (x a))) (PTree.node hs hx)) (.const true)) (.const 1) (.const 0)

variable [HasInput α]

/-- A bit is unpredictable if the two pairs look like one and the same thing. -/
theorem Unpredictable.of_secure (μ : ∀ a, Law (β a × F2))
    (h : ∀ t, Secure e (fun a => law fun ω => (X a ω, b a ω + t)) μ) :
    Unpredictable e X b := by
  simpa only [Unpredictable, add_zero] using (h 0).trans (h 1).symm

/-- No algorithm finds a test whose correlation with the bit b is noticeably above θ. -/
def HardToGuess (e : α → Unif.Tree) (θ : α → ℝ) (X : ∀ a, Ω a → β a) (b : ∀ a, Ω a → F2) : Prop :=
  ∀ D : Test, Negligible (ext e fun _ => Unif.Tree) fun p => |corr (X p.1) (b p.1) (D.guess p.2)| - θ p.1

namespace HardToGuess

theorem pull {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} (h : HardToGuess e θ X b) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a) := by ptree) (same : ∀ a, input (φ a) = input a := by intro; rfl) :
    HardToGuess e' (fun a => θ (φ a)) (fun a => X (φ a)) fun a => b (φ a) := fun D =>
  (h D).pull (fun p : Σ _ : α', Unif.Tree => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => Unif.Tree) fun p => same p.1

/-- Every polynomial-time map is a test. -/
theorem test (h : HardToGuess e θ X b) (C : ∀ a, β a → F2) (hC : PTime (ext e β) fun p => C p.1 p.2 := by ptime) :
    Negligible e fun a => |corr (X a) (b a) (C a)| - θ a := by
  obtain ⟨D, eq⟩ := exists_test (e := e) (T := fun a x => C a x = 1) (.eq hC (.const 1))
  refine ((h D).pull (fun a => ⟨a, e a⟩) (PTree.self.node .self)).mono fun a => le_of_eq ?_
  have same : C a = D.guess (e a) := funext fun x => by
    rcases F2.eq_zero_or_one (C a x) with h | h <;> simp [Test.guess, eq, h]
  rw [same]

/-- The rule (Image). With coins ξ, a problem is turned into another one, whose answer differs by a function of ξ. -/
theorem image {γ Ξ Ω' : α → Type} [∀ a, Coded (γ a)] [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
    [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)] {X' : ∀ a, Ω' a → γ a} {b' : ∀ a, Ω' a → F2} (h : HardToGuess e θ X b)
    (pos : ∀ a, 0 ≤ θ a) (Φ : ∀ a, Ξ a → β a → γ a) (s : ∀ a, Ξ a → F2)
    (same : ∀ a, (law fun p : Ξ a × Ω a => (Φ a p.1 (X a p.2), b a p.2 + s a p.1)) = law fun ω => (X' a ω, b' a ω))
    (hΞ : Coins e Ξ := by ptime)
    (hΦ : PTime (ext (ext e Ξ) fun p => β p.1) fun q => Φ q.1.1 q.1.2 q.2 := by ptime) :
    HardToGuess e θ X' b' := fun D => by
  have each := (h.pull (e' := ext (ext e fun _ => Tree) fun p => Ξ p.1) (·.1.1)).test
    fun q x => D.guess q.1.2 (Φ q.1.1 q.2 x)
  refine (each.ex hΞ.weaken fun q => (sub_le_self _ (pos q.1.1)).trans (abs_corr_le ..)).mono fun ⟨a, t⟩ => ?_
  have eq := congrArg (fun μ : Law (γ a × F2) => μ.ex fun y => F2.sign (D.guess t y.1 + y.2)) (same a)
  dsimp only
  rw [Law.ex_sub, Law.ex_const, show corr (X' a) (b' a) (D.guess t) = _ from eq.symm.trans (ex_unif_pair _)]
  refine sub_le_sub_right (abs_ex_le _ fun ξ => le_of_eq ?_) _
  simp only [LinearMap.pi_apply, Law.ex_pure, ← add_assoc, F2.sign_add _ (s a ξ), mul_comm _ (F2.sign (s a ξ)),
    Law.ex_const_mul, abs_mul, F2.abs_sign, one_mul, corr]

/-- A bound on the probability of a right guess is enough, because a test can be negated. -/
theorem of_pr (h : ∀ D : Test, Negligible (ext e fun _ => Unif.Tree) fun p =>
    ((unif (Ω p.1)).pr fun ω => D.guess p.2 (X p.1 ω) = b p.1 ω) - (1 + θ p.1) / 2) : HardToGuess e θ X b := fun D => by
  let D' : Test := ⟨fun p => !D.run p, PTime.app (fun _ => not) _ (.const not) D.time⟩
  refine (Filter.Eventually.and ((h D).mul (.const 2)) ((h D').mul (.const 2))).mono fun ⟨⟨a, s⟩, k⟩ ⟨h, h'⟩ => ?_
  have flip (x : β a) (c) : D'.guess s x = c ↔ ¬D.guess s x = c :=
    (by decide : ∀ (b : Bool) (c : F2), (if !b then 1 else 0) = c ↔ ¬(if b then 1 else 0) = c) _ _
  simp only [flip, Law.pr_not, Nat.cast_ofNat] at h h'
  dsimp only
  rw [corr_eq]
  rcases abs_choice (2 * ((unif (Ω a)).pr fun ω => D.guess s (X a ω) = b a ω) - 1) with eq | eq <;> rw [eq] <;> linarith

/-- **The XOR lemma for algorithms** (Lemma 9.3(a)). -/
theorem sum [∀ a, Coded (Ω a)] (h : HardToGuess e θ X b) (range : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (hν : PTime e ν)
    (hΩ : Coins e Ω := by ptime) (hX : PTime (ext e Ω) fun p => X p.1 p.2 := by ptime)
    (hb : PTime (ext e Ω) fun p => b p.1 p.2 := by ptime) :
    HardToGuess e (fun a => θ a ^ ν a) (fun a (ω : Fin (ν a) → Ω a) l => X a (ω l)) fun a ω => ∑ l, b a (ω l) := by
  intro D
  -- The parameter holds the advice of D and a number k. The votes are counted to within 1/2νk.
  let M (p : Σ _ : (Σ _ : α, Unif.Tree), ℕ) : ℕ := 2 * ν p.1.1 * p.2 + 1
  have hM : PTime (ext (ext e fun _ => Tree) fun _ => ℕ) M := by unfold M; ptime
  have single := (h.pull
    (e' := ext (ext (ext e fun _ => Tree) fun _ => ℕ) fun p => Levin.Advice (Ω p.1.1) (ν p.1.1) (M p))
    (·.1.1.1)).test (fun q => Levin.predictor (X q.1.1.1) (b q.1.1.1) (D.guess q.1.1.2) q.2)
      (by ptime [Levin.ptime_predictor])
  have positive : Negligible
      (ext (ext (ext e fun _ => Tree) fun _ => ℕ) fun p => Levin.Advice (Ω p.1.1) (ν p.1.1) (M p))
      fun q => excess (θ q.1.1.1) (corr (X q.1.1.1) (b q.1.1.1)
        (Levin.predictor (X q.1.1.1) (b q.1.1.1) (D.guess q.1.1.2) q.2)) :=
    Filter.Eventually.mono single fun q le => by
      simp only [excess, max_def]
      split_ifs
      exacts [by simp, le]
  have mean := positive.ex (Levin.coins_advice hΩ.weaken.weaken hν.weaken.weaken hM)
    fun q => max_le ((sub_le_self _ (range _).1).trans (abs_corr_le ..)) zero_le_one
  refine (mean.eventually_le (N := fun p => 2 * p.2 * ((ν p.1.1 + 1) * (M p ^ 2 + 2)))
    (pbound_withInput (PTime.pbound (by ptime)))).mono fun p small => ?_
  have levin := mul_le_mul_of_nonneg_left (Levin.abs_corr_sum_le (ν := ν p.1.1) (M := M p) (X p.1.1) (b p.1.1)
    (D.guess p.1.2) (range p.1.1).1 (range p.1.1).2 (Nat.succ_pos _)) (Nat.cast_nonneg p.2)
  have error : (p.2 : ℝ) * (ν p.1.1 / M p) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < M p from Nat.cast_pos.2 (Nat.succ_pos _))]
    push_cast [M]
    linarith
  rw [Nat.cast_mul (2 * p.2), Nat.cast_mul 2] at small
  dsimp only at small ⊢
  generalize (((ν p.1.1 + 1) * (M p ^ 2 + 2) : ℕ) : ℝ) = N at small levin
  norm_num at small
  nlinarith

/-- A bit that is hard to guess is hard to tell from its negation. -/
theorem advantage (h : HardToGuess e θ X b) :
    Advantage e θ (fun a => law fun ω => (X a ω, b a ω)) fun a => law fun ω => (X a ω, b a ω + 1) := fun D => by
  classical
  have fixed (c : F2) := (h.pull (e' := ext e fun _ => Unif.Tree) Sigma.fst).test fun p x => D.guess p.2 (x, c)
  refine (Filter.Eventually.and (fixed 0) (fixed 1)).mono fun ⟨⟨a, s⟩, k⟩ ⟨h₀, h₁⟩ => ?_
  have split : 2 * D.gap s (law fun ω => (X a ω, b a ω)) (law fun ω => (X a ω, b a ω + 1)) =
      |corr (X a) (b a) (fun x => D.guess s (x, (1 : F2))) - corr (X a) (b a) fun x => D.guess s (x, (0 : F2))| := by
    rw [Test.gap, ← abs_two, ← abs_mul, pr_law, pr_law, Law.pr_eq, Law.pr_eq, corr, corr, ← Law.ex_sub, ← Law.ex_sub,
      ← Law.ex_const_mul]
    refine congrArg (fun f => |(unif (Ω a)).ex f|) (funext fun ω => ?_)
    rcases F2.eq_zero_or_one (b a ω) with h | h <;>
      simp only [h, Test.guess, F2.sign_add, zero_add, CharTwo.add_self_eq_zero] <;> split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_left (split.trans_le (abs_sub _ _)) (Nat.cast_nonneg k)
  dsimp only at h₀ h₁ ⊢
  nlinarith

theorem unpredictable (h : HardToGuess e θ X b) (small : Negligible e θ) : Unpredictable e X b :=
  h.advantage.secure small

/-- It is hard to tell from a fresh bit too. -/
theorem advantage_fresh (h : HardToGuess e θ X b) (pos : ∀ a, 0 ≤ θ a) :
    Advantage e θ (fun a => law fun ω => (X a ω, b a ω)) fun a => law fun p : Ω a × F2 => (X a p.1, p.2) := fun D =>
  (h.advantage D).mono fun ⟨a, s⟩ => sub_le_sub_right (by
    dsimp only
    rw [Test.gap, Test.gap, ← law_comp_snd (fun ω => law_add_left (b a ω)) fun p : Ω a × F2 => (X a p.1, p.2),
      law_prod',
      Law.pr_bind, ex_unif_F2]
    simp only [add_zero]
    generalize Law.pr (law fun ω => (X a ω, b a ω)) _ = x
    generalize Law.pr (law fun ω => (X a ω, b a ω + 1)) _ = y
    have := abs_le.1 (le_refl |x - y|)
    exact abs_le.2 ⟨by linarith, by linarith⟩) _

end HardToGuess

/-! ## Generators -/

variable {Y : ∀ a, Ω a → V (M a)}

/-- The first p bits of y, followed by those of z. -/
def splice {M : ℕ} (p : ℕ) (y z : V M) : V M := fun i => if i.1 < p then y i else z i

/-- A string whose next bit is always hard to guess is pseudorandom. -/
theorem advantage_of_next_bit (hM : PTime e M) (pos : ∀ a, 0 ≤ θ a)
    (h : HardToGuess (ext e fun a => Fin (M a)) (fun p => θ p.1) (fun p ω => (X p.1 ω, splice p.2 (Y p.1 ω) 0))
      fun p ω => Y p.1 ω p.2) :
    Advantage e (fun a => M a * θ a) (fun a => law fun ω => (X a ω, Y a ω))
      fun a => law fun p : Ω a × V (M a) => (X a p.1, p.2) := by
  refine (Advantage.chain
    (H := fun a p => law fun ω : Ω a × V (M a) => (X a ω.1, splice p (Y a ω.1) ω.2)) hM ?_).symm.congr
    (fun a => (law_fst (Ξ := V (M a)) _).symm.trans
      (law_congr fun ω => Prod.ext rfl (funext fun i => (ite_eq_left i.2).symm)))
    fun _ => rfl
  let fill (p : Σ a, Fin (M a)) (z : V (M p.1)) (x : (β p.1 × V (M p.1)) × F2) : β p.1 × V (M p.1) :=
    (x.1.1, splice p.2 x.1.2 (Function.update z p.2 x.2))
  refine (Advantage.bind (Ξ := fun p : Σ a, Fin (M a) => V (M p.1)) (ε := fun p => θ p.1)
    (μ := fun p z => law fun ω => fill p z ((X p.1 ω, splice p.2 (Y p.1 ω) 0), Y p.1 ω p.2))
    (ν := fun p z => law fun ω : Ω p.1 × F2 => fill p z ((X p.1 ω.1, splice p.2 (Y p.1 ω.1) 0), ω.2))
    (by ptime) (fun _ => pos _) (((h.advantage_fresh fun _ => pos _).pull
      (e' := ext (ext e fun a => Fin (M a)) fun p => V (M p.1)) Sigma.fst).map (fun q => fill q.1 q.2)
        (by unfold fill splice; ptime))).symm.congr ?_ ?_
  · rintro ⟨a, p⟩
    rw [law_prod', unif_bind_update p]
    refine Law.bind_congr _ fun z => Eq.trans ?_ (law_prod' _).symm
    exact Law.bind_congr _ fun c => law_congr fun ω => Prod.ext rfl (funext fun i => by
      by_cases lt : i.1 < p.1 <;> simp only [fill, splice, lt, ite_true, ite_false])
  · rintro ⟨a, p⟩
    refine (law_prod' _).trans (Law.bind_congr _ fun z => law_congr fun ω => Prod.ext rfl (funext fun i => ?_))
    by_cases same : i = p
    · simp [fill, splice, same]
    · have : i.1 < p.1 + 1 ↔ i.1 < p.1 := by have := mt Fin.ext same; omega
      by_cases lt : i.1 < p.1 <;> simp only [fill, splice, this, lt, ite_true, ite_false, Function.update_of_ne same]

/-- Conversely, the next bit of a pseudorandom string is hard to guess. -/
theorem Advantage.next_bit [∀ a, Finite (β a)] [∀ a, Nonempty (β a)] (hM : PTime e M)
    (h : Advantage e ε (fun a => law fun ω => (X a ω, Y a ω)) fun a => unif (β a × V (M a))) :
    HardToGuess (ext e fun a => Fin (M a)) (fun p => 2 * ε p.1) (fun p ω => (X p.1 ω, splice p.2 (Y p.1 ω) 0))
      fun p ω => Y p.1 ω p.2 := fun D => by
  refine (((h.pull (e' := ext (ext e fun a => Fin (M a)) fun _ => Unif.Tree) (·.1.1)).test
    (fun q x => D.guess q.2 (x.1, splice q.1.2 x.2 0) = x.2 q.1.2) (by unfold splice; ptime)).mul (.const 2)).mono
    fun ⟨⟨a, p⟩, s⟩ => ?_
  have half : ((unif (β a × V (M a))).pr fun x => D.guess s (x.1, splice p x.2 0) = x.2 p) = 1 / 2 := by
    have blind (y : V (M a)) (c) : splice p (Function.update y p c) 0 = splice p y 0 := funext fun i => by
      by_cases same : i = p <;> simp [splice, same]
    rw [← law_id, (isPart_update p).snd.law_eq, Law.pr_bind]
    simp only [pr_law, blind, Function.update_self, eq_comm (a := Test.guess ..), pr_unif_eq]
    simp
  dsimp only
  rw [half, corr_eq, pr_law]
  generalize Law.pr _ _ = x
  have := abs_le.1 (le_refl |x - 1 / 2|)
  have : |2 * x - 1| ≤ 2 * |x - 1 / 2| := abs_le.2 ⟨by linarith, by linarith⟩
  push_cast
  linarith

/-- The next bit of a sum of strings is the sum of their next bits. -/
theorem HardToGuess.sum_of_copies [∀ a, Coded (Ω a)] [∀ a, Finite (β a)] [∀ a, Nonempty (β a)]
    (h : HardToGuess (ext e fun a => Fin (M a)) (fun p => θ p.1) (fun p ω => (X p.1 ω, splice p.2 (Y p.1 ω) 0))
      fun p ω => Y p.1 ω p.2) (range : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (uniform : ∀ a, law (X a) = unif (β a)) (hM : PTime e M) (hν : PTime e ν) (hΩ : Coins e Ω := by ptime)
    (hX : PTime (ext e Ω) fun p => X p.1 p.2 := by ptime) (hY : PTime (ext e Ω) fun p => Y p.1 p.2 := by ptime) :
    Advantage e (fun a => M a * θ a ^ ν a)
      (fun a => law fun ω : Fin (ν a) → Ω a => (fun l => X a (ω l), ∑ l, Y a (ω l)))
      fun a => unif ((Fin (ν a) → β a) × V (M a)) := by
  have bits := h.sum (ν := fun p => ν p.1) (fun p => range p.1) hν.weaken (by ptime) (by unfold splice; ptime)
  refine (advantage_of_next_bit (X := fun a (ω : Fin (ν a) → Ω a) l => X a (ω l)) (Y := fun a ω => ∑ l, Y a (ω l)) hM
    (fun a => pow_nonneg (range a).1 _) fun D => ?_).congr (fun _ => rfl)
    fun a => (law_pair_unif (law_pi_unif fun _ => uniform a) fun _ => law_id).symm
  refine ((bits.pull (e' := ext (ext e fun a => Fin (M a)) fun _ => Unif.Tree) Sigma.fst).test
    fun q x => D.guess q.2 (fun l => (x l).1, fun i => ∑ l, (x l).2 i)).mono fun ⟨⟨a, p⟩, s⟩ => le_of_eq ?_
  have linear (ω : Fin (ν a) → Ω a) : splice p (∑ l, Y a (ω l)) 0 = fun i => ∑ l, splice p (Y a (ω l)) 0 i :=
    funext fun i => by by_cases lt : i.1 < p.1 <;> simp only [splice, lt, ite_true, ite_false] <;> simp
  simp only [corr, linear, Finset.sum_apply]

/-- **The sum of ν weak generators is a strong one** (Lemma 9.3(b)). Each copy has its own public string X. -/
theorem Advantage.sum_of_copies [∀ a, Coded (Ω a)] [∀ a, Finite (β a)] [∀ a, Nonempty (β a)]
    (h : Advantage e (fun _ => 1 / 4) (fun a => law fun ω => (X a ω, Y a ω)) fun a => unif (β a × V (M a)))
    (uniform : ∀ a, law (X a) = unif (β a)) (hM : PTime e M) (hν : PTime e ν) (hΩ : Coins e Ω := by ptime)
    (hX : PTime (ext e Ω) fun p => X p.1 p.2 := by ptime) (hY : PTime (ext e Ω) fun p => Y p.1 p.2 := by ptime) :
    Advantage e (fun a => M a * (1 / 2) ^ ν a)
      (fun a => law fun ω : Fin (ν a) → Ω a => (fun l => X a (ω l), ∑ l, Y a (ω l)))
      fun a => unif ((Fin (ν a) → β a) × V (M a)) :=
  ((h.next_bit hM).sum_of_copies (θ := fun _ => 2 * (1 / 4)) (fun _ => by norm_num) uniform hM hν hΩ hX hY).mono
    fun _ => by norm_num

end NoAdvice
