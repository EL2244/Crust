import NoAdvice.Method.Budget
import Foundations.Prob.Hoeffding
import Foundations.Prob.Sample
import Foundations.PolyTime.Calculus.Finset

/-! # Finding advice by experiment

So far, advice has been found only with noticeable probability, and from the adversary's security parameter. An inverter
has to succeed almost always, and it is told only the key length. So it runs the finder many times, for all the security
parameters that it can afford, and lets the results compete on practice problems. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif Finset

/-- An event of probability 1/k is missed in kJ trials with probability at most 2^-J. -/
theorem one_sub_pow_le_half_pow {p : ℝ} {k : ℕ} (le : p ≤ 1) (often : 1 ≤ k * p) (J : ℕ) :
    (1 - p) ^ (k * J) ≤ 1 / 2 ^ J := by
  have pos : 0 ≤ p := by
    by_contra neg
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (not_le.1 neg).le]
  have bound (n : ℕ) : (1 - p) ^ n * (1 + n * p) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ ih
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.2 le) n)
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg pos pos), mul_nonneg pos pos]
  have nonneg := pow_nonneg (sub_nonneg.2 le) k
  rw [pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ nonneg (by nlinarith [bound k]) J

theorem exists_of_pr_pos {β : Type} {μ : Law β} {E : β → Prop} (h : 0 < μ.pr E) : ∃ x, E x :=
  Classical.byContradiction fun none => h.ne' (pr_eq_zero _ (not_exists.1 none))

variable {α : Type} {e : α → Unif.Tree}

/-- A least value among polynomially many is found by trying them all. -/
theorem exists_argmin {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Nonempty (ι a)] (f : ∀ a, ι a → ℕ)
    (hι : Listed e ι) (hf : PTime (ext e ι) fun p => f p.1 p.2) :
    ∃ best : ∀ a, ι a, PTime e best ∧ ∀ a i, f a (best a) ≤ f a i :=
  PDec.exists_ptime (p := fun a i => ∀ j, f a i ≤ f a j) hι (by ptime) fun a => by
    have := Fintype.ofFinite (ι a)
    obtain ⟨i, -, least⟩ := univ.exists_min_image (f a) univ_nonempty
    exact ⟨i, fun j => least j (mem_univ j)⟩

/-- **Selection** (Lemma 9.2). Suppose that one candidate in k wins a practice problem with probability θ + 1/k. Draw
many candidates and keep the one that loses least often in an experiment. It almost surely wins with probability θ. -/
theorem exists_selection {Ξ Ω : α → Type} [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
    [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] (win : ∀ a, Ξ a → Ω a → Prop) {k J : α → ℕ}
    (hΞ : Coins e Ξ) (hΩ : Coins e Ω) (hwin : PDec (ext (ext e Ξ) fun p => Ω p.1) fun q => win q.1.1 q.1.2 q.2)
    (hk : PTime e k) (hJ : PTime e J) :
    ∃ (C : α → Type) (_ : ∀ a, Coded (C a)) (_ : ∀ a, Finite (C a)) (_ : ∀ a, Nonempty (C a)) (pick : ∀ a, C a → Ξ a),
      Coins e C ∧ PTime (ext e C) (fun p => pick p.1 p.2) ∧ ∀ a (θ : ℝ),
        1 ≤ k a * ((unif (Ξ a)).pr fun ξ => θ + 1 / k a ≤ (unif (Ω a)).pr (win a ξ)) →
          Rare (J a) fun c => (unif (Ω a)).pr (win a (pick a c)) < θ := by
  classical
  obtain ⟨n, hn, en⟩ : ∃ n : α → ℕ, PTime e n ∧ ∀ a, n a = k a * (J a + 1) := ⟨_, hk.mulNat hJ.succ, fun _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m : α → ℕ, PTime e m ∧ ∀ a, m a = 2 * (2 * k a) ^ 2 * (J a + 1 + (n a + 1) + 1) :=
    ⟨fun a => 2 * (2 * k a) ^ 2 * (J a + 1 + (n a + 1) + 1), by ptime, fun _ => rfl⟩
  obtain ⟨best, time, least⟩ := exists_argmin (e := ext e fun a => (Fin (n a + 1) → Ξ a) × (Fin (m a + 1) → Ω a))
    (fun p (i : Fin (n p.1 + 1)) => (univ.filter fun l => ¬win p.1 (p.2.1 i) (p.2.2 l)).card) (by ptime) (by ptime)
  refine ⟨fun a => (Fin (n a + 1) → Ξ a) × (Fin (m a + 1) → Ω a), inferInstance, inferInstance, inferInstance,
    fun a c => c.1 (best ⟨a, c⟩), by ptime, PTime.app (fun p => p.2.1) best PTime.var.fst time, fun a θ often => ?_⟩
  have pos : 0 < k a := Nat.pos_of_ne_zero fun zero => by norm_num [zero] at often
  let score (ξ : Ξ a) := (unif (Ω a)).pr (win a ξ)
  have missed : Rare (J a + 1) fun c : (Fin (n a + 1) → Ξ a) × (Fin (m a + 1) → Ω a) =>
      ∀ i, ¬θ + 1 / k a ≤ score (c.1 i) := by
    rw [Rare, pr_unif_fst fun c : Fin (n a + 1) → Ξ a => ∀ i, ¬θ + 1 / k a ≤ score (c i),
      pr_unif_forall fun ξ => ¬θ + 1 / k a ≤ score ξ, Law.pr_not, Fintype.card_fin, en]
    exact (pow_le_pow_of_le_one (sub_nonneg.2 (Law.pr_le_one ..)) (sub_le_self _ (Law.pr_nonneg ..))
      (Nat.le_succ _)).trans (one_sub_pow_le_half_pow (Law.pr_le_one ..) often _)
  have misjudged := Rare.prod (T := J a + 1) fun ξ : Fin (n a + 1) → Ξ a =>
    Rare.exists_mem (k := n a + 1) univ (by rw [card_univ, Fintype.card_fin]; exact Nat.lt_two_pow_self.le)
      fun (i : Fin (n a + 1)) _ =>
      rare_lt_abs_pr_sub (K := Fin (m a + 1)) (fun ω => ¬win a (ξ i) ω) (S := 2 * k a) (by omega)
        (by rw [Fintype.card_fin, em]; exact Nat.le_succ _)
  refine (missed.or misjudged).mono fun c low => Classical.or_iff_not_imp_right.2 fun accurate i high => ?_
  have near (i) := abs_le.1 (not_lt.1 fun h => accurate ⟨i, mem_univ i, h⟩)
  have fewer : ((unif (Fin (m a + 1))).pr fun l => ¬win a (c.1 (best ⟨a, c⟩)) (c.2 l)) ≤
      (unif (Fin (m a + 1))).pr fun l => ¬win a (c.1 i) (c.2 l) := by
    rw [pr_unif, pr_unif]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (least ⟨a, c⟩ i)) (Nat.cast_nonneg _)
  have h₁ := (near i).2
  have h₂ := (near (best ⟨a, c⟩)).1
  have halves : (1 / k a : ℝ) = 1 / (2 * k a : ℕ) + 1 / (2 * k a : ℕ) := by
    have : (k a : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    norm_num
  rw [(unif (Ω a)).pr_not] at h₁ h₂
  simp only [score] at high
  linarith

/-- What an algorithm for keys of 2^u bits is given: 2^u and a time bound, both in unary. -/
def runCode (p : ℕ × ℕ) : Unif.Tree := enc (2 ^ p.1, p.2)

theorem ptime_runLength : PTime runCode fun p => 2 ^ p.1 := PTree.self.fst
theorem ptime_runBudget : PTime runCode fun p => p.2 := PTree.self.snd
theorem ptime_runLog : PTime runCode fun p => p.1 := ptime_runLength.log2.congr fun _ => Nat.log2_two_pow.symm

/-- **Choosing the security parameter** (Lemma 9.5). Let `score u s` measure the advice s for keys of 2^u bits. Suppose
that some finder, within the budget, noticeably often finds advice whose score is noticeably above θ. Then so does an
algorithm that is given only u and a time bound, for infinitely many u. -/
theorem exists_sampler_of_not_negligible [HasInput α] {T : ℕ → ℕ} {u : α → ℕ} {s : α → Unif.Tree}
    (score : ℕ → Unif.Tree → ℝ) (θ : ℕ → ℝ) (hT : Regime T) (budget : WithinBudget T u)
    (hu : PBound e u) (hs : PTime e s)
    (h : ¬Negligible e fun a => score (u a) (s a) - θ (u a)) :
    ∃ (Ξ : ℕ × ℕ → Type) (_ : ∀ p, Coded (Ξ p)) (_ : ∀ p, Finite (Ξ p)) (_ : ∀ p, Nonempty (Ξ p))
      (draw : ∀ p, Ξ p → Unif.Tree) (k : ℕ × ℕ → ℕ), Coins runCode Ξ ∧ PTime (ext runCode Ξ) (fun q => draw q.1 q.2) ∧
      PTime runCode k ∧ ∀ N, ∃ v ≥ N, ∀ B ≥ T v,
        1 ≤ k (v, B) * (unif (Ξ (v, B))).pr fun ξ => θ v + 1 / k (v, B) ≤ score v (draw (v, B) ξ) := by
  classical
  obtain ⟨F, h⟩ := not_forall.1 (mt eventually_findable.2 h)
  obtain ⟨C, h⟩ := not_forall.1 h
  obtain ⟨hC, h⟩ := Classical.not_imp.1 h
  obtain ⟨G, hG, advice⟩ := exists_total (hs.weaken (ι := fun _ => ℕ))
  obtain ⟨K, hK, bound⟩ := F.exists_bound (e := ext e fun _ => ℕ)
    (((pbound_withInput (hu.pull _ ptree_ext)).add ptime_withInput_var.pbound).add (.const 1))
  obtain ⟨c, hc⟩ := (hC.add (.const 1)).mul (PTime.pbound hK)
  have code : PTime (ext runCode fun p => Fin (p.2 + 1)) fun q => enc q.2.1 :=
    PTime.var (ι := fun p : ℕ × ℕ => Fin (p.2 + 1))
  have hB := ptime_runBudget
  have coins := PTime.var (e := runCode) (ι := fun p => Fin (p.2 + 1) × ∀ b : Fin (p.2 + 1), F.Ω (enc b.1))
  refine ⟨fun p => Fin (p.2 + 1) × ∀ b : Fin (p.2 + 1), F.Ω (enc b.1), inferInstance, inferInstance, inferInstance,
    fun p ξ => G (F.out _ (ξ.2 ξ.1)), fun p => (p.2 + 1) * (2 * p.2 + 2) ^ c,
    .prod (by ptime) (.pi (by ptime) (F.coins.pull _ code)),
    hG.call (F.time.pull (fun q : Σ p : ℕ × ℕ, Fin (p.2 + 1) × ∀ b : Fin (p.2 + 1), F.Ω (enc b.1) => ⟨_, q.2.2 q.2.1⟩)
      (PTree.node coins.fst (PTime.app _ _ coins.snd coins.fst))), by ptime, fun N => ?_⟩
  obtain ⟨i, h⟩ := not_forall.1 (not_exists.1 h (2 * T N + 2))
  obtain ⟨long, often⟩ := Classical.not_imp.1 h
  -- One key length takes a noticeable share of the finder's successes.
  let good (v : ℕ) (ω : F.Ω i) : Prop := (∃ b ≤ T v, i = enc b) ∧ θ v + 1 / K i ≤ score v (G (F.out i ω))
  obtain ⟨v, share⟩ : ∃ v, 1 ≤ C i * K i * (unif (F.Ω i)).pr (good v) := by
    by_contra none
    have cover : ((unif (F.Ω i)).pr fun ω => Violates (ext e fun _ => ℕ)
        (fun p => (p.2 : ℝ) * (score (u p.1) (s p.1) - θ (u p.1)) ≤ 1) i (F.out i ω)) ≤
        ∑ v : Fin (K i), (unif (F.Ω i)).pr (good v) := by
      refine le_trans (Law.pr_mono _ ?_) (Law.pr_exists_le ..)
      rintro ω ⟨p, rfl, found, above⟩
      have small := bound p ω found
      refine ⟨⟨u p.1, by omega⟩, budget p.1, ?_⟩
      have le : (p.2 : ℝ) ≤ K (input p) := Nat.cast_le.2 (by omega)
      rw [← found, advice p, ← le_sub_iff_add_le', div_le_iff₀ (Nat.cast_pos.2 (by omega))]
      replace above := not_le.1 above
      have gain := (pos_of_mul_pos_right (one_pos.trans above) (Nat.cast_nonneg _)).le
      exact above.le.trans ((mul_le_mul_of_nonneg_right le gain).trans_eq (mul_comm ..))
    refine often ((mul_le_mul_of_nonneg_left cover (Nat.cast_nonneg _)).trans ?_)
    rw [mul_sum]
    refine (sum_le_sum (g := fun _ => 1 / (K i : ℝ)) fun v _ => ?_).trans ?_
    · rw [le_div_iff₀ (Nat.cast_pos.2 v.pos), mul_right_comm]
      exact (not_le.1 (not_exists.1 none v)).le
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)
  have positive := one_pos.trans_le share
  obtain ⟨-, ⟨b, small, rfl⟩, -⟩ := exists_of_pr_pos (pos_of_mul_pos_right positive (by positivity))
  rw [size_enc_nat] at long
  refine ⟨v, not_lt.1 fun lt => by have := hT.mono lt.le; omega, fun B enough => ?_⟩
  -- The sampler guesses the finder's input b.
  have loss : (C (enc b) + 1) * K (enc b) ≤ (2 * B + 2) ^ c :=
    (hc _).trans (Nat.pow_le_pow_left (by have := size_enc_nat b; show (enc b).size + 1 ≤ _; omega) c)
  rw [Nat.succ_mul] at loss
  have Kpos : 0 < K (enc b) := Nat.pos_of_ne_zero fun zero => by simp [zero] at positive
  let b' : Fin (B + 1) := ⟨b, by omega⟩
  have hit := pr_unif_and (· = b') fun ω : ∀ b : Fin (B + 1), F.Ω (enc b.1) => good v (ω b')
  rw [pr_unif_eq, ← pr_law (fun ω : ∀ b : Fin (B + 1), F.Ω (enc b.1) => ω b') (good v), law_apply,
    Fintype.card_fin] at hit
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit.ge.trans (Law.pr_mono _ ?_)) (Nat.cast_nonneg _))
  · rw [Nat.cast_mul, mul_mul_mul_comm, mul_one_div, div_self (by positivity), one_mul]
    exact share.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right ..).trans loss) (Law.pr_nonneg ..))
  · rintro ⟨_, ω⟩ ⟨rfl, -, high⟩
    exact le_trans (add_le_add le_rfl (one_div_le_one_div_of_le (Nat.cast_pos.2 Kpos) (Nat.cast_le.2
      (((Nat.le_add_left ..).trans loss).trans (Nat.le_mul_of_pos_left _ B.succ_pos))))) high

end NoAdvice
