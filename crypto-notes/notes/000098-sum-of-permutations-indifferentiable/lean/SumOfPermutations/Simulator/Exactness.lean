import SumOfPermutations.AddingUp.Exact

/-!
# While its credit lasts, the simulator samples exactly (Lemma 9.3 and Section 9.3)

In this file `F` is fixed. The quantity `(5/6) ^ calls` is a reserve that pays for every estimate that is ever cut short.
-/

noncomputable section
namespace SumOfPermutations
open Finset

/-- The rule for loops: an invariant that can only grow on average. -/
theorem Proc.le_ex_loop {X Y α : Type} {F : X → Y} {test : α → Bool} {body : α → Proc X Y α} {φ : ℕ × α → ℝ} (I : ℕ → α → ℝ)
    (stop : ∀ c a, c = 0 ∨ test a = false → I c a ≤ φ (c, a))
    (step : ∀ c a, test a → I (c + 1) a ≤ ((body a).run F).ex (I c)) (c : ℕ) (a : α) :
    I c a ≤ ((loop test body c a).run F).ex φ := by
  induction c generalizing a with
  | zero => exact stop 0 a (.inl rfl)
  | succ c ih =>
    rw [loop_succ]
    split_ifs with h
    · rw [run_tick, run_bind]
      exact (step c a h).trans (Law.ex_mono _ ih)
    · exact stop _ a (.inr (by simpa using h))

variable {Γ : Graph} {K : Type}

namespace Table
variable {T : Table Γ} {F : Γ.X → Γ.Z} {a : Ask Γ}

theorem Valid.sum_chance_old (hT : T.Valid) {e : Entry Γ} (he : e ∈ T) (old : e.Answers a) (f : Entry Γ → ℝ) :
    ∑ e', T.chance F a e' * f e' = f e := by
  simp only [chance, ite_eq_left (show ∃ old ∈ T, old.Answers a from ⟨e, he, old⟩)]
  rw [sum_eq_single e (fun e' _ ne => by rw [ite_eq_right fun h => ne (hT e' h.1 e he a h.2 old), zero_mul]) (by simp),
    ite_eq_left ⟨he, old⟩, one_mul]

end Table

namespace Sim
open Poly
variable {T : List (Entry Γ)} {s : Unknown Γ → ℝ} (F : K × Γ.X → Γ.Y) (k : K) (a : Ask Γ)

/-- The value of the monomial at the solution is a martingale. So an affine function of it is the expected payoff `ψ` at
the end, unless the credit runs out. -/
theorem Sparse.estimate_fair (hT : Sparse T) (hs : Solves (rule T) s) {x y : ℝ} {ψ : Monomial (Unknown Γ) → ℝ}
    (finished : ∀ sign, ψ (sign, []) = x + y * if sign then 1 else -1)
    (cutShort : ∀ sign i l, x + |y| - 1 ≤ ψ (sign, i :: l)) (calls : ℕ) (m : Monomial (Unknown Γ)) :
    x + y * m.value s - (5 / 6) ^ calls * m.load ≤ ((estimate T calls m).run F).ex fun r => ψ r.2 - (5 / 6) ^ r.1 := by
  refine Proc.le_ex_loop (fun c (m : Monomial _) => x + y * m.value s - (5 / 6) ^ c * m.load) ?_ (fun c m h => ?_) calls m
  · rintro c ⟨sign, _ | ⟨i, l⟩⟩ h
    · simp [Monomial.value, Monomial.load, finished]
    · obtain rfl : c = 0 := by simpa using h
      have := mul_le_of_le_one_right (abs_nonneg y) (Monomial.abs_value_le hs.abs_le (sign, i :: l))
      rw [← abs_mul] at this
      simp only [pow_zero, Monomial.load_cons]
      linarith [le_of_abs_le this, cutShort sign i l, Monomial.one_le_load (sign, l)]
  · have shrinks := mul_le_mul_of_nonneg_left (load_expand hT.load_rule m (by simpa using h))
      (by positivity : (0 : ℝ) ≤ (5 / 6) ^ c)
    have fair : (m.expand (rule T)).ex (fun m => Monomial.value s m) = m.value s := hs.value_expand m
    simp only [Proc.run_sample, Law.ex_sub, Law.ex_const_mul, Law.ex_add, Law.ex_const, fair, pow_succ]
    linarith

/-- The coin `Est(i)`. It shows `±1`, or `0` if its credit runs out. It makes no queries. -/
def coinFor (T : List (Entry Γ)) (calls : ℕ) (i : Unknown Γ) : Law ℝ :=
  ((estimate T calls (true, [i])).run F).map fun r => if r.2.2.isEmpty then (if r.2.1 then 1 else -1) else 0

theorem Sparse.ex_coinFor_near (hT : Sparse T) (hs : Solves (rule T) s) (calls : ℕ) (i : Unknown Γ) :
    |(coinFor F T calls i).ex id - s i| ≤ 2 * (5 / 6) ^ calls := by
  have side {y : ℝ} (hy : |y| = 1) : y * s i - (5 / 6) ^ calls * 2 ≤ y * (coinFor F T calls i).ex id := by
    have fair := hT.estimate_fair F hs (x := 0) (y := y) (ψ := fun m => y * if m.2.isEmpty then (if m.1 then 1 else -1) else 0)
      (by simp) (by simp [hy]) calls (true, [i])
    rw [← Law.ex_const_mul]
    exact le_trans (by simp [Monomial.value, Monomial.load]) (fair.trans (Law.ex_mono _ fun r => sub_le_self _ (by positivity)))
  exact abs_le.2 ⟨by linarith [side abs_one], by linarith [side ((abs_neg 1).trans abs_one)]⟩

/-- **Lemma 9.3.** As the credit grows, the means of the coins converge to numbers that give exactly the weights. -/
theorem Sparse.coins_give_weights (hT : Sparse T) : ∃ s, (table T).α = αOf T s ∧ (table T).h = hOf T s ∧
    ∀ calls i, |(coinFor F T calls i).ex id - s i| ≤ 2 * (5 / 6) ^ calls :=
  hT.exists_solves.imp fun _ h => ⟨h.2.1, h.2.2, hT.ex_coinFor_near F h.1⟩

/-- The candidate is uniform among the `2 L` entries that answer the query and agree with `F`. -/
theorem ex_candidate (f : Entry Γ → ℝ) : ((candidate k a).run F).ex f =
    (∑ e : Entry Γ, if e.Answers a ∧ Γ.color (F (k, e.input)) = e.color then f e else 0) / (2 * Γ.L) := by
  have colors (x : Γ.X) (v : Γ.V) :
      (∑ z, if Entry.Answers ⟨x, v, z⟩ a ∧ Γ.color (F (k, x)) = z then f ⟨x, v, z⟩ else 0) =
        if Entry.Answers ⟨x, v, Γ.color (F (k, x))⟩ a then f ⟨x, v, Γ.color (F (k, x))⟩ else 0 := by
    rw [sum_eq_single (Γ.color (F (k, x))) (fun z _ ne => ite_eq_right fun h => ne h.2.symm) (by simp)]
    simp
  have L := Γ.L_pos
  rw [Entry.sum_eq, eq_div_iff (by positivity)]
  simp only [colors]
  cases a with
  | forward x =>
    rw [sum_eq_single x (fun x' _ ne => by simp [ne]) (by simp), Γ.sum_V, mul_comm]
    simp only [candidate, Proc.run_bind]
    simp [ex_unif_eq_expect]
  | inverse y =>
    have ends (x : Γ.X) (z : Γ.Z) : (∑ v, if Entry.Answers ⟨x, v, z⟩ (.inverse y) then f ⟨x, v, z⟩ else 0) =
        f ⟨x, y, z⟩ + f ⟨x, Γ.mate y z, z⟩ := by
      rw [← sum_filter, ← sum_pair (f := fun v => f ⟨x, v, z⟩) (Γ.mate_ne y z).symm]
      refine sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_univ, true_and, Entry.answers_inverse, Graph.mem_edge, mem_insert, mem_singleton]
      constructor <;> rintro (rfl | rfl) <;> simp
    simp only [ends, Graph.L, candidate, Proc.run_bind]
    rw [sum_eq_card_mul_ex_unif]
    simp [ex_unif_bool, Law.ex_div_const]
    ring

/-- A trial accepts each entry with probability proportional to its score. Here `e` pays `f e` and a rejection pays
`t`. -/
theorem Sparse.trial_exact (hT : Sparse T) {f : Entry Γ → ℝ} {t : ℝ} (hf : ∀ e, f e - t ≤ 1) (calls : ℕ) :
    t + 8 / 9 * ((∑ e, (table T).score (fun x => Γ.color (F (k, x))) a e * (f e - t)) / (2 * Γ.L)) - (5 / 6) ^ calls ≤
      ((trial T k a calls).run F).ex fun r => r.2.elim t f - (5 / 6) ^ r.1 := by
  obtain ⟨s, hs, hα, hh⟩ := hT.exists_solves
  let Δ (e : Entry Γ) : ℝ := if isOpen T e then f e - t else 0
  have scores (e : Entry Γ) : (table T).score (fun x => Γ.color (F (k, x))) a e * (f e - t) =
      if e.Answers a ∧ Γ.color (F (k, e.input)) = e.color
      then Δ e * (αOf T s e.vertex * αOf T s (Γ.mate e.vertex e.color) * hOf T s e.color) else 0 := by
    simp only [Table.score, hα, hh, Δ, isOpen_iff, αOf]
    by_cases h : e.input ∈ (table T).inputs <;> cases isUsed T e.vertex <;> cases isUsed T (Γ.mate e.vertex e.color) <;>
      simp [h, mul_comm (f e - t)]
  simp only [scores, ← ex_candidate, trial, Proc.run_bind, Proc.run_sample, Proc.run_pure, Law.ex_bind, Law.ex_pure]
  refine le_trans (le_of_eq ?_) (Law.ex_mono _ (φ := fun e => t + 8 / 9 *
    (Δ e * (αOf T s e.vertex * αOf T s (Γ.mate e.vertex e.color) * hOf T s e.color)) - (5 / 6) ^ calls) fun e => ?_)
  · simp only [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul]
  have payoff (r : ℕ × Monomial (Unknown Γ)) :
      (if (isOpen T e && r.2.1 && r.2.2.isEmpty) = true then some e else none).elim t f - (5 / 6) ^ r.1 =
        t + ((if r.2.1 && r.2.2.isEmpty then Δ e else 0) - (5 / 6) ^ r.1) := by
    simp only [Δ, Bool.and_assoc]
    cases isOpen T e <;> cases r.2.1 && r.2.2.isEmpty <;> simp <;> ring
  have Δ_le : Δ e ≤ 1 := by dsimp only [Δ]; split_ifs; exacts [hf e, zero_le_one]
  have coin := (verdict T e.vertex e.color).ex_mono <|
    hT.estimate_fair F hs (x := Δ e / 2) (y := Δ e / 2) (ψ := fun m => if m.1 && m.2.isEmpty then Δ e else 0) (by simp)
      (fun _ _ _ => by
        rw [List.isEmpty_cons, Bool.and_false, ite_eq_right Bool.false_ne_true]
        obtain h | h := abs_choice (Δ e / 2) <;> linarith) (calls + 8)
  have fair : Δ e * ((1 + (verdict T e.vertex e.color).ex fun m => Monomial.value s m) / 2) =
      8 / 9 * (Δ e * (αOf T s e.vertex * αOf T s (Γ.mate e.vertex e.color) * hOf T s e.color)) := by
    by_cases h : isOpen T e
    · rw [mul_left_comm, ← hT.value_verdict (isOpen_iff.1 h).2.1 (isOpen_iff.1 h).2.2]; rfl
    · simp [Δ, h]
  have reserve : (0 : ℝ) ≤ (5 / 6) ^ calls := by positivity
  have light := mul_le_mul_of_nonneg_left (hT.load_verdict e.vertex e.color).le reserve
  simp only [payoff, Law.ex_add, Law.ex_const]
  rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, pow_add] at coin
  linarith

/-- If a failed search pays 1, then the search pays at least as much as the exact simulator. -/
theorem Sparse.search_exact (hT : Sparse T) (new : lookup T a = none) {f : Entry Γ → ℝ} (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1)
    (trials calls : ℕ) :
    ∑ e, (table T).chance (fun x => Γ.color (F (k, x))) a e * f e - (5 / 6) ^ calls ≤
      ((search T k a trials calls).run F).ex fun r => r.2.2.elim 1 f - (5 / 6) ^ r.2.1 := by
  have nonneg := hT.valid.score_nonneg (fun x => Γ.color (F (k, x))) a hT.θ_le
  have trial := fun t hf => hT.trial_exact F k a (f := f) (t := t) hf
  simp only [Table.chance, ite_eq_right (mt isSome_lookup.2 (by simp [new] : ¬(lookup T a).isSome)), div_mul_eq_mul_div, ← sum_div]
  generalize (table T).score (fun x => Γ.color (F (k, x))) a = score at nonneg trial
  -- `t` is what the exact simulator pays. If a rejection pays `t`, then so does a trial.
  obtain ⟨t, ht⟩ : ∃ t, t = (∑ e, score e * f e) / ∑ e, score e := ⟨_, rfl⟩
  have total : 0 ≤ ∑ e, score e := sum_nonneg fun e _ => nonneg e
  have low : 0 ≤ ∑ e, score e * f e := sum_nonneg fun e _ => mul_nonneg (nonneg e) (hf e).1
  have high : ∑ e, score e * f e ≤ ∑ e, score e := sum_le_sum fun e _ => mul_le_of_le_one_right (nonneg e) (hf e).2
  have t0 : 0 ≤ t := ht ▸ div_nonneg low total
  have t1 : t ≤ 1 := ht ▸ div_le_one_of_le₀ high total
  have balance : ∑ e, score e * (f e - t) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    obtain zero | pos := total.eq_or_lt
    · rw [← zero] at high ⊢; linarith
    · rw [ht, mul_div_cancel₀ _ pos.ne', sub_self]
  rw [← ht]
  refine Proc.le_ex_loop (fun _ (r : ℕ × Option (Entry Γ)) => r.2.elim t f - (5 / 6) ^ r.1) ?_ ?_ trials (calls, none)
  · rintro _ ⟨c, _ | e⟩ - <;> simp [t1]
  · rintro _ ⟨c, _ | e⟩ h
    · simpa [balance] using trial t (fun e => by linarith [(hf e).2]) c
    · simp at h

/-- 1 if the table does not answer the query, and otherwise 0. -/
def Memory.missing (m : Memory Γ K) (k : K) (a : Ask Γ) : ℝ := if (lookup (m.tables k) a).isSome then 0 else 1

end Sim
end SumOfPermutations
