import SumOfPermutations.Summands.Sampler

/-!
# One more summand (proof of Corollary 13.1(a))

To simulate `P₀(x) + (P₁(x) + ⋯ + P_ℓ(x))`, sample `P₀` lazily and run a simulator for the other permutations with the
function `x ↦ -P₀(x) + F(x)`. That function is uniform and independent of `P₀`, and a distinguisher could have sampled
`P₀` itself.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography

/-! ## More rules for budgets -/

namespace Proc.Within
variable {X Y X' Y' α σ : Type} {a b a' b' r r' : ℝ} {reserve reserve' : α → ℝ} {p : Proc X Y α}

theorem add_mul (h : p.Within a b reserve r) (h' : p.Within a' b' reserve' r') {k : ℝ} (hk : 0 ≤ k) :
    p.Within (a + k * a') (b + k * b') (fun v => reserve v + k * reserve' v) (r + k * r') := by
  have pay (r r' c c' : ℝ) : r + k * r' - (c + k * c') = r - c + k * (r' - c') := by ring
  induction p generalizing r r' with
  | ret v => exact add_le_add h (mul_le_mul_of_nonneg_left h' hk)
  | tick next ih => rw [Within, pay]; exact ih h h'
  | ask x next ih => rw [Within, pay]; exact fun y => ih y (h y) (h' y)
  | draw μ next ih => exact fun c => ih c (h c) (h' c)

/-- A subroutine with a credit of its own may answer the queries, if it lives on their price. -/
theorem handle (h : p.Within a b' reserve r) {sub : σ → X → Proc X' Y' (Y × σ)} {credit : σ → ℝ}
    (lives : ∀ s x, (sub s x).Within a b (fun out => credit out.2) (credit s + b')) {s : σ} (le : r + credit s ≤ r') :
    (p.handle sub s).Within a b (fun out => reserve out.1 + credit out.2) r' := by
  induction p generalizing r r' s with
  | ret v => exact (add_le_add h le_rfl).trans le
  | tick next ih => exact ih h (by linarith)
  | ask x next ih => exact (lives s x).bind fun out left le' => ih out.1 (h _) (by linarith)
  | draw μ next ih => exact fun c => ih c (h c) le

end Proc.Within

variable {G M : Type} [AddGroup G] [Fintype G] {ℓ : ℕ}

/-- The function `x ↦ -P₀(x) + F(x)`. -/
def Sampler.remainder (s : Sampler G) (x : G) : Proc G G (G × Sampler G) := do
  let sum ← Proc.query x
  let r ← s.ask true x
  pure (-r.1 + sum, r.2)

/-- The distinguisher for `ℓ` permutations that runs `D` and supplies `P₀ = π` itself. -/
def withFirst (π : Equiv.Perm G) :
    QueryAlg (G ⊕ Fin (ℓ + 1) × Bool × G) (G ⊕ G) Bool → QueryAlg (G ⊕ Fin ℓ × Bool × G) (G ⊕ G) Bool
  | .ret b => .ret b
  | .ask (.inl x) next => .ask (.inl x) fun r => withFirst π (next (r.map (π x + ·) id))
  | .ask (.inr (i, a)) next =>
    i.cases (withFirst π (next (.inr (bothWays π a)))) fun j => .ask (.inr (j, a)) fun r => withFirst π (next r)

variable {D : QueryAlg (G ⊕ Fin (ℓ + 1) × Bool × G) (G ⊕ G) Bool} {q : ℕ}

omit [Fintype G] in
theorem atMost_withFirst (hD : D.AtMost q) (π : Equiv.Perm G) : (withFirst π D).AtMost q := by
  induction D generalizing q with
  | ret b => exact QueryAlg.atMost_ret b
  | ask c next ih =>
    obtain _ | q := q
    · exact hD.elim
    obtain x | ⟨i, a⟩ := c
    · exact fun _ => ih _ (hD _)
    · cases i using Fin.cases
      exacts [(ih _ (hD _)).mono q.le_succ, fun _ => ih _ (hD _)]

/-- In the real world nothing changes. -/
theorem real_withFirst (D : QueryAlg (G ⊕ Fin (ℓ + 1) × Bool × G) (G ⊕ G) Bool) :
    (sumOfMany G (ℓ + 1)).primitive.pr (fun P => D.run (Sum.map ((sumOfMany G (ℓ + 1)).function P) P) = true) =
      (unif (Equiv.Perm G)).ex fun π =>
        (sumOfMany G ℓ).primitive.pr fun P => (withFirst π D).run (Sum.map ((sumOfMany G ℓ).function P) P) = true := by
  simp only [sumOfMany, idealCipher]
  rw [law_finCons]
  simp only [Law.pr_bind, pr_law]
  refine Law.ex_congr _ fun π => Law.pr_congr _ fun P => iff_of_eq (congrArg (· = true) ?_)
  simp only [List.ofFn_succ, List.sum_cons, Fin.cons_zero, Fin.cons_succ]
  induction D with
  | ret b => rfl
  | ask c next ih =>
    obtain x | ⟨i, a⟩ := c
    · exact ih _
    · cases i using Fin.cases <;> exact ih _

/-- A procedure with at most `r` queries needs room for `r` values of the lazy permutation. -/
theorem Sampler.Covers.handle {α : Type} {p : Proc G G α} {reserve : α → ℝ} {r k : ℝ} (hp : p.Within 0 1 reserve r) (F : G → G)
    {u : α → Equiv.Perm G → ℝ} {v : α → Sampler G → ℝ} (h : ∀ out, Covers (reserve out + k) (u out) (v out)) :
    Covers (r + k) (fun π => (p.run fun x => -π x + F x).ex (u · π))
      fun s => ((p.handle remainder s).run F).ex fun out => v out.1 out.2 := by
  induction p generalizing r with
  | ret out => exact (h out).mono (add_le_add hp le_rfl)
  | tick next ih => exact (ih hp).mono (by simp)
  | draw μ next ih => exact .ex μ fun c => ih c (hp c)
  | ask x next ih =>
    simp only [Proc.handle, remainder, Proc.run_bind]
    exact (Covers.ask F true x fun y => ih (-y + F x) (hp _)).mono (by linarith)

namespace Procedure
variable (S : Procedure G G (Fin ℓ × Bool × G) G M) (credit : ℕ)

/-- The simulator for one more summand. The new permutation has the index 0. -/
def oneMore : Procedure G G (Fin (ℓ + 1) × Bool × G) G (M × Sampler G) where
  start := (S.start, ⟨fun _ _ => none, credit⟩)
  answer m a := a.1.cases
    (do let r ← m.2.ask a.2.1 a.2.2; pure (r.1, m.1, r.2))
    fun j => do let r ← (S.answer m.1 (j, a.2)).handle Sampler.remainder m.2; pure (r.1.1, r.1.2, r.2)

variable {S} {n c ε : ℝ}

/-- For each `F`, the sampler stands in for a uniform `P₀` throughout the interaction. -/
theorem covers_interact {savings : M → ℝ} (nonneg : ∀ m, 0 ≤ savings m)
    (lives : ∀ m a, (S.answer m a).Within 0 1 (fun r => savings r.2) (savings m + 2)) (hD : D.AtMost q) (F : G → G)
    (E : Bool → Prop) (m : M) :
    Sampler.Covers (savings m + 2 * q) (fun π => ((S.interact (withFirst π D) m).run fun x => -π x + F x).pr E)
      fun s => (((S.oneMore credit).interact D (m, s)).run F).pr E := by
  induction D generalizing q m with
  | ret b =>
    exact .const (by linarith [nonneg m, q.cast_nonneg (α := ℝ)]) ((Law.pure b).pr_nonneg E) ((Law.pure b).pr_le_one E)
  | ask query next ih =>
    obtain _ | q := q
    · exact hD.elim
    push_cast
    obtain x | ⟨i, b, x⟩ := query
    · simp only [withFirst, interact, Proc.run_bind, Proc.run_query, Law.pure_bind, Sum.map_inl, add_neg_cancel_left]
      exact (ih _ (hD _) m).mono (by linarith)
    cases i using Fin.cases with
    | zero =>
      simp only [withFirst, interact, oneMore, Fin.cases_zero, Proc.run_bind]
      exact (Sampler.Covers.ask F b x fun y => ih (.inr y) (hD _) m).mono (by linarith)
    | succ j =>
      simp only [withFirst, interact, oneMore, Fin.cases_succ, Proc.run_bind]
      exact (Sampler.Covers.handle (lives m (j, b, x)) F fun r => ih (.inr r.1) (hD _) r.2).mono (by linarith)

/-- One more summand adds to the advantage only the probability that the sampler's credit runs out. -/
theorem Simulates.oneMore (h : S.Simulates (sumOfMany G ℓ) q ε) (fast : S.IsFast n c) (room : n + 2 * q ≤ Fintype.card G / 3) :
    (S.oneMore credit).Simulates (sumOfMany G (ℓ + 1)) q (ε + (1 / 2) ^ (credit + 2)) := by
  intro D hD
  obtain ⟨savings, nonneg, start, lives⟩ := fast.1
  have lazy (E : Bool → Prop) :
      ((unif (Equiv.Perm G)).ex fun π => (randomOracle G G).ex fun F => ((S.interact (withFirst π D) S.start).run F).pr E) -
        (1 / 2) ^ (credit + 2) ≤
        (randomOracle G G).ex fun F => (((S.oneMore credit).interact D (S.oneMore credit).start).run F).pr E := by
    refine le_trans (le_of_eq ?_)
      (Law.ex_mono _ fun F => (covers_interact credit nonneg lives hD F E S.start).start (by linarith) credit)
    rw [Law.ex_sub, Law.ex_const, Law.ex_comm (randomOracle G G)]
    exact congrArg₂ _ (Law.ex_congr _ fun π => (ex_unif_comp (law_add_left fun x => -π x) _).symm) rfl
  have before := (unif (Equiv.Perm G)).abs_ex_sub_le_const fun π => h _ (atMost_withFirst hD π)
  have reject := lazy fun b => ¬b = true
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const] at reject
  rw [real_withFirst]
  rw [abs_le] at before ⊢
  constructor <;> linarith [before.1, before.2, lazy (· = true)]

/-- Each query of the inner simulator now costs two more ticks. -/
theorem LivesOn.oneMore {a b savings income savings' income' : ℝ} (h : S.LivesOn a (b + 2 * a) savings income) (ha : 0 ≤ a)
    (start : savings + a * credit ≤ savings') (own : 2 * a ≤ income') (inner : income ≤ income') :
    (S.oneMore credit).LivesOn a b savings' income' := by
  obtain ⟨balance, nonneg, initial, lives⟩ := h
  have sub (s : Sampler G) (x : G) : (s.remainder x).Within a b (fun r => a * r.2.credit) (a * s.credit + (b + 2 * a)) :=
    fun _ => (s.within_ask ha true x).bind fun r left le => Proc.within_pure.2 (by linarith)
  refine ⟨fun m => balance m.1 + a * m.2.credit, fun m => add_nonneg (nonneg _) (by positivity),
    (add_le_add initial le_rfl).trans start, fun m ⟨i, query⟩ => ?_⟩
  cases i using Fin.cases with
  | zero => exact (m.2.within_ask ha _ _).bind fun r left le => Proc.within_pure.2 (by linarith)
  | succ j =>
    exact ((lives m.1 (j, query)).handle (credit := fun s : Sampler G => a * s.credit) sub le_rfl).bind fun r left le =>
      Proc.within_pure.2 (by linarith)

theorem IsFast.oneMore (h : S.IsFast n c) (hn : 0 ≤ n) (hc : 0 ≤ c) {k : ℝ} (hk : 0 ≤ k) (start : credit ≤ k * n) :
    (S.oneMore credit).IsFast n (c + k + 4) := by
  have both : S.LivesOn 1 (0 + 2 * 1) (c * n + 2 * n) (c + 4) := by
    obtain ⟨⟨queries, q0, q1, q2⟩, ticks, t0, t1, t2⟩ := h
    refine ⟨fun m => ticks m + 2 * queries m, fun m => by linarith [q0 m, t0 m], by linarith, fun m a => ?_⟩
    have := (t2 m a).add_mul (q2 m a) zero_le_two
    rwa [mul_zero, add_zero, show ticks m + c + 2 * (queries m + 2) = ticks m + 2 * queries m + (c + 4) by ring] at this
  exact ⟨LivesOn.oneMore (savings := n) (income := 2) credit (by simpa using h.1) le_rfl (by simp) (by simp) le_rfl,
    both.oneMore credit zero_le_one (by linarith) (by linarith) (by linarith)⟩

end Procedure
end SumOfPermutations
