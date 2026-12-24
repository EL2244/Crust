import PRFDepth.Background.Rounds
import PRFDepth.Background.RandomFunctions
/-!
# An adversary that rarely notices reprogramming is useless (Lemma 5.3)

A random challenge `y` is made real by picking a random seed `z` and changing `f z` to `y`. The reduction's task is to tell
whether this has been done. The adversary may depend on all of `f`, and it has an independent coin for each query, which
will be the threshold.
-/
noncomputable section
namespace PRFDepth
open Cryptography Function

variable {Θ : Type} [Finite Θ] [Nonempty Θ] {S : ℕ} {β : ℝ}

/-- If each answer changes with probability at most `β`, over `z` and its own coin, then a run with `S` calls changes with
probability at most `S β`. The point is that whether a call is made depends neither on `z` nor on the coin of that call. -/
theorem InRounds.pr_changes_le {Q Z α : Type} [DecidableEq Q] {R : Q → Type} {allowed : Q → Prop} {F : (∀ q, R q) → α}
    (hF : InRounds S 1 allowed F) (finite : {q | allowed q}.Finite) {ν : Law (Q → Θ)}
    (coins : ∀ q, allowed q → UniformAt ν q) (ζ : Law Z) (old : Θ → ∀ q, R q) (new : Z → Θ → ∀ q, R q) (hβ : 0 ≤ β)
    (rare : ∀ q, allowed q → ((unif Θ).ex fun t => ζ.pr fun z => new z t q ≠ old t q) ≤ β) :
    (ν.ex fun τ => ζ.pr fun z => F (fun q => new z (τ q) q) ≠ F fun q => old (τ q) q) ≤ S * β := by
  obtain ⟨t, ht, computes⟩ := hF
  let asked (τ : Q → Θ) := t.asked fun q => old (τ q) q
  have union (τ : Q → Θ) : (ζ.pr fun z => F (fun q => new z (τ q) q) ≠ F fun q => old (τ q) q) ≤
      ∑ q ∈ finite.toFinset, if q ∈ asked τ then ζ.pr fun z => new z (τ q) q ≠ old (τ q) q else 0 := by
    rw [← Finset.sum_filter]
    refine le_trans (ζ.pr_mono fun z differ => ?_) (ζ.pr_exists_mem_le ..)
    by_contra none
    rw [← computes, ← computes] at differ
    exact differ (t.run_congr fun q hq => not_not.1 fun ne =>
      none ⟨q, Finset.mem_filter.2 ⟨finite.mem_toFinset.2 (ht.allowed_of_asked hq), hq⟩, ne⟩)
  have independent (q : Q) (hq : allowed q) :
      (ν.ex fun τ => if q ∈ asked τ then ζ.pr fun z => new z (τ q) q ≠ old (τ q) q else 0) ≤
        ν.ex fun τ => if q ∈ asked τ then β else 0 := by
    refine (coins q hq _).trans_le (ν.ex_mono fun τ => ?_)
    have same (c : Θ) : q ∈ asked (update τ q c) ↔ q ∈ asked τ := t.mem_asked_congr fun p hp => by rw [update_of_ne hp]
    by_cases h : q ∈ asked τ
    · simpa only [same, h, ite_true, update_self] using rare q hq
    · simp [same, h]
  refine (ν.ex_mono union).trans ?_
  rw [ν.ex_sum]
  refine (Finset.sum_le_sum fun q hq => independent q (finite.mem_toFinset.1 hq)).trans ?_
  rw [← ν.ex_sum]
  refine ν.ex_le_const fun τ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_le_card fun q hq => (Finset.mem_filter.1 hq).2).trans
    ((ht.card_asked _).trans_eq (mul_one S)))) hβ

variable {m : ℕ → ℕ} {G : Game m} [DecidableEq G.Call]

/-- The adversary as a fixed function, once the coins `τ` of all queries have been drawn. -/
def withCoins (T : Θ → G.Adversary) (τ : G.Call → Θ) : G.Adversary := fun n u => T (τ (.adversary n u)) n u

/-- The setting of the lemma. The oracle, drawn from `μ`, is uniform at the length `k`. The coins, drawn from `ν`, are
uniform at the allowed queries. Reprogramming at a random seed changes each answer with probability at most `β`. -/
structure RarelyNotices (T : Oracle m → Θ → G.Adversary) (μ : Law (Oracle m)) (ν : Law (G.Call → Θ)) (k : ℕ)
    (allowed : G.Call → Prop) (β : ℝ) : Prop where
  finite : {q | allowed q}.Finite
  oracle : ∀ z : Str k, UniformAt μ ⟨k, z⟩
  coins : ∀ q, allowed q → UniformAt ν q
  guess : 1 / 2 ^ k ≤ β
  rare : ∀ f (y : Str (m k)) n u, allowed (.adversary n u) →
    ((unif (Str k)).ex fun z => (unif Θ).pr fun t => T (update f ⟨k, z⟩ y) t n u ≠ T f t n u) ≤ β

/-- The advantage against `f` at the length `k` of a deterministic machine with the oracles `f` and `A`. -/
def advantageOf {k : ℕ} (D : Str (m k) → (∀ q, G.Answer q) → Bool) (f : Oracle m) (A : G.Adversary) : ℝ :=
  (pseudorandomness m).advantage f k fun y => D y (G.answers f A)

omit [DecidableEq G.Call] in
theorem advantageOf_eq {k : ℕ} (D : Str (m k) → (∀ q, G.Answer q) → Bool) (f : Oracle m) (A : G.Adversary) :
    advantageOf D f A = ((unif (Str k)).ex fun z => indicator (D (f ⟨k, z⟩) (G.answers f A))) -
      (unif (Str (m k))).ex fun y => indicator (D y (G.answers f A)) := gap_eq ..

namespace RarelyNotices
variable {T : Oracle m → Θ → G.Adversary} {μ : Law (Oracle m)} {ν : Law (G.Call → Θ)} {k : ℕ} {allowed : G.Call → Prop}
  {D : Str (m k) → (∀ q, G.Answer q) → Bool}

/-- A run rarely notices either: it has to call `f` at the seed, or to ask a query whose answer changes. -/
theorem run (H : RarelyNotices T μ ν k allowed β) {F : (∀ q, G.Answer q) → Bool} (hF : InRounds S 1 allowed F)
    (f : Oracle m) (y : Str (m k)) : (ν.ex fun τ => (unif (Str k)).pr fun z =>
      F (G.answers (update f ⟨k, z⟩ y) (withCoins (T (update f ⟨k, z⟩ y)) τ)) ≠ F (G.answers f (withCoins (T f) τ))) ≤
      S * β := by
  classical
  have own (f : Oracle m) (τ : G.Call → Θ) : G.answers f (withCoins (T f) τ) = fun q => G.answers f (T f (τ q)) q :=
    funext fun q => by cases q <;> rfl
  simp only [own]
  refine hF.pr_changes_le H.finite H.coins _ (fun t => G.answers f (T f t))
    (fun z t => G.answers (update f ⟨k, z⟩ y) (T (update f ⟨k, z⟩ y) t)) (le_trans (by positivity) H.guess) ?_
  rintro (⟨k', z'⟩ | ⟨n, u⟩) ok
  · refine Law.ex_le_const _ fun t => le_trans (Law.pr_mono _ (E' := fun z => (⟨k', z'⟩ : Point) = ⟨k, z⟩)
      fun z differ => not_not.1 fun ne => differ (update_of_ne ne ..)) (le_trans ?_ H.guess)
    by_cases same : k' = k
    · subst same
      rw [Law.pr_congr _ (F := (· = z')) (by simp [eq_comm]), pr_unif_eq, card_str]
    · rw [Law.pr_eq_zero _ (by simp [same])]
      positivity
  · exact le_of_eq_of_le (Law.ex_comm ..) (H.rare f y n u ok)

/-- **The mean advantage is small.** -/
theorem abs_ex_advantage_le (H : RarelyNotices T μ ν k allowed β) (hD : ∀ y, InRounds S 1 allowed (D y)) :
    |μ.ex fun f => ν.ex fun τ => advantageOf D f (withCoins (T f) τ)| ≤ S * β := by
  let accepts (f : Oracle m) (τ : G.Call → Θ) (y : Str (m k)) := indicator (D y (G.answers f (withCoins (T f) τ)))
  -- The pair `(f, f z)` has the law of `(f reprogrammed at z to y, y)`.
  have planted : (μ.ex fun f => ν.ex fun τ => (unif (Str k)).ex fun z => accepts f τ (f ⟨k, z⟩)) =
      μ.ex fun f => (unif (Str (m k))).ex fun y => ν.ex fun τ => (unif (Str k)).ex fun z =>
        accepts (update f ⟨k, z⟩ y) τ y :=
    calc _ = (unif (Str k)).ex fun z => μ.ex fun f => ν.ex fun τ => accepts f τ (f ⟨k, z⟩) :=
          (μ.prod ν).ex_comm _ fun p z => accepts p.1 p.2 (p.1 ⟨k, z⟩)
      _ = (unif (Str k)).ex fun z => μ.ex fun f => (unif (Str (m k))).ex fun y => ν.ex fun τ =>
          accepts (update f ⟨k, z⟩ y) τ y := Law.ex_congr _ fun z => (H.oracle z _).trans (by simp only [update_self])
      _ = _ := Law.ex_comm _ (μ.prod ((unif (Str (m k))).prod ν)) fun z p => accepts (update p.1 ⟨k, z⟩ p.2.1) p.2.2 p.2.1
  have coupled : (μ.ex fun f => ν.ex fun τ => advantageOf D f (withCoins (T f) τ)) =
      μ.ex fun f => (unif (Str (m k))).ex fun y => ν.ex fun τ => (unif (Str k)).ex fun z =>
        accepts (update f ⟨k, z⟩ y) τ y - accepts f τ y := by
    simp only [advantageOf_eq, Law.ex_sub, Law.ex_const]
    exact congrArg₂ _ planted (μ.ex_congr fun f => Law.ex_comm ..)
  rw [coupled]
  exact μ.abs_ex_le_const fun f => Law.abs_ex_le_const _ fun y =>
    (ν.abs_ex_le _).trans ((ν.ex_mono fun τ => abs_ex_indicator_sub_le ..).trans (H.run (hD y) f y))

/-- **The mean square is small too.** It is a difference of advantages of machines that run `D` on a sample of their own
and on the challenge, and accept if both runs accept. -/
theorem ex_advantage_sq_le (H : RarelyNotices T μ ν k allowed β) (own : ∀ z : Str k, allowed (.oracle ⟨k, z⟩))
    (hD : ∀ y, InRounds S 1 allowed (D y)) :
    (μ.ex fun f => ν.ex fun τ => advantageOf D f (withCoins (T f) τ) ^ 2) ≤ 2 * (2 * S + 1) * β := by
  have twice {Z : Type} (ζ : Law Z) (sample : Z → (∀ q, G.Answer q) → Str (m k)) (h : ∀ z, InRounds 1 1 allowed (sample z)) :
      |(μ.prod ν).ex fun p => let O := G.answers p.1 (withCoins (T p.1) p.2)
        (ζ.ex fun z => indicator (D (sample z O) O)) * advantageOf D p.1 (withCoins (T p.1) p.2)| ≤ (2 * S + 1) * β := by
    simp only [← ζ.ex_mul_const]
    rw [Law.ex_comm]
    refine ζ.abs_ex_le_const fun z => ?_
    have both := H.abs_ex_advantage_le (S := 2 * S + 1) (D := fun y O => D (sample z O) O && D y O) fun y =>
      (((h z).bind hD).bind fun b => (hD y).map (b && ·)).of_le (by omega)
    have product (a b : Bool) : indicator (a && b) = indicator a * indicator b := by cases a <;> simp [indicator]
    simpa only [Law.ex_prod, advantageOf_eq, product, Law.ex_const_mul, mul_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] using both
  have real := twice (unif (Str k)) (fun z O => O (.oracle ⟨k, z⟩)) fun z => .call (R := G.Answer) _ (own z)
  have ideal := twice (unif (Str (m k))) (fun y _ => y) .const
  refine le_of_eq_of_le ?_ ((sub_le_sub (abs_le.1 real).2 (abs_le.1 ideal).1).trans_eq (by ring))
  rw [← Law.ex_sub, Law.ex_prod]
  exact μ.ex_congr fun f => ν.ex_congr fun τ => by
    rw [sq]
    exact (congrArg (· * _) (advantageOf_eq ..)).trans (sub_mul ..)

end RarelyNotices

/-- **Lemma 5.3 (coupling)**, for a randomized reduction with `S` calls. -/
theorem coupling {T : Oracle m → Θ → G.Adversary} {μ : Law (Oracle m)} {ν : Law (G.Call → Θ)} {k : ℕ}
    {allowed : G.Call → Prop} (H : RarelyNotices T μ ν k allowed β) (own : ∀ z : Str k, allowed (.oracle ⟨k, z⟩))
    {R : Reduction G (pseudorandomness m)} (hR : R.Within k S allowed) :
    |(μ.prod ν).ex fun (f, τ) => R.advantage f (withCoins (T f) τ) k| ≤ S * β ∧
      ((μ.prod ν).ex fun (f, τ) => R.advantage f (withCoins (T f) τ) k ^ 2) ≤ 2 * (2 * S + 1) * β := by
  simp only [Reduction.advantage]
  constructor
  · rw [Law.ex_comm]
    exact Law.abs_ex_le_const _ fun c => H.abs_ex_advantage_le fun y => (hR c y).inRounds
  · refine (Law.ex_mono _ fun _ => Law.ex_sq_le ..).trans ?_
    rw [Law.ex_comm]
    exact Law.ex_le_const _ fun c => H.ex_advantage_sq_le own fun y => (hR c y).inRounds

end PRFDepth
