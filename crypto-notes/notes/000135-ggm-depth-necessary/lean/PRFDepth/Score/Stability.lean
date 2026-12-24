import PRFDepth.Score.Definition
/-!
# The challenge does not move the score (Lemma 5.1)

The oracle is reprogrammed at one of many points. We bound the total change *relative to the present value*, because such a
bound passes through sums and through the cap.
-/
noncomputable section
namespace PRFDepth
open Finset Function

variable {ι κ : Type} {Z : Finset ι} {η x : ℝ} {x' : ι → ℝ}

/-- The changes from `x` to `x' z`, for `z` in `Z`, add up to at most `η x`. -/
def Stable (Z : Finset ι) (η x : ℝ) (x' : ι → ℝ) : Prop := ∑ z ∈ Z, |x' z - x| ≤ η * x

theorem Stable.sum {s : Finset κ} {x : κ → ℝ} {x' : κ → ι → ℝ} (h : ∀ i ∈ s, Stable Z η (x i) (x' i)) :
    Stable Z η (∑ i ∈ s, x i) fun z => ∑ i ∈ s, x' i z := by
  simp only [Stable, ← sum_sub_distrib, mul_sum]
  exact (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans (sum_comm.trans_le (sum_le_sum h))

theorem Stable.const_mul (h : Stable Z η x x') {c : ℝ} (hc : 0 ≤ c) : Stable Z η (c * x) fun z => c * x' z := by
  simp only [Stable, ← mul_sub, abs_mul, abs_of_nonneg hc, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)

/-- The cap only damps a change. Above the cap, it damps it by the factor `x`. -/
theorem Stable.cap (h : Stable Z η x x') (pos : ∀ z, 0 ≤ x' z) : Stable Z η (min 1 x) fun z => min 1 (x' z) := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_right hx]
    exact le_trans (sum_le_sum fun z _ => by grind) h
  · have damped (z : ι) : |min 1 (x' z) - 1| * x ≤ |x' z - x| := by
      rcases le_total 1 (x' z) with hz | hz
      · simp [hz]
      · rw [min_eq_right hz, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith [mul_le_mul_of_nonneg_left hx (pos z)]
    rw [min_eq_left hx, Stable, mul_one]
    exact le_of_mul_le_mul_right ((sum_mul ..).trans_le ((sum_le_sum fun z _ => damped z).trans h)) (by linarith)

variable {Q α Seed : Type} [DecidableEq Q] [DecidableEq α] [Fintype Seed] {R : Q → Type} [∀ q, Fintype (R q)]
  {π : Q → ℝ} {θ : ℝ} {h : ∀ q, R q} {J calls : Finset Q} {rest : (∀ q, R q) → ℝ} {p : Q} {r w : ℕ} {allowed : Q → Prop}

/-- Reprogramming commutes with lies about other points. -/
theorem sum_variants_update (hp : p ∉ J) (y : R p) :
    ∑ h' ∈ variants (update h p y) J, rest h' = ∑ h' ∈ variants h J, rest (update h' p y) := by
  symm
  refine sum_bij' (fun h' _ => update h' p y) (fun h' _ => update h' p (h p)) ?_ ?_ ?_ ?_ fun _ _ => rfl
    <;> simp only [mem_variants]
  · intro h' same q hq
    by_cases e : q = p
    exacts [by subst e; simp, by simp [e, same q hq]]
  · intro h' same q hq
    by_cases e : q = p
    exacts [by subst e; simp, by simp [e, same q hq]]
  · intro h' same
    rw [update_idem, ← same p hp, update_eq_self]
  · intro h' same
    rw [update_idem, ← (same p hp).trans (update_self ..), update_eq_self]

/-- **A lie comes true.** If the reprogrammed point is called in this round, the new answer was among the lies about it,
so at most one penalty is lifted. -/
theorem withLies_update_le (hπ : ∀ p, 0 ≤ π p) (pos : ∀ h, 0 ≤ rest h) (hθ : 0 ≤ θ) (mild : 1 ≤ θ * π p)
    (hp : p ∈ calls) (y : R p) : withLies π calls rest (update h p y) ≤ (1 + θ) * withLies π calls rest h := by
  rw [← insert_erase hp]
  simp only [withLies, sum_powerset_insert (notMem_erase p calls), ← sum_add_distrib]
  rw [mul_sum]
  refine sum_le_sum fun J hJ => ?_
  have new : p ∉ J := fun mem => notMem_erase p calls (mem_powerset.1 hJ mem)
  have lied : variants (update h p y) (insert p J) = variants h (insert p J) := by
    ext h'
    simp +contextual [mem_variants]
  have truthful : variants (update h p y) J ⊆ variants h (insert p J) := fun h' mem =>
    lied ▸ mem_variants.2 fun q hq => mem_variants.1 mem q fun e => hq (mem_insert_of_mem e)
  have more := mul_le_mul_of_nonneg_left
    (min_le_min_left 1 (sum_le_sum_of_subset_of_nonneg truthful fun h' _ _ => pos h'))
    (prod_nonneg fun q (_ : q ∈ J) => hπ q)
  have lifted := mul_le_mul_of_nonneg_right mild ((term_nonneg hπ pos _ J).trans more)
  rw [lied, prod_insert new]
  linarith [term_nonneg hπ pos h J, mul_nonneg hθ (term_nonneg hπ pos h J)]

variable {point : ι → Q} (y : ∀ z, R (point z))

/-- Reprogramming at points that are not called in this round affects only the later rounds. -/
theorem withLies_stable (hπ : ∀ p, 0 ≤ π p) (pos : ∀ h, 0 ≤ rest h) (off : ∀ z ∈ Z, point z ∉ calls)
    (later : ∀ h, Stable Z η (rest h) fun z => rest (update h (point z) (y z))) :
    Stable Z η (withLies π calls rest h) fun z => withLies π calls rest (update h (point z) (y z)) := by
  have := Stable.sum (s := calls.powerset) fun J _ =>
    ((Stable.sum (s := variants h J) fun h' _ => later h').cap fun _ => sum_nonneg fun _ _ => pos _).const_mul
      (prod_nonneg fun q (_ : q ∈ J) => hπ q)
  refine le_of_eq_of_le (sum_congr rfl fun z hz => ?_) this
  refine congrArg (|· - _|) (sum_congr rfl fun J hJ => ?_)
  rw [sum_variants_update fun mem => off z hz (mem_powerset.1 hJ mem)]

/-- **Stability of the weight**, for distinct points whose penalty is at least `1 / θ`. Each call adds `1 + θ`. -/
theorem weight_stable (hπ : ∀ p, 0 ≤ π p) (distinct : Injective point) (hθ : 0 ≤ θ) (mild : ∀ z, 1 ≤ θ * π (point z))
    (target : α) {t : ParallelTree R α} (ht : t.Within r w allowed) : ∀ (Z : Finset ι) (h : ∀ q, R q),
    Stable Z (r * w * (1 + θ)) (weight π target t h) fun z => weight π target t (update h (point z) (y z)) := by
  refine ht.induction (fun a r Z h => ?_) fun calls next r narrow _ ih Z h => ?_
  · exact le_of_eq_of_le (by simp [weight]) (mul_nonneg (by positivity) (weight_nonneg hπ ..))
  set W := weight π target (.round calls next)
  have pos : ∀ h, 0 ≤ W h := weight_nonneg hπ _ _
  have few : ((Z.filter (point · ∈ calls)).card : ℝ) ≤ w := Nat.cast_le.2 <|
    (card_le_card_of_injOn point (fun z hz => (mem_filter.1 hz).2) distinct.injOn).trans narrow
  have called : ∑ z ∈ Z.filter (point · ∈ calls), |W (update h (point z) (y z)) - W h| ≤ w * ((1 + θ) * W h) := by
    refine (sum_le_sum (g := fun _ => (1 + θ) * W h) fun z hz => ?_).trans ?_
    · have : W (update h (point z) (y z)) ≤ (1 + θ) * W h :=
        withLies_update_le hπ (fun h => weight_nonneg hπ _ _ h) hθ (mild z) (mem_filter.1 hz).2 _
      exact abs_le.2 ⟨by linarith [pos (update h (point z) (y z)), mul_nonneg hθ (pos h)], by linarith [pos h]⟩
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right few (mul_nonneg (by linarith) (pos h))
  have others : ∑ z ∈ Z.filter (point · ∉ calls), |W (update h (point z) (y z)) - W h| ≤ r * w * (1 + θ) * W h :=
    withLies_stable y hπ (fun h => weight_nonneg hπ _ _ h) (fun z hz => (mem_filter.1 hz).2) fun h' =>
      le_of_eq_of_le (sum_congr rfl fun z hz => by
        have same : (fun q : calls => update h' (point z) (y z) q) = fun q : calls => h' q :=
          funext fun q => update_of_ne (fun e : q.1 = point z => (mem_filter.1 hz).2 (e ▸ q.2)) ..
        simp only [same]) (ih (fun q => h' q) _ h')
  rw [Stable, ← sum_filter_add_sum_filter_not Z (point · ∈ calls)]
  push_cast
  linarith

/-- **Stability of the score.** -/
theorem score_stable [Fintype ι] (hπ : ∀ p, 0 ≤ π p) (distinct : Injective point) (hθ : 0 ≤ θ)
    (mild : ∀ z, 1 ≤ θ * π (point z)) {tree : Seed → ParallelTree R α} (ht : ∀ x, (tree x).Within r w allowed)
    (target : α) (h : ∀ q, R q) :
    ∑ z, |score π tree target (update h (point z) (y z)) - score π tree target h| ≤ r * w * (1 + θ) :=
  le_trans ((Stable.sum fun x _ => weight_stable y hπ distinct hθ mild target (ht x) univ h).cap
    fun _ => sum_nonneg fun _ _ => weight_nonneg hπ ..) (mul_le_of_le_one_right (by positivity) (min_le_left ..))

end PRFDepth
