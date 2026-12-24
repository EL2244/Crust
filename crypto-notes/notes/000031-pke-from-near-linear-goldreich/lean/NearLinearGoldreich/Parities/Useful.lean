import NearLinearGoldreich.Parities.Chance

/-! # A place for the given samples (Steps 2 and 4 of Lemma 7.1)

A factor 2^-O(ν) that is spread over ν components is only a constant factor for most of them. This is used twice: for the
correlation of the predictor, and for the probability that it works. -/

noncomputable section
namespace NearLinearGoldreich.Recovery
open Classical Finset Function Pke

variable {T Z C : Type} [Finite T] [Nonempty T] [Finite Z] [Nonempty Z] [Finite C] [Nonempty C] {ν h : ℕ}

/-- The first i entries of a, followed by the other entries of a'. -/
def splice (i : ℕ) (a a' : Fin ν → T) : Fin ν → T := fun j => if j.val < i then a j else a' j

/-- The mean of G when its first i arguments are fixed. -/
def partialMean (G : (Fin ν → T) → ℝ) (i : ℕ) (a : Fin ν → T) : ℝ := (unif (Fin ν → T)).ex fun a' => G (splice i a a')

theorem partialMean_eq (G : (Fin ν → T) → ℝ) (i : Fin ν) (a : Fin ν → T) :
    partialMean G i a = (unif T).ex fun t => partialMean G (i + 1) (update a i t) := by
  rw [partialMean, ex_update i, Law.ex_comm]
  refine ex_congr _ fun t => ex_congr _ fun a' => congrArg G (funext fun j => ?_)
  unfold splice
  by_cases same : j = i
  · simp [same]
  · rw [update_of_ne same, update_of_ne same]
    have := Fin.val_ne_of_ne same
    exact if_congr (by omega) rfl rfl

/-- The index i is useful if, for some values of the earlier arguments, averaging over argument i loses at most a
factor 4. -/
def Useful (G : (Fin ν → T) → ℝ) (i : Fin ν) : Prop := ∃ a μ, 0 < μ ∧
  (∀ t, |partialMean G (i + 1) (update a i t)| ≤ μ) ∧ μ / 4 ≤ |(unif T).ex fun t => partialMean G (i + 1) (update a i t)|

/-- If a function of 2h arguments has mean 4^-h, then h indices are useful. -/
theorem many_useful {G : (Fin (2 * h) → T) → ℝ} (bounded : ∀ a, |G a| ≤ 1) (mean : 1 / 4 ^ h ≤ |(unif _).ex G|) :
    ∃ U : Finset (Fin (2 * h)), h ≤ #U ∧ ∀ i ∈ U, Useful G i := by
  have climb (i : ℕ) (le : i ≤ 2 * h) : ∃ (a : Fin (2 * h) → T) (U : Finset (Fin (2 * h))),
      (∀ j ∈ U, j.val < i ∧ Useful G j) ∧ (4 : ℝ) ^ i ≤ 4 ^ (h + #U) * |partialMean G i a| := by
    induction i with
    | zero =>
      refine ⟨Classical.arbitrary _, ∅, by simp, ?_⟩
      rw [div_le_iff₀ (by positivity), mul_comm] at mean
      simpa [partialMean, show ∀ a a' : Fin (2 * h) → T, splice 0 a a' = a' from fun _ _ => rfl] using mean
    | succ i ih =>
      obtain ⟨a, U, useful, large⟩ := ih (by omega)
      have pos : (0 : ℝ) < 4 ^ (h + #U) := by positivity
      have pos' : (0 : ℝ) < 4 ^ i := by positivity
      obtain ⟨t, best⟩ := Finite.exists_max fun t => |partialMean G (i + 1) (update a ⟨i, le⟩ t)|
      rw [partialMean_eq G ⟨i, le⟩] at large
      have grows := mul_le_mul_of_nonneg_left (abs_ex_le (unif T) best) pos.le
      have old (j) (hj : j ∈ U) : j.val < i + 1 ∧ Useful G j := ⟨Nat.lt_succ_of_lt (useful j hj).1, (useful j hj).2⟩
      by_cases now : Useful G ⟨i, le⟩
      · refine ⟨update a ⟨i, le⟩ t, insert ⟨i, le⟩ U, fun j hj => (mem_insert.1 hj).elim (· ▸ ⟨i.lt_succ_self, now⟩) (old j), ?_⟩
        rw [card_insert_of_notMem fun mem => Nat.lt_irrefl _ (useful _ mem).1, ← add_assoc, pow_succ, pow_succ]
        linarith
      · refine ⟨update a ⟨i, le⟩ t, U, old, ?_⟩
        have jump := mul_le_mul_of_nonneg_left (not_le.1 fun close =>
          now ⟨a, _, pos_of_mul_pos_right (pos'.trans_le (large.trans grows)) pos.le, best, close⟩).le pos.le
        rw [pow_succ]
        linarith
  obtain ⟨a, U, useful, large⟩ := climb _ le_rfl
  refine ⟨U, ?_, fun i hi => (useful i hi).2⟩
  have le := large.trans (mul_le_of_le_one_right (by positivity) (abs_ex_le _ fun _ => bounded _))
  have := (Nat.pow_le_pow_iff_right (show 1 < 4 by decide)).1 (show 4 ^ (2 * h) ≤ 4 ^ (h + #U) by exact_mod_cast le)
  omega

/-- **Lemma 7.3.** There are ν independent components and further coins. Suppose that for each i, only one value in 256
of component i gives the event `E i` a probability of θ. Then it is rare that h of the events occur. -/
theorem pr_many_le (E : Fin ν → (Fin ν → Z) × C → Prop) {θ : ℝ} (θ0 : 0 ≤ θ)
    (rare : ∀ i, ((unif Z).pr fun z => θ ≤ (unif ((Fin ν → Z) × C)).pr fun w => E i (update w.1 i z, w.2)) ≤ 1 / 256) :
    ((unif _).pr fun w => ∃ U : Finset (Fin ν), h ≤ #U ∧ ∀ i ∈ U, E i w) ≤ ν * θ + 2 ^ ν / 256 ^ h := by
  let H (i : Fin ν) (z : Z) : Prop := θ ≤ (unif ((Fin ν → Z) × C)).pr fun w => E i (update w.1 i z, w.2)
  let weight (i : Fin ν) (z : Z) : ℝ := if H i z then 256 else 1
  have one (i z) : 1 ≤ weight i z := by simp only [weight]; split_ifs <;> norm_num
  have unexpected (i : Fin ν) : ((unif ((Fin ν → Z) × C)).pr fun w => E i w ∧ ¬H i (w.1 i)) ≤ θ := by
    rw [← ((isPart_update (K := fun _ : Fin ν => Z) i).fst (Ξ := C)).law_set, law_prod', Law.pr_bind]
    refine Law.ex_le_const _ fun z => ?_
    simp only [pr_law, update_self]
    by_cases hz : H i z
    · simpa [hz, Law.pr] using θ0
    · exact (Law.pr_mono _ fun _ => And.left).trans (not_le.1 hz).le
  have heavy : ((unif (Fin ν → Z)).pr fun z => (256 : ℝ) ^ h ≤ ∏ i, weight i (z i)) ≤ 2 ^ ν / 256 ^ h := by
    refine (Law.pr_ge_le _ (fun z => prod_nonneg fun i _ => zero_le_one.trans (one i _)) (by positivity)).trans
      (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [ex_unif_prod weight]
    refine (prod_le_prod₀ (g := fun _ => (2 : ℝ)) (fun i _ => Law.const_le_ex _ fun z => zero_le_one.trans (one i z)) fun i _ => ?_).trans_eq
      (by simp)
    rw [ex_congr _ (ψ := fun z => 1 + 255 * if H i z then 1 else 0) fun z => by simp only [weight]; split_ifs <;> norm_num,
      Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    linarith [show (unif Z).pr (H i) ≤ 1 / 256 from rare i]
  rw [← pr_unif_fst (Ξ := C)] at heavy
  have some := Law.pr_exists_le_card_mul_const _ unexpected
  rw [Fintype.card_fin] at some
  refine le_trans (Law.pr_mono _ fun w ⟨U, many, all⟩ => or_iff_not_imp_left.2 fun none => ?_) ((Law.pr_or_le _ _ _).trans (add_le_add some heavy))
  have sub : U ⊆ univ.filter fun i => H i (w.1 i) := fun i hi => (mem_filter_univ i).2 (not_not.1 fun no => none ⟨i, all i hi, no⟩)
  simp only [weight]
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  exact pow_le_pow_right₀ (by norm_num) (many.trans (card_le_card sub))

end NearLinearGoldreich.Recovery
