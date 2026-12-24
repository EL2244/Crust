import LowDegreeSharing.AlmostAll
import LowDegreeSharing.Background.Shearer

/-!
# A typical access structure is decided in the middle layers

Almost every access structure authorizes no coalition of much less than half the parties, and every coalition of much
more. The published schemes take this from Korshunov's description of almost all monotone functions. Much less than his
theorem is needed, and an entropy argument gives it.

Reveal a random access structure layer by layer, from the largest coalitions down. Call a coalition *free* if all its
proper supersets are authorized. The free coalitions of a layer can be chosen at will, so the entropy that remains is at
least their number. But a free coalition in the next layer down needs many of them to be authorized, and below the middle
this costs more entropy than it brings. So well below the middle, the expected number of free coalitions falls by a large
factor from each layer to the next.
-/

noncomputable section

namespace LowDegreeSharing

open Filter Finset Real

variable {n j : ℕ}

namespace AccessStructure

variable (Γ : AccessStructure n)

/-- The authorized coalitions of more than `j` parties. -/
def above (j : ℕ) (Γ : AccessStructure n) (A : Finset (Fin n)) : Prop := j < #A ∧ Γ.Authorizes A

theorem above_eq_iff {Γ Γ' : AccessStructure n} :
    Γ.above j = Γ'.above j ↔ ∀ A, j < #A → (Γ.Authorizes A ↔ Γ'.Authorizes A) := by
  simp [funext_iff, above]

open Classical in
/-- The free coalitions of `j` parties. -/
def free (j : ℕ) : Finset (Finset (Fin n)) := {A | #A = j ∧ ∀ i ∉ A, Γ.Authorizes (insert i A)}

variable {Γ}

theorem mem_free {A : Finset (Fin n)} : A ∈ Γ.free j ↔ #A = j ∧ ∀ i ∉ A, Γ.Authorizes (insert i A) := by simp [free]

theorem mem_free_of_authorizes {A : Finset (Fin n)} (size : #A = j) (h : Γ.Authorizes A) : A ∈ Γ.free j :=
  mem_free.2 ⟨size, fun i _ => Γ.mono (subset_insert i A) h⟩

theorem free_congr {Γ' : AccessStructure n} (h : Γ.above j = Γ'.above j) : Γ.free j = Γ'.free j := by
  ext A
  rw [mem_free, mem_free]
  exact and_congr_right fun size => forall₂_congr fun i hi =>
    above_eq_iff.1 h _ (by rw [card_insert_of_notMem hi]; omega)

/-- Keep the layers above `j`, and authorize any of the free coalitions. -/
theorem exists_layer_eq (hj : 0 < j) {X : Finset (Finset (Fin n))} (hX : X ⊆ Γ.free j) :
    ∃ Γ' : AccessStructure n, Γ'.above j = Γ.above j ∧ ∀ A, A ∈ X ↔ #A = j ∧ Γ'.Authorizes A := by
  have size (A) (h : A ∈ X) := (mem_free.1 (hX h)).1
  refine ⟨⟨fun A => Γ.above j A ∨ A ∈ X, ?_, ?_⟩, above_eq_iff.2 ?_, ?_⟩
  · exact fun h => h.elim (Γ.not_empty ·.2) fun h => hj.ne (size _ h)
  · rintro A B sub (h | h)
    · exact .inl ⟨h.1.trans_le (card_le_card sub), Γ.mono sub h.2⟩
    obtain rfl | proper := sub.eq_or_lt
    · exact .inr h
    obtain ⟨i, hi, sub⟩ := ssubset_iff.1 proper
    exact .inl ⟨size A h ▸ card_lt_card proper, Γ.mono sub ((mem_free.1 (hX h)).2 i hi)⟩
  all_goals simp only [above]; grind

end AccessStructure

open AccessStructure

/-- The entropy that is left in a random access structure once the layers above `j` are known. -/
def entropyLeft (n j : ℕ) : ℝ := (unif (AccessStructure n)).condEntropy id (above j)

/-- The expected number of free coalitions of `j` parties. -/
def expectedFree (n j : ℕ) : ℝ := (unif (AccessStructure n)).ex fun Γ => #(Γ.free j)

theorem expectedFree_nonneg (n j : ℕ) : 0 ≤ expectedFree n j := Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _

/-- Each free coalition is worth one bit of entropy. -/
theorem expectedFree_le_entropyLeft (hj : 0 < j) : expectedFree n j ≤ entropyLeft n j := by
  classical
  have := Fintype.ofFinite (AccessStructure n)
  rw [entropyLeft, Law.condEntropy_eq_ex, Law.ex_map]
  refine Law.ex_mono _ fun Γ => ?_
  have nonempty : ({Γ' | above j Γ' = above j Γ} : Finset _).Nonempty := ⟨Γ, by simp⟩
  rw [Law.map_id', unif_cond _ nonempty, Law.entropy_unifOn, le_logb_iff_pow_le one_lt_two (mod_cast nonempty.card_pos)]
  choose! complete same layer using fun X => exists_layer_eq (Γ := Γ) (X := X) hj
  norm_cast
  rw [← card_powerset]
  refine card_le_card_of_injOn complete (fun X hX => by simpa using same X (mem_powerset.1 hX)) fun X hX Y hY eq => ?_
  ext A
  rw [layer X (mem_powerset.1 hX), layer Y (mem_powerset.1 hY), eq]

/-- Layer `j + 1` has at most about one bit of entropy for each of its free coalitions, less `(n - j) / (j + 1)` bits for
each coalition that it leaves free in layer `j`. -/
theorem entropyLeft_succ_le (hj : j < n) : entropyLeft n (j + 1) ≤ entropyLeft n j +
    ((1 + 1 / (n - j : ℕ)) * expectedFree n (j + 1) - (n - j : ℕ) / (j + 1 : ℕ) * expectedFree n j) := by
  classical
  set μ := unif (AccessStructure n)
  let layer (A : Finset (Fin n)) (Γ : AccessStructure n) : Bool := #A = j + 1 ∧ Γ.Authorizes A
  have next : μ.condEntropy (above j) (above (j + 1)) ≤ μ.condEntropy (fun Γ A => layer A Γ) (above (j + 1)) := by
    refine μ.condEntropy_mono _ _ _ _ fun Γ _ Γ' _ higher => ⟨higher, fun same => above_eq_iff.2 fun A size => ?_⟩
    obtain eq | lt := (Nat.succ_le_of_lt size).eq_or_lt
    · simpa [layer, ← eq] using congrFun same A
    · exact above_eq_iff.1 higher A lt
  refine (μ.condEntropy_triangle id (above j) (above (j + 1))).trans (add_le_add le_rfl (next.trans ?_))
  rw [expectedFree, expectedFree, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_sub]
  refine le_of_le_of_eq ?_ (μ.ex_ex_cond (above (j + 1)) fun _ Γ =>
    (1 + 1 / (n - j : ℕ)) * #(Γ.free (j + 1)) - (n - j : ℕ) / (j + 1 : ℕ) * #(Γ.free j))
  rw [Law.condEntropy_eq_ex, Law.ex_map, Law.ex_map]
  refine μ.ex_mono fun Γ₀ => ?_
  set ν := μ.cond (above (j + 1) · = above (j + 1) Γ₀)
  have known (Γ) (h : Γ ∈ ν.support) : Γ.free (j + 1) = Γ₀.free (j + 1) :=
    free_congr ((Law.mem_support_cond (pr_unif_pos (E := (above (j + 1) · = above (j + 1) Γ₀)) ⟨Γ₀, rfl⟩)).1 h).2
  -- A coalition of `j` parties has `n - j` supersets in this layer, each of which has `j + 1` subsets in the next.
  refine (entropy_le_of_filled ν layer (Γ₀.free (j + 1)) (fun Γ hΓ A h => ?_) {A : Finset (Fin n) | #A = j}
    (fun A => Aᶜ.image (insert · A)) (Nat.sub_pos_of_lt hj) j.succ_pos (fun A hA => ?_) fun B hB => ?_).trans_eq ?_
  · exact known Γ hΓ ▸ mem_free_of_authorizes (of_decide_eq_true h).1 (of_decide_eq_true h).2
  · rw [card_image_of_injOn fun i hi _ _ => (insert_inj (mem_compl.1 hi)).1, card_compl, Fintype.card_fin,
      (mem_filter.1 hA).2]
  · refine (card_le_card fun A hA => ?_).trans ((card_image_le (f := B.erase)).trans (mem_free.1 hB).1.le)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_filter.1 hA).2
    exact mem_image.2 ⟨i, mem_insert_self i A, erase_insert (mem_compl.1 hi)⟩
  · rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const_mul, ← ν.ex_const #(Γ₀.free (j + 1))]
    congr 2
    · exact ν.ex_congr_support fun Γ hΓ => by rw [known Γ hΓ]
    · refine ν.ex_congr fun Γ => congrArg _ (congrArg _ (Finset.ext fun A => ?_))
      simp only [mem_filter, mem_univ, true_and, forall_mem_image, mem_compl, mem_free, layer, decide_eq_true_iff]
      exact and_congr_right fun size => forall₂_congr fun i hi => and_iff_right (size ▸ card_insert_of_notMem hi)

/-- The same, `k` layers below the middle. -/
theorem entropyLeft_step {k : ℕ} (low : 2 * (j + 1 + k) ≤ n) : entropyLeft n (j + 1) ≤ entropyLeft n j +
    ((1 + 2 / n) * expectedFree n (j + 1) - (1 + (2 * k + 1) * (2 / n)) * expectedFree n j) := by
  have low' : (2 * (j + 1 + k) : ℝ) ≤ n := mod_cast low
  have hj := j.cast_nonneg (α := ℝ)
  have hk := k.cast_nonneg (α := ℝ)
  refine (entropyLeft_succ_le (by omega)).trans (add_le_add le_rfl (sub_le_sub
    (mul_le_mul_of_nonneg_right ?_ (expectedFree_nonneg _ _)) (mul_le_mul_of_nonneg_right ?_ (expectedFree_nonneg _ _))))
  all_goals rw [Nat.cast_sub (by omega)]
  · exact add_le_add le_rfl ((div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith))
  · have half : (2 / n * (j + 1) : ℝ) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
    rw [Nat.cast_succ, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left half hk]

/-- Below the middle, the entropy that is left is hardly more than the number of free coalitions. -/
theorem entropyLeft_le (low : 2 * j ≤ n) : entropyLeft n j ≤ (1 + 2 / n) * expectedFree n j := by
  induction j with
  | zero =>
    refine le_of_eq_of_le (Law.condEntropy_eq_zero_iff.2 fun Γ _ Γ' _ same => ?_)
      (mul_nonneg (by positivity) (expectedFree_nonneg _ _))
    ext A
    obtain rfl | nonempty := A.eq_empty_or_nonempty
    exacts [iff_of_false Γ.not_empty Γ'.not_empty, above_eq_iff.1 same A nonempty.card_pos]
  | succ j ih =>
    have step := entropyLeft_step (k := 0) low
    rw [Nat.cast_zero] at step
    linarith [ih (by omega)]

/-- **Free coalitions die out.** At `k` layers below the middle, their expected number falls by a factor of `2 k` in
one layer. -/
theorem expectedFree_decay {k : ℕ} (low : 2 * (j + 1 + k) ≤ n) : 2 * k * expectedFree n j ≤ expectedFree n (j + 1) := by
  refine le_of_mul_le_mul_left ?_ (div_pos two_pos (Nat.cast_pos.2 (by omega : 0 < n)))
  linarith [entropyLeft_step low, entropyLeft_le (by omega : 2 * j ≤ n), expectedFree_le_entropyLeft (n := n) j.succ_pos]

theorem expectedFree_le {k t : ℕ} (low : 2 * (j + t + k) ≤ n) : (2 * k) ^ t * expectedFree n j ≤ 2 ^ n := by
  induction t generalizing j with
  | zero =>
    rw [pow_zero, one_mul]
    exact Law.ex_le_const _ fun Γ => mod_cast (card_le_univ _).trans_eq (by simp)
  | succ t ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (expectedFree_decay (by omega)) (by positivity)).trans (ih (by omega))

/-- So a small coalition is hardly ever authorized. -/
theorem fraction_small_authorized (n k t : ℕ) :
    (2 * k) ^ t * (fraction n fun Γ => ∃ A, Γ.Authorizes A ∧ 2 * (#A + t + k) ≤ n) ≤ 2 ^ n := by
  by_cases room : 2 * (t + k) ≤ n
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (expectedFree_le (n := n) (j := n / 2 - t - k) (k := k) (t := t) (by omega))
    refine Law.pr_le_ex _ (fun _ => Nat.cast_nonneg _) fun Γ ⟨A, authorized, small⟩ => ?_
    obtain ⟨B, sub, size⟩ := exists_superset_card_eq (s := A) (n := n / 2 - t - k) (by omega) (by simp; omega)
    exact Nat.one_le_cast.2 (card_pos.2 ⟨B, mem_free_of_authorizes size (Γ.mono sub authorized)⟩)
  · rw [fraction, Law.pr_eq_zero _ fun Γ ⟨A, _, small⟩ => by omega, mul_zero]
    positivity

theorem almostAll_authorized_large {θ : ℝ} (pos : 0 < θ) :
    AlmostAll fun n Γ => ∀ A, Γ.Authorizes A → n / 2 - θ * n ≤ #A := by
  obtain ⟨a, large⟩ := exists_nat_gt (4 / θ)
  rw [div_lt_iff₀ pos] at large
  obtain ⟨k, hk⟩ := exists_nat_ge ((2 : ℝ) ^ a / 2)
  refine .of_le (f := fun n => 1 - 1 / 2 ^ n) (by growth) ?_
  filter_upwards [show ∀ᶠ n : ℕ in atTop, k + 1 ≤ θ / 2 * n by growth] with n room
  set t := ⌈θ / 2 * n⌉₊
  have drop : (2 ^ n * 2 ^ n : ℝ) ≤ (2 * k) ^ t :=
    calc _ ≤ ((2 : ℝ) ^ a) ^ t := by
          rw [← pow_add, ← pow_mul]
          refine pow_le_pow_right₀ one_le_two ((Nat.cast_le (α := ℝ)).1 ?_)
          push_cast
          linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil (θ / 2 * n)) a.cast_nonneg,
            mul_le_mul_of_nonneg_right large.le n.cast_nonneg]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) t
  have rare := (mul_le_mul_of_nonneg_right drop (Law.pr_nonneg _ _)).trans (fraction_small_authorized n k t)
  rw [mul_assoc, mul_le_iff_le_one_right (by positivity), ← le_div_iff₀' (by positivity)] at rare
  refine le_fraction_of_rare rare fun Γ typical A authorized => ?_
  have : (n : ℝ) < 2 * (#A + t + k) := mod_cast not_le.1 fun small => typical ⟨A, authorized, small⟩
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ θ / 2 * n)]

/-- The dual authorizes the coalitions whose complements are unauthorized. The empty access structure is its own dual. -/
def AccessStructure.dual (Γ : AccessStructure n) : AccessStructure n where
  Authorizes A := Γ.Authorizes univ ∧ ¬Γ.Authorizes Aᶜ
  not_empty := by simp
  mono _ _ sub h := ⟨h.1, mt (Γ.mono (compl_subset_compl.2 sub)) h.2⟩

theorem AccessStructure.dual_involutive : Function.Involutive (dual (n := n)) := fun Γ => by
  ext A
  have := Γ.not_empty
  have : Γ.Authorizes A → Γ.Authorizes univ := Γ.mono (subset_univ A)
  simp only [dual, compl_compl, compl_univ]
  tauto

/-- **In almost every access structure, no unauthorized coalition is much larger than an authorized one.** -/
theorem almostAll_close_sizes {θ : ℝ} (pos : 0 < θ) :
    AlmostAll fun n Γ => ∀ A B, Γ.Authorizes A → ¬Γ.Authorizes B → #B ≤ #A + θ * n := by
  have large := almostAll_authorized_large (half_pos pos)
  have dualLarge : AlmostAll fun n Γ => ∀ A, Γ.dual.Authorizes A → n / 2 - θ / 2 * n ≤ #A :=
    large.congr fun n => (pr_unif_comp (law_bijective dual_involutive.bijective) _).symm
  refine (large.and dualLarge).mono (.of_forall fun n Γ ⟨large, dualLarge⟩ A B hA hB => ?_)
  have complement := dualLarge Bᶜ ⟨Γ.mono (subset_univ A) hA, by rwa [compl_compl]⟩
  have total : (#B + #Bᶜ : ℝ) = n := mod_cast (card_add_card_compl B).trans (Fintype.card_fin n)
  linarith [large A hA]

end LowDegreeSharing
