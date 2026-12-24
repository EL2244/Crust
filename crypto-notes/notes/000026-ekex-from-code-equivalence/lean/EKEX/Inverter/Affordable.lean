import EKEX.Inverter.Coin

/-! # Nearly every code has few enough bad candidates

A pass can put up with some bad candidates at the first coordinates, and with none later. Their mean number falls geometrically from one
coordinate to the next. So Markov's inequality takes care of the first coordinates, and a union bound of the others. -/

noncomputable section
namespace EKEX.Inverter
open Geometry Masks
variable {p N H u b : ℕ} [Modulus p] {I α : Type} [Coordinates I] {T β y r ξ ς : ℝ}

/-- The marked coordinates can be numbered first. -/
theorem exists_numbering {A : Finset I} (hI : Fintype.card I = N + 1) (hA : A.card = u) (le : u ≤ N + 1) :
    ∃ e : I ≃ Fin (N + 1), A = known e u := by
  classical
  have e : I ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hI
  have marked : Fin u ≃ A := Fintype.equivOfCardEq (by simp [hA])
  obtain ⟨σ, sends⟩ := Equiv.Perm.exists_extending_pair (fun i => e (marked i)) (Fin.castLE le)
    (e.injective.comp (Subtype.val_injective.comp marked.injective)) (Fin.castLE_injective _)
  refine ⟨e.trans σ, Finset.ext fun i => Iff.trans ⟨fun m => ?_, fun lt => ?_⟩ (mem_known _).symm⟩
  · obtain ⟨j, hj⟩ := marked.surjective ⟨i, m⟩
    have := sends j
    simp only [hj] at this
    simp [this]
  · exact e.injective (σ.injective (sends ⟨_, lt⟩)) ▸ (marked _).2

theorem card_known (e : I ≃ Fin (N + 1)) (le : u ≤ N + 1) : (known e u).card = u := by
  rw [Finset.card_equiv e (t := {i : Fin (N + 1) | i < u}) (by simp [mem_known]), Fin.card_filter_val_lt, min_eq_right le]

/-- With each image that is found, the mean number of bad candidates falls by the factor `r`. -/
theorem ex_bad_le {O : Observers} {e : I ≃ Fin (N + 1)} {f : Pointed p I → Pointed p I → ℝ} {o o' : I} {g : Code p I → ℝ} {scale z : ℝ}
    {d k : ℕ} (dist : O.Distinguisher T (known e u) f) (steady : Steady H (known e u) o o' (gap f o o') β y g scale z)
    (ho : o ∉ known e u) (ho' : o' ∉ known e u) (ne : o ≠ o') (sizes : 1000 ≤ N + 1 ∧ 2 * H ≤ N + 1 ∧ 8 ≤ u ∧ u ≤ N)
    (decays : Decays p (N - 7) H d k 150) (rate : 1 - 0.99997 * (d : ℝ) / (N - 7 : ℕ) ≤ r) (r0 : 0 < r) (β0 : 0 ≤ β) (m : ℕ) :
    ((randomCode p (Fin (N + 1)) H).ex fun Y => num (BadFor e f y Y (u + m))) ≤ (N + 1) * (β * r ^ m + 1 / 2 ^ 60) := by
  classical
  have hI : Fintype.card I = N + 1 := by simp [Fintype.card_congr e]
  have hA : (known e u).card = u := card_known e (by omega)
  simp only [num_eq_sum, Law.ex_sum, ← Law.pr_eq]
  refine (Finset.sum_le_sum (g := fun _ => β * r ^ m + 1 / 2 ^ 60) fun i _ => ?_).trans_eq (by simp [mul_add])
  by_cases lt : u + m < i
  swap
  · exact (Law.pr_eq_zero _ fun _ bad => lt bad.1).trans_le (by positivity)
  obtain ⟨g, steady⟩ := steady_everywhere (i := e.symm ⟨u + m, lt.trans i.2⟩) (i' := e.symm i) dist steady ho ho' ne
    (by simp [mem_known]) (by simp [mem_known]; omega) (by simp [Fin.ext_iff]; omega)
  have sub : known e u ⊆ known e (u + m) := fun j => by simp only [mem_known]; omega
  have bound := pr_bad_le (B := known e (u + m) \ known e u) steady decays (by omega) rate fun j => by
    simp only [Finset.mem_sdiff, Finset.mem_compl, mem_known, Finset.mem_insert, Finset.mem_singleton, e.eq_symm_apply, Fin.ext_iff]
    omega
  rw [Finset.union_sdiff_of_subset sub, Finset.card_sdiff_of_subset sub, hA, card_known e (by omega), Nat.add_sub_cancel_left,
    ← randomCode_restrict e, Law.pr_map] at bound
  exact (Law.pr_mono _ fun _ bad => bad.2).trans bound

/-- `Bad m` are the bad candidates for the `m`-th unmarked coordinate. Those of the first `b` coordinates cost a pass no more than
`ξ * r ^ m` of them would, and the later coordinates have none. -/
structure Affordable (b : ℕ) (ξ r : ℝ) (Bad : ℕ → Fin (N + 1) → Prop) : Prop where
  early : ∏ m ∈ Finset.range b, (1 + num (Bad m)) ≤ ∏ m ∈ Finset.range b, (1 + ξ * r ^ m)
  late : ¬∃ m < N + 1, ∃ i, Bad (b + m) i

variable {μ : Law α} {Bad : α → ℕ → Fin (N + 1) → Prop}
  (mean : ∀ m, (μ.ex fun Y => num (Bad Y m)) ≤ (N + 1) * (β * r ^ m + 1 / 2 ^ 60))
include mean

/-- The union bound over the `n` coordinates after the first `b`. -/
theorem pr_late_le (r1 : r < 1) (n : ℕ) :
    (μ.pr fun Y => ∃ m < n, ∃ i, Bad Y (b + m) i) ≤ (N + 1) * β * (r ^ b - r ^ (b + n)) / (1 - r) + n * (N + 1) / 2 ^ 60 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.exists_lt_succ_right]
    refine (Law.pr_or_le _ _ _).trans ((add_le_add ih ((Law.pr_le_ex _ (fun _ => num_nonneg _) fun Y some =>
      Nat.one_le_cast.2 (Nat.cast_pos.1 (num_pos some))).trans (mean (b + n)))).trans_eq ?_)
    have := (sub_pos.2 r1).ne'
    push_cast; field_simp; ring

/-- **Few codes have more bad candidates than a pass can afford.** -/
theorem pr_not_affordable (short : (N : ℝ) + 1 ≤ 2 ^ 14) (r0 : 0 < r) (r1 : r < 1) (β0 : 0 ≤ β) (ξ0 : 0 < ξ)
    (early : (N + 1) * (β * r ^ b + 1 / 2 ^ 60) ≤ ς * ξ * r ^ b) :
    (μ.pr fun Y => ¬Affordable b ξ r (Bad Y)) ≤ ς + (N + 1) * β * r ^ b / (1 - r) + 0.00009 := by
  classical
  have geometric (m : ℕ) (le : m ≤ b) : (N + 1) * (β * r ^ m + 1 / 2 ^ 60) ≤ ς * (ξ * r ^ m) := by
    have down := pow_le_pow_of_le_one r0.le r1.le le
    have gap : 0 ≤ ς * ξ - (N + 1) * β := nonneg_of_mul_nonneg_left (by linarith only [early, N.cast_nonneg (α := ℝ)]) (pow_pos r0 b)
    linarith only [early, mul_le_mul_of_nonneg_left down gap]
  have costly := pr_costly_le μ (bad := fun m Y => num (Bad Y m)) (ξ := fun m => ξ * r ^ m) b
    (fun _ _ => num_nonneg _) (fun _ => by positivity)
    (nonneg_of_mul_nonneg_left (le_trans (by positivity) (geometric b le_rfl)) (by positivity)) fun m lt => (mean m).trans (geometric m lt.le)
  have either := (Law.pr_or_le _ _ _).trans (add_le_add costly (pr_late_le (b := b) mean r1 (N + 1)))
  refine le_trans (le_trans (Law.pr_mono _ fun Y no => ?_) either) ?_
  · exact or_iff_not_imp_left.2 fun cheap => not_not.1 fun none => no ⟨not_lt.1 cheap, none⟩
  have pos := sub_pos.2 r1
  have tail : 0 ≤ (N + 1) * β * r ^ (b + (N + 1)) / (1 - r) := by positivity
  rw [mul_sub, sub_div, Nat.cast_succ]
  linarith only [tail, mul_le_mul short short (by positivity) (by positivity)]

end EKEX.Inverter
