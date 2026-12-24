import ReversibleCircuits.Counts.Closeness
/-!
# This many gates are necessary (Section 4)

The obstacle is a wire that the circuit might never touch. The bias of its bit must fall to `2⁻ˢ`. And a circuit that misses the
wire keeps every pair of strings that differ only there as such a pair, which a uniform permutation does to `j` pairs with
probability at most `(2 / N)ʲ`.
-/
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n t r : ℕ} {μ : RandomPerm n} {u : Fin n} {ε q s : ℝ}

/-! ## A slow bias must fade -/

/-- If `r` steps are pointwise `ε`-close, they leave at most a fraction `ε` of a slow bias. Look where the bias is largest. -/
theorem HasSlowBias.pow_le (slow : HasSlowBias μ t q) (close : PointwiseClose (circuit μ r) t ε) (nonneg : 0 ≤ ε) :
    (1 - q) ^ r ≤ ε := by
  obtain ⟨f, hf, nonzero, eigen⟩ := slow
  obtain ⟨y, largest⟩ := Finite.exists_max fun x => |f x|
  have pos : 0 < |f y| := (ne_iff.1 nonzero).elim fun x hx => (abs_pos.2 hx).trans_le (largest x)
  have after : transition (circuit μ r) t *ᵥ f = (1 - q) ^ r • f := by
    have : Module.End.HasEigenvector (transition μ t).toLin' (1 - q) f := ⟨Module.End.mem_eigenspace_iff.2 eigen, nonzero⟩
    rw [transition_circuit, ← toLin'_apply, toLin'_pow, this.pow_apply]
  have ideal : (transition (unif _) t *ᵥ f) y = 0 := congrFun hf.transition_unif y
  refine (le_abs_self _).trans (le_of_mul_le_mul_right ?_ pos)
  calc |(1 - q) ^ r| * |f y| = |(transition (circuit μ r) t *ᵥ f) y - (transition (unif _) t *ᵥ f) y| := by
        rw [after, ideal, sub_zero, ← abs_mul]; rfl
    _ ≤ ∑ x, |transition (circuit μ r) t y x - transition (unif _) t y x| * |f x| := by
        simp only [mulVec, dotProduct, ← sum_sub_distrib, ← sub_mul, ← abs_mul]
        exact abs_sum_le_sum_abs ..
    _ ≤ ∑ x, ε * transition (unif _) t y x * |f x| := sum_le_sum fun x _ => by
        by_cases hx : Injective x
        · exact mul_le_mul_of_nonneg_right (close.abs_sub_le hx y) (abs_nonneg _)
        · simp [hf.supported x hx]
    _ = ε * (transition (unif _) t *ᵥ fun x => |f x|) y := by simp only [mulVec, dotProduct, mul_sum, mul_assoc]
    _ ≤ ε * |f y| := by
        rw [transition_mulVec]
        exact mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun _ => largest _) nonneg

/-! ## Pairs of strings must come apart -/

/-- A uniform permutation rarely keeps each element of `S` with its partner. Given that it does so for the earlier ones, the
partner of the next is no likelier to land in the right place than any of the elements not yet used. -/
theorem pr_keeps_partners_le {α : Type} [Fintype α] [DecidableEq α] {partner : α → α} (injective : Injective partner)
    {S : Finset α} (apart : ∀ a ∈ S, partner a ∉ S) (few : 4 * #S ≤ Fintype.card α) :
    ((unif (Perm α)).pr fun π => ∀ a ∈ S, π (partner a) = partner (π a)) ≤ (2 / Fintype.card α) ^ #S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S new ih =>
    rw [card_insert_of_notMem new] at few ⊢
    let Earlier (π : Perm α) := ∀ b ∈ S, π (partner b) = partner (π b)
    let p (c : α) := (unif (Perm α)).pr fun π => π c = partner (π a) ∧ Earlier π
    let used := insert a (S ∪ S.image partner)
    have unused : partner a ∉ used := by simpa [used, injective.eq_iff, new] using apart a (by simp)
    have same (c) (hc : c ∈ usedᶜ) : p c = p (partner a) := by
      have fixes {b} (hb : b ∈ used) : Equiv.swap (partner a) c b = b :=
        swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hb unused) (ne_of_mem_of_not_mem hb (mem_compl.1 hc))
      refine (pr_unif_comp (law_mul_right (Equiv.swap (partner a) c)) _).symm.trans (Law.pr_congr _ fun π => ?_)
      refine and_congr (by simp [fixes (b := a) (by simp [used])]) (forall₂_congr fun b hb => ?_)
      rw [Perm.mul_apply, Perm.mul_apply, fixes (b := b) (by simp [used, hb]), fixes (by simp [used, injective.eq_iff, hb])]
    have total : #usedᶜ * p (partner a) ≤ (2 / Fintype.card α) ^ #S :=
      calc _ = ∑ c ∈ usedᶜ, p c := by rw [sum_congr rfl same, sum_const, nsmul_eq_mul]
        _ ≤ ∑ c, p c := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Law.pr_nonneg ..
        _ = (unif _).pr Earlier := by
            rw [Law.pr_eq_sum_fiber _ Earlier fun π => π.symm (partner (π a))]
            simp only [p, symm_apply_eq, eq_comm (a := partner _)]
        _ ≤ _ := ih (fun b hb h => apart b (by simp [hb]) (by simp [h])) (by omega)
    have half : (Fintype.card α : ℝ) ≤ 2 * #usedᶜ := by
      have : #used ≤ #S + #S + 1 := (card_insert_le ..).trans (by grw [card_union_le, card_image_le])
      norm_cast
      rw [card_compl]
      omega
    simp only [forall_mem_insert]
    rw [pow_succ, ← mul_div_assoc, le_div_iff₀ (by norm_cast; omega)]
    linarith [mul_le_mul_of_nonneg_left half (show 0 ≤ p (partner a) from Law.pr_nonneg ..)]

/-- Half of the strings have a 0 on the wire `u`. -/
theorem two_mul_card_zero_at (u : Fin n) : 2 * #{x : Str n | x u = 0} = 2 ^ n := by
  rw [← Fintype.piFinset_univ, Fintype.card_filter_piFinset_const_eq_of_mem _ u (mem_univ 0)]
  simpa using mul_pow_sub_one u.pos.ne' 2

/-- The number `j` of pairs that we follow: they must be among the `t` strings, and take up at most half of all strings. -/
def pairCount (n t : ℕ) : ℕ := min t (2 ^ n / 2) / 2

/-- A permutation that is pointwise close to `t`-wise independent rarely commutes with a NOT gate. -/
theorem PointwiseClose.pr_commute_le (close : PointwiseClose μ t ε) (le_one : ε ≤ 1) (ht : t ≤ 2 ^ n) (u : Fin n) :
    μ.pr (Commute · (notGate u)) ≤ 2 * (2 / 2 ^ n) ^ pairCount n t := by
  have half := two_mul_card_zero_at u
  have fits : 2 * pairCount n t ≤ t ∧ 4 * pairCount n t ≤ 2 ^ n := by unfold pairCount; omega
  obtain ⟨S, zero, card⟩ := exists_subset_card_eq (s := {x : Str n | x u = 0}) (n := pairCount n t) (by omega)
  let Keeps (π : Perm (Str n)) := ∀ a ∈ S, π (notGate u a) = notGate u (π a)
  have ideal : (unif _).pr Keeps ≤ (2 / 2 ^ n) ^ pairCount n t := by
    have apart (a) (ha : a ∈ S) : notGate u a ∉ S := fun hb => by
      simpa [notGate_apply, (mem_filter.1 (zero ha)).2] using zero hb
    simpa only [card_str, card, Nat.cast_pow, Nat.cast_ofNat] using
      pr_keeps_partners_le (notGate u).injective apart (by rw [card, card_str]; omega)
  have real := close.event ht (S := S ∪ S.image (notGate u)) (by grw [card_union_le, card_image_le]; omega) (E := Keeps)
    fun π σ h same a ha => by rw [same a (by simp [ha]), same _ (by simp [ha]), h a ha]
  refine (μ.pr_mono (E' := Keeps) fun π h a _ => congrArg (· a) h.eq).trans ?_
  linarith [(abs_le.1 real).2, mul_le_of_le_one_left ((unif _).pr_nonneg Keeps) le_one]

/-- A sequence of steps commutes with `σ` if each of them does. -/
theorem prod_le_pr_commute (L : List (RandomPerm n)) (σ : Perm (Str n)) :
    (L.map fun μ => μ.pr (Commute · σ)).prod ≤ (inSequence L).pr (Commute · σ) := by
  induction L with
  | nil => exact (ite_eq_left (Commute.one_left σ)).ge
  | cons μ L ih =>
    calc _ ≤ μ.pr (Commute · σ) * (inSequence L).pr (Commute · σ) := mul_le_mul_of_nonneg_left ih (μ.pr_nonneg _)
      _ = (μ.prod (inSequence L)).pr fun p => Commute p.1 σ ∧ Commute p.2 σ := (Law.pr_prod_and ..).symm
      _ ≤ (μ.prod (inSequence L)).pr fun p => Commute (p.2 * p.1) σ := Law.pr_mono _ fun p h => h.2.mul_left h.1

theorem pow_le_pr_commute (μ : RandomPerm n) (σ : Perm (Str n)) (r : ℕ) :
    μ.pr (Commute · σ) ^ r ≤ (circuit μ r).pr (Commute · σ) :=
  le_of_eq_of_le (by simp) (prod_le_pr_commute (.replicate r μ) σ)

/-! ## The two lower bounds -/

theorem log_two_mul_le_of_pow_le {a p x : ℝ} (hp : Real.exp (-a) ≤ p) (h : p ^ r ≤ 2 ^ (-x)) : Real.log 2 * x ≤ r * a := by
  have := (pow_le_pow_left₀ (Real.exp_pos _).le hp r).trans h
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos, Real.exp_le_exp] at this
  linarith

/-- If a step commutes with a NOT gate with probability at least `e⁻ᵃ`, then for `t ≥ 2` it takes `Ω(n t / a)` steps. -/
theorem PointwiseClose.le_steps_of_commute {a : ℝ} (close : PointwiseClose (circuit μ r) t (2 ^ (-s))) (hs : 0 ≤ s) (ht : t ≤ 2 ^ n)
    (often : Real.exp (-a) ≤ μ.pr (Commute · (notGate u))) : Real.log 2 * ((n - 1) * pairCount n t - 1) ≤ r * a := by
  refine log_two_mul_le_of_pow_le often ((pow_le_pr_commute ..).trans ?_)
  refine (close.pr_commute_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) ht u).trans_eq ?_
  rw [show -((n - 1) * pairCount n t - 1 : ℝ) = 1 + (1 - n) * pairCount n t by ring, Real.rpow_add two_pos,
    Real.rpow_mul zero_le_two, Real.rpow_sub two_pos]
  simp

/-- What the lower bound needs of a step that touches some wire with probability at most `3 / n`: a bias that fades no faster
than that, and a NOT gate with which the step usually commutes. -/
structure MissesAWire (μ : RandomPerm n) (t : ℕ) : Prop where
  slow : ∃ q ≤ (3 / n : ℝ), HasSlowBias μ t q
  commutes : ∃ u, 1 - 3 / n ≤ μ.pr (Commute · (notGate u))

/-- The lower bound displayed in Section 4. -/
theorem MissesAWire.le_steps (misses : MissesAWire μ t) (hn : 3 < n) (ht : t ≤ 2 ^ n) (hs : 0 ≤ s)
    (close : PointwiseClose (circuit μ r) t (2 ^ (-s))) : (n - 3) / 3 * Real.log 2 * max s ((n - 1) * pairCount n t - 1) ≤ r := by
  obtain ⟨⟨q, small, slow⟩, u, commutes⟩ := misses
  have pos : (0 : ℝ) < n - 3 := sub_pos.2 (mod_cast hn)
  have rate : Real.exp (-(3 / (n - 3))) ≤ 1 - 3 / n :=
    calc _ ≤ (3 / (n - 3) + 1 : ℝ)⁻¹ := Real.exp_neg _ ▸ inv_anti₀ (by positivity) (Real.add_one_le_exp _)
      _ = _ := by rw [div_add_one pos.ne', inv_div, add_sub_cancel, one_sub_div (by linarith)]
  have both : Real.log 2 * max s ((n - 1) * pairCount n t - 1) ≤ r * (3 / (n - 3)) := by
    rw [mul_max_of_nonneg _ _ (Real.log_nonneg one_le_two)]
    exact max_le (log_two_mul_le_of_pow_le (by linarith) (slow.pow_le close (by positivity)))
      (close.le_steps_of_commute hs ht (rate.trans commutes))
  rw [← mul_div_assoc, le_div_iff₀ pos] at both
  linarith

/-- The number of pairs is at least `t / 4`, so the second bound is of order `n t`. -/
theorem le_pairCount (hn : 4 ≤ n) (two : 2 ≤ t) (ht : t ≤ 2 ^ n) : (n * t / 8 : ℝ) ≤ (n - 1) * pairCount n t - 1 := by
  obtain ⟨k, hk⟩ : 2 ^ 2 ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
  have quarter : (t : ℝ) ≤ 4 * pairCount n t := by norm_cast; unfold pairCount; omega
  have one : (1 : ℝ) ≤ pairCount n t := by norm_cast; unfold pairCount; omega
  have four : (4 : ℝ) ≤ n := mod_cast hn
  linarith [mul_le_mul_of_nonneg_left quarter n.cast_nonneg, mul_le_mul_of_nonneg_right four (pairCount n t).cast_nonneg]

/-! ## Each of our steps usually misses the first wire -/

theorem commute_notGate {S : Finset (Fin n)} {π : Perm (Str n)} (hπ : π ∈ actingOn S) (hu : u ∉ S) : Commute π (notGate u) :=
  actingOn_commute (disjoint_singleton_left.2 hu) (notGate_mem (mem_singleton_self u)) π hπ

theorem le_pr_commute {ι : Type} (ν : Law ι) {X : ι → Subgroup (Perm (Str n))} {S : ι → Finset (Fin n)}
    (le : ∀ i, X i ≤ actingOn (S i)) (u : Fin n) : 1 - ν.pr (u ∈ S ·) ≤ (groupWalk ν X).pr (Commute · (notGate u)) := by
  rw [← Law.pr_not, groupWalk, Law.pr_bind]
  exact ν.pr_le_ex (fun _ => Law.pr_nonneg ..) fun i hu => ((unif (X i)).pr_eq_one fun π => commute_notGate (le i π.2) hu).ge

section
variable (hn : 3 ≤ n) (pos : 0 < t) (ht : t ≤ 2 ^ n)
include hn pos ht

theorem missesAWire_allToAll : MissesAWire (allToAll n) t := by
  have := nonempty_triple hn
  have u : Fin n := ⟨0, by omega⟩
  refine ⟨⟨_, le_rfl, hasSlowBias_allToAll hn pos ht⟩, u, ?_⟩
  rw [allToAll_eq, ← pr_mem_wires u]
  exact le_pr_commute _ (fun _ => le_rfl) u

theorem missesAWire_widthTwo : MissesAWire (widthTwo n) t := by
  have := nonempty_triple hn
  have u : Fin n := ⟨0, by omega⟩
  refine ⟨⟨1 / n, by gcongr; norm_num, hasSlowBias_widthTwo hn pos ht⟩, u, ?_⟩
  rw [widthTwo_eq, ← pr_mem_wires u]
  exact le_pr_commute _ (gatesAt_le_actingOn _) u

theorem missesAWire_nearestNeighbour : MissesAWire (nearestNeighbour n) t := by
  have : Nonempty (Fin (n - 2)) := ⟨⟨0, by omega⟩⟩
  have three : (3 : ℝ) ≤ n := mod_cast hn
  have rare : (1 / (n - 2) : ℝ) ≤ 3 / n := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
  refine ⟨⟨_, rare, hasSlowBias_nearestNeighbour hn pos ht⟩, ⟨0, by omega⟩, ?_⟩
  rw [nearestNeighbour_eq]
  refine le_trans ?_ (le_pr_commute _ (fun _ => le_rfl) _)
  rw [pr_mem_wires_adjacent rfl]
  linarith

end

/-- Brickwork commutes with the NOT gate on the first wire whenever the one gate that touches this wire is the identity. (The
paper counts all the gates that would do, and gets `1/105`.) -/
theorem le_pr_commute_brickwork (hn : 3 ≤ n) (first : u.val = 0) : 1 / 40320 ≤ (brickwork n).pr (Commute · (notGate u)) := by
  rw [brickwork_eq]
  refine le_trans ?_ (prod_le_pr_commute ..)
  rw [List.map_map, ← List.prod_toFinset _ (nodup_brickOrder n), prod_eq_single_of_mem ⟨0, by omega⟩ (by simp [mem_brickOrder])]
  · refine le_of_eq_of_le ?_ ((unif (Perm (Str 3))).mass_le_pr (a := 1) ?_)
    · rw [mass_unif, Fintype.card_perm, card_str]
      norm_num [Nat.factorial]
    · exact (congrArg (Commute · _) (gateHom _).map_one).mpr (.one_left _)
  · refine fun l _ ne => (unif _).pr_eq_one fun σ => commute_notGate (gatesAt_le_actingOn ⊤ _ ⟨σ, trivial, rfl⟩) ?_
    simpa [mem_wires_adjacent, first, Fin.ext_iff] using ne

end ReversibleCircuits
