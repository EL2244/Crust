import ConstantNoise.Simulation.Honest

/-!
# The three experiments

The hybrid argument moves from one experiment to the next by four comparisons, none of which needs an assumption: few
queries concern any one challenge, a uniform matrix hides the message, and there are two union bounds.
-/

noncomputable section
namespace ConstantNoise
open Function Classical
variable {U c qD q : ℕ} {A : Attacker U} {M : Fin U → KeyMatrix} {Z : Fin U × Fin c → Body}
  {m : Fin U × Fin c → Message}

/-! ## Facts about one run -/

/-- At most `q` chains are complete, and the tallies count them. -/
def Books.Counts (b : Books) (q : ℕ) : Prop :=
  ∃ done : Finset Chain, done.card ≤ q ∧ (∀ ch, ch ∈ done ↔ b.Complete ch) ∧
    ∀ salt, b.tally salt = (done.filter fun ch => (messageParts ch.1).2.1 = salt).card

/-- A chain has at least 128 steps. -/
theorem simulate_counts {T N : ℕ} (within : A.Within T qD N) (small : T / 153600 < 2 ^ 128) (M : Fin U → KeyMatrix)
    (Z : Fin U × Fin c → Body) (m) : ∀ o ∈ (simulate A M Z m).support, o.books.Counts (T / 153600 / 128) := by
  obtain ⟨B, fits⟩ := within.exists_cutOff
  have random := isRandom_randomOracle (Nat.le_add_left _ B)
  replace fits := fits _ (Nat.le_add_right B (2 ^ 27))
  have asks := within.queriesAtMost
  generalize T / 153600 = Q at *
  have run (H pk) (setup : Setup U c) (salt) : (outcomes A H pk setup salt).pr (·.books.Counts (Q / 128)) = 1 := by
    rw [outcomes, Law.pr_map, Law.pr_eq_one_iff]
    intro history mem
    obtain ⟨done, complete, tally⟩ := (booksAfter_follows H setup.matrixOf history).tally
    have lt {a : Chain × ℕ} (ha : a ∈ done ×ˢ Finset.range 128) : a.2 < chainLength a.1.2 :=
      (Finset.mem_range.1 (Finset.mem_product.1 ha).2).trans_le (le_chainLength _)
    have few := (asks.hashes pk).card_le mem (s := done ×ˢ Finset.range 128) (fun a => IsStep H a.1 a.2) (fun _ => ())
      (fun a ha =>
        let ⟨q, mem, step⟩ := asked_of_complete ((complete _).1 (Finset.mem_product.1 ha).1) (lt ha)
        ⟨q, mem, isHash_of_chainInput step, step⟩)
      fun a ha b hb q step step' _ => Prod.ext_iff.2 (step.unique step' (lt ha) (lt hb))
    rw [Finset.card_product, Finset.card_range, Fintype.card_unit] at few
    exact ⟨done, by omega, complete, fun salt =>
      (tally salt).trans (Nat.mod_eq_of_lt ((Finset.card_filter_le _ _).trans_lt (by omega)))⟩
  simp only [pr_eq_ex] at run
  simp only [← Law.pr_eq_one_iff, pr_eq_ex, random.ex_simulate fits, simulateWith, run, Law.ex_const]

theorem simulate_salts : (simulate A M Z m).pr (¬ Injective ·.salt) ≤ (U * c : ℕ) ^ 2 / 2 ^ 256 := by
  refine le_trans (le_of_eq ?_) (pr_repeated (I := Fin U × Fin c) (by simp) le_rfl)
  rw [← pr_unif_comp (law_entries _ (f := fun a : Header => a.salt) ((law_fst fun salt : Salt => salt).trans law_id))]
  simp only [simulate, pr_eq_ex, Law.ex_bind, Law.ex_map, Law.ex_const]

/-- **A uniform matrix hides the message.** -/
theorem simulate_hides (t : Fin U × Fin c) (m' : Message) (φ : Outcome U c → ℝ) :
    ((unif Body).ex fun Y => (simulate A M (update Z t Y) (update m t m')).ex φ) =
      (unif Body).ex fun Y => (simulate A M (update Z t Y) m).ex φ := by
  have shift (C : Fin U × Fin c → Message → Body) (ψ : (Fin U × Fin c → Body) → ℝ) (m : Fin U × Fin c → Message) :
      ((unif Body).ex fun Y => ψ fun s => update Z t Y s + C s (m s)) =
        (unif Body).ex fun Y => ψ fun s => if s = t then Y else Z s + C s (m s) := by
    conv_rhs => rw [← ex_unif_comp (law_add_right (C t (m t)))]
    exact Law.ex_congr _ fun Y => congrArg ψ (funext fun s => by by_cases e : s = t <;> simp [e])
  simp only [simulate, Law.ex_bind, Law.ex_comm (unif Body)]
  iterate 4 refine Law.ex_congr _ fun _ => ?_
  refine Law.ex_congr _ fun codes => ?_
  have both (ψ) := shift (fun s => codeword (innerCodeOf (codes.2 s))) fun Y => (Law.pi fun s => sim (Y s)).ex ψ
  refine (both _ _).trans (Eq.trans ?_ (both _ _).symm)
  simp +contextual only [update_of_ne, ne_eq, not_false_eq_true]

theorem pr_watchSalt {o : Outcome U c} (counts : o.books.Counts q) (le : q ≤ 2 ^ 119) (t : Fin U × Fin c) (m : Message) :
    (watchSalt o t m).pr (· = true) = o.books.tally (o.salt t) / 2 ^ 119 := by
  have below (l a : ℕ) (le : a ≤ 2 ^ l) : ((unif (Str l)).pr fun x => num x < a) = a / 2 ^ l := by
    refine (pr_unif_comp (law_bijective (Complexity.binEquiv l).symm.bijective) (·.val < a)).trans ?_
    simp [pr_unif, Fin.card_filter_val_lt, le]
  obtain ⟨done, few, -, tally⟩ := counts
  simp only [watchSalt, Law.pr_map, decide_eq_true_eq]
  exact below _ _ ((tally _).trans_le ((Finset.card_filter_le _ _).trans (few.trans le)))

/-- A complete chain with the right salt contains a fresh message with probability 2^-130. -/
theorem pr_fresh_message {o : Outcome U c} (counts : o.books.Counts q) (t : Fin U × Fin c) :
    (unif Message).pr (o.Asks t) ≤ o.books.tally (o.salt t) / 2 ^ 130 := by
  obtain ⟨done, -, complete, tally⟩ := counts
  have among (m) (asks : o.Asks t m) :
      m ∈ (done.filter fun ch => (messageParts ch.1).2.1 = o.salt t).image fun ch => (messageParts ch.1).2.2 := by
    obtain ⟨i, h⟩ := asks
    simp only [Finset.mem_image, Finset.mem_filter, complete]
    exact ⟨(messageInput (o.hash t.1) (o.salt t) m, i), by simp only [h, messageParts_messageInput, and_self]⟩
  refine (Law.pr_mono _ among).trans ?_
  rw [pr_unif_mem, card_messages, tally, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 Finset.card_image_le) (by positivity)

/-- If the salts are distinct, a complete chain concerns at most one challenge. -/
theorem sum_tally {o : Outcome U c} (counts : o.books.Counts q) (inj : Injective o.salt) (ν : Fin U) :
    ∑ t, o.books.tally (o.salt (ν, t)) ≤ q := by
  obtain ⟨done, few, -, tally⟩ := counts
  simp only [tally]
  rw [← Finset.card_biUnion]
  · exact (Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _)).trans few
  · exact fun t _ t' _ ne => Finset.disjoint_filter.2 fun ch _ e e' => ne (Prod.mk.inj (inj (e.symm.trans e'))).2

/-! ## The comparisons -/

variable [NeZero U] [NeZero c]

/-- The mean of `φ` over the simulation with the keys `M` and honest challenges. -/
def honestMean (A : Attacker U) (M : Fin U → KeyMatrix) (φ : Outcome U c → (Fin U × Fin c → Message) → ℝ) : ℝ :=
  (honestBodies c M).ex fun Z => (unif _).ex fun m => (simulate A M Z m).ex fun o => φ o m

theorem chance_keyExperiment (κ : Law KeyMatrix) : chance (keyExperiment A c) κ =
    κ.ex fun input => (unif _).ex fun ν => (honestKey.iid _).ex fun M =>
      honestMean (c := c) A (update M ν input) fun o m => if ∃ t, o.Asks (ν, t) (m (ν, t)) then 1 else 0 := by
  simp only [chance, keyExperiment, honestMean, Law.pr_bind, Law.pr_map, decide_eq_true_eq, ← Law.pr_eq]

/-- On noisy parities, the chosen challenge is like all others of its key. So it may be chosen after the run. -/
theorem chance_columnExperiment (watch) : chance (columnExperiment A c watch) lpnInput =
    (unif _).ex fun input => (unif _).ex fun ν => (honestKey.iid _).ex fun M =>
      honestMean A (update M ν input) fun o m => (unif _).ex fun t => (watch o (ν, t) (m (ν, t))).pr (· = true) := by
  simp only [chance, columnExperiment, lpnInput, honestMean, Law.pr_bind, Law.ex_bind, Law.ex_map, ex_unif_pair,
    Law.ex_comm (noisyParities _), Law.ex_comm _ (unif (Fin c))]
  simp only [Law.ex_comm (unif (Fin c)) (unif KeyMatrix), Law.ex_comm (unif (Fin c)) (unif (Fin U))]
  refine Law.ex_congr _ fun input => Law.ex_congr _ fun ν => Law.ex_congr _ fun t => Law.ex_congr _ fun M => ?_
  conv_rhs => rw [honestBodies, Law.ex_pi_update _ (ν, t)]
  simp only [honestBodies, update_self, Law.ex_comm (noisyParities _)]

theorem ite_exists_le {I : Type} [Fintype I] [Nonempty I] (E : I → Prop) :
    (if ∃ i, E i then 1 else 0 : ℝ) ≤ Fintype.card I * (unif I).ex fun i => if E i then 1 else 0 := by
  rw [← sum_eq_card_mul_ex_unif, Finset.sum_boole]
  split_ifs with h
  · exact Nat.one_le_cast.2 (Finset.card_pos.2 (h.imp fun i hi => by simpa using hi))
  · positivity

/-- On an honest key, the key experiment is the simulation on an honest input. -/
theorem union_over_keys : askChance A c ≤ U * chance (keyExperiment A c) honestKey := by
  rw [chance_keyExperiment, Law.ex_comm, Law.ex_congr _ fun ν => (Law.ex_comm _ _ _).trans
    (Law.ex_pi_update (fun _ : Fin U => honestKey) ν fun M => honestMean A M _).symm]
  simp only [askChance, honestMean, Law.ex_comm (unif (Fin U))]
  iterate 4 refine le_trans (Law.ex_mono _ fun _ => ?_) (Law.ex_const_mul _ _ _).le
  rename_i m o
  convert ite_exists_le fun ν => ∃ t, o.Asks (ν, t) (m (ν, t)) <;> simp

/-- On a uniform key, it runs the same simulation as a column experiment does on noisy parities. -/
theorem union_over_challenges :
    chance (keyExperiment A c) (unif _) ≤ c * chance (columnExperiment A c watchMessage) lpnInput := by
  rw [chance_keyExperiment, chance_columnExperiment]
  iterate 6 refine le_trans (Law.ex_mono _ fun _ => ?_) (Law.ex_const_mul _ _ _).le
  rename_i ν _ _ m o
  convert ite_exists_le fun t => o.Asks (ν, t) (m (ν, t)) <;> simp [watchMessage, Law.pr_pure]

variable (counts : ∀ (M : Fin U → KeyMatrix) (Z : Fin U × Fin c → Body) m, ∀ o ∈ (simulate A M Z m).support, o.books.Counts q)
  (le : q ≤ 2 ^ 119)
include counts le

/-- **Few queries concern any one challenge.** -/
theorem few_for_one_challenge :
    chance (columnExperiment A c watchSalt) lpnInput ≤ q / 2 ^ 119 / c + (U * c : ℕ) ^ 2 / 2 ^ 256 := by
  rw [chance_columnExperiment]
  refine Law.ex_le_const _ fun input => Law.ex_le_const _ fun ν => Law.ex_le_const _ fun M => Law.ex_le_const _ fun Z =>
    Law.ex_le_const _ fun m => le_trans ?_ (add_le_add le_rfl (simulate_salts (A := A) (M := update M ν input) (Z := Z) (m := m)))
  rw [Law.pr_eq, ← Law.ex_const (simulate A (update M ν input) Z m) (_ / (c : ℝ)), ← Law.ex_add]
  refine Law.ex_mono_support _ fun o mem => ?_
  split_ifs with inj
  · simp only [pr_watchSalt (counts _ _ _ o mem) le, ex_unif, ← Finset.sum_div, ← Nat.cast_sum, Fintype.card_fin, add_zero]
    gcongr
    exact sum_tally (counts _ _ _ o mem) inj ν
  · exact le_add_of_nonneg_of_le (by positivity) (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)

/-- On a uniform matrix the attacker can only guess the message. -/
theorem message_is_hidden :
    chance (columnExperiment A c watchMessage) (unif _) ≤ chance (columnExperiment A c watchSalt) (unif _) / 2 ^ 11 := by
  simp only [chance, columnExperiment, Law.pr_bind, ex_unif_pair (Ξ := KeyMatrix), ← Law.ex_div_const]
  refine Law.ex_mono _ fun input => ?_
  simp only [Law.ex_comm (unif Body)]
  refine Law.ex_mono _ fun t => Law.ex_mono _ fun M => Law.ex_mono _ fun Z => ?_
  conv_lhs => rw [← ex_unif_comp (law_update (K := fun _ : Fin U × Fin c => Message) t), ex_unif_pair]
  refine Law.ex_mono _ fun m => ?_
  simp only [simulate_hides, update_self, Law.ex_comm (unif Message)]
  refine Law.ex_mono _ fun Y => Law.ex_mono_support _ fun o mem => ?_
  simp only [pr_watchSalt (counts _ _ _ o mem) le, watchMessage, Law.pr_pure, decide_eq_true_eq, ← Law.pr_eq]
  exact (pr_fresh_message (counts _ _ _ o mem) t).trans_eq (by ring)

end ConstantNoise
