import RandomShortening.Basic.Naming
import RandomShortening.Hashing.Blocks

/-!
# A profitable bet gives a short list (Lemma 6.4)

The observer starts from the list of all vectors and sifts it again and again, each time keeping what passes one of a few
tables. Nearly all rows of high score stay on the list, whose length falls to `2 ^ poly(N)`. To name the final list it is
enough to name the tables, and these consist of `poly(N)` rows per dimension.
-/

noncomputable section

namespace RandomShortening.Hashing

open Finset Module Submodule

variable {F V ι : Type}

/-- A source code, given by its lengths. -/
structure SourceCode (V : Type) [Fintype V] where
  length : V → ℝ
  nonneg : ∀ x, 0 ≤ length x
  kraft : ∑ x, (2 : ℝ) ^ (-length x) ≤ 1

open Classical in
/-- Few tables have a short description. -/
theorem SourceCode.card_short_le [Fintype V] [Fintype ι] [DecidableEq ι] (c : SourceCode V) (σ : ℝ) :
    #{u : ι → V | ∑ i, c.length (u i) ≤ σ} ≤ (2 : ℝ) ^ σ := by
  have pos (x : ℝ) : 0 ≤ (2 : ℝ) ^ x := (Real.rpow_pos_of_pos two_pos x).le
  calc _ ≤ ∑ u : ι → V, (2 : ℝ) ^ σ * ∏ i, (2 : ℝ) ^ (-c.length (u i)) := by
        rw [card_filter, Nat.cast_sum]
        refine sum_le_sum fun u _ => ?_
        rw [← Real.rpow_sum_of_pos two_pos, ← Real.rpow_add two_pos, sum_neg_distrib]
        split_ifs
        · simpa using Real.one_le_rpow one_le_two (by linarith)
        · simpa using pos _
    _ = 2 ^ σ * ∏ _i : ι, ∑ x, (2 : ℝ) ^ (-c.length x) := by rw [← mul_sum, prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ 2 ^ σ := mul_le_of_le_one_right (pos σ) (prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => pos _) fun _ _ => c.kraft)

/-- If a random trial catches each good point with probability `δ`, then some `R` trials catch nearly all of them. -/
theorem exists_trials_catching {T : Type} (ν : Law V) (μ : Law T) {good : V → Prop} {catches : T → V → Prop} {δ : ℝ}
    (hδ : δ ≤ 1) (h : ∀ x, good x → δ ≤ μ.pr (catches · x)) (R : ℕ) :
    ∃ trials : Fin R → T, ν.pr (fun x => good x ∧ ∀ i, ¬catches (trials i) x) ≤ (1 - δ) ^ R := by
  obtain ⟨trials, best⟩ := (μ.iid (Fin R)).exists_le_ex fun trials => ν.pr fun x => good x ∧ ∀ i, ¬catches (trials i) x
  refine ⟨trials, best.trans ((Law.ex_comm ..).trans_le (ν.ex_le_const fun x => ?_))⟩
  show (μ.iid (Fin R)).pr (fun trials => good x ∧ ∀ i, ¬catches (trials i) x) ≤ _
  by_cases hx : good x
  · simp only [hx, true_and]
    rw [μ.pr_iid_forall fun u => ¬catches u x, Fintype.card_fin]
    exact pow_le_pow_left₀ (μ.pr_nonneg _) (by rw [Law.pr_not]; linarith [h x hx]) _
  · simpa [hx] using pow_nonneg (sub_nonneg.2 hδ) R

variable [Field F] [Finite F] [AddCommGroup V] [Module F V] [Fintype V] (p : Params F) (bet : Bet F V) {K r : ℕ} {h : ℝ}

/-- The fraction of the rows that have a high score and yet are not on the list. -/
def overlooked (n : ℕ) (ν : Law V) (L : Finset V) : ℝ := ν.pr fun x => 2 / p.N ≤ bet.score ν n x ∧ x ∉ L

/-- The codes of small bias whose rows take at most `h` bits on average to write down. -/
def writable (c : SourceCode V) (h : ℝ) : Set (Law V) := {ν | SmallBias F p.β ν ∧ ν.ex c.length ≤ h}

/-- The outcomes of sifting a list with one table. Each is short, there are few of them, and a vector of high score lies
in a random one with noticeable probability. -/
theorem exists_sifted_lists (dim : finrank F V = K) (small : K ≤ 2 ^ p.κ) (hr : 2 * r ≤ p.N) (c : SourceCode V)
    (one_le : 1 ≤ h) {s len : ℕ} (hs : p.N ≤ s) (long : p.N ^ 4 * s ≤ 2 * (len + s)) (fits : len + s ≤ p.a * K)
    {L : Finset V} (hL : #L ≤ 2 ^ (len + s)) :
    ∃ lists : Finset (Finset V), #lists ≤ (2 : ℝ) ^ (p.N ^ 2 * h * K) ∧ (∀ A ∈ lists, #A ≤ 2 ^ len) ∧
      ∀ ν ∈ writable p c h, ∃ μ : Law lists,
        ∀ x, x ∈ L ∧ 2 / p.N ≤ bet.score ν (K - r) x → 1 / (2 * p.N) ≤ μ.pr (x ∈ ·.1) := by
  classical
  have sizes := p.sizes
  have N_pos := p.N_pos_real
  obtain ⟨t, ht⟩ : ∃ t, t = 8 * p.N ^ 2 * s := ⟨_, rfl⟩
  have t_pos : 0 < t := ht ▸ Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega)
  have blocks : p.N ≤ t * p.N := Nat.le_mul_of_pos_left _ t_pos
  have bits : 2 * (4 * (p.a * (t * p.N)) + t * p.N) ≤ 2 * (len + s) :=
    calc _ = 16 * (4 * p.a + 1) * (p.N ^ 3 * s) := by rw [ht]; ring
      _ ≤ p.N * (p.N ^ 3 * s) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := le_of_eq_of_le (by ring) long
  have room : 4 * (t * p.N) ≤ K := (Nat.lt_of_mul_lt_mul_left (a := p.a) (by rw [Nat.mul_left_comm]; omega)).le
  obtain ⟨b, size⟩ : ∃ b, b + t * p.N + r = K + p.N := ⟨K + p.N - r - t * p.N, by omega⟩
  have budget : 1 ≤ h * K := one_le_mul_of_one_le_of_one_le one_le (Nat.one_le_cast.2 (by omega))
  -- A table is usable if it is short to write down and lets few entries through.
  let sifted (u : Slot b t p.N → V) : Finset V := {x ∈ L | Passes bet u x}
  let usable : Finset (Slot b t p.N → V) := {u | ∑ i, c.length (u i) ≤ 8 * p.N * (h * K) ∧ #(sifted u) ≤ 2 ^ len}
  refine ⟨insert ∅ (usable.image sifted), ?_, ?_, fun ν ⟨smallBias, cheap⟩ => ?_⟩
  · have few : #usable ≤ (2 : ℝ) ^ (8 * p.N * (h * K)) :=
      (Nat.cast_le.2 (card_le_card fun u hu => by simp_all [usable])).trans (c.card_short_le (ι := Slot b t p.N) _)
    have : (#(insert ∅ (usable.image sifted)) : ℝ) ≤ #usable + 1 := by
      exact_mod_cast (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
    have nine : (9 : ℝ) ≤ p.N := by exact_mod_cast (by omega : 9 ≤ p.N)
    refine le_trans (b := (2 : ℝ) ^ (8 * p.N * (h * K) + 1)) ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    · rw [Real.rpow_add two_pos, Real.rpow_one]
      linarith only [this, few, Real.one_le_rpow one_le_two (by positivity : (0 : ℝ) ≤ 8 * p.N * (h * K))]
    · have : 1 ≤ p.N * (h * K) := one_le_mul_of_one_le_of_one_le (by linarith only [nine]) budget
      nlinarith only [this, nine]
  · simp only [mem_insert, mem_image]
    rintro _ (rfl | ⟨u, hu, rfl⟩)
    exacts [Nat.zero_le _, (mem_filter.1 hu).2.2]
  · refine ⟨(ν.iid (Slot b t p.N)).map fun u =>
      if hu : u ∈ usable then ⟨sifted u, mem_insert_of_mem (mem_image_of_mem _ hu)⟩ else ⟨∅, mem_insert_self ..⟩,
      fun x ⟨listed, high⟩ => ?_⟩
    have passes := le_pr_passes bet (b := b) (by omega) t_pos high
    have manyPass := pr_many_pass_le bet smallBias dim small hr ht size hs room (by omega) hL
    have tooLong : (ν.iid (Slot b t p.N)).pr (fun u => 8 * p.N * (h * K) < ∑ i, c.length (u i)) ≤ 1 / (4 * p.N) := by
      refine (Law.pr_gt_le _ (fun u => sum_nonneg fun i _ => c.nonneg _) (by positivity)).trans ?_
      have rows : (#(univ : Finset (Slot b t p.N)) : ℝ) ≤ 2 * K := by norm_cast; simp; omega
      rw [Law.ex_pi_sum (fun _ => ν) univ fun _ => c.length, sum_const, nsmul_eq_mul, div_le_iff₀ (by positivity)]
      exact (mul_le_mul rows cheap (ν.ex_nonneg _ c.nonneg) (by positivity)).trans_eq (by field_simp; ring)
    have total : (1 : ℝ) / p.N = 1 / (2 * p.N) + (1 / (4 * p.N) + 1 / (4 * p.N)) := by field_simp; norm_num
    refine le_of_add_le_add_right (total ▸ passes |>.trans <| (Law.pr_le_add _ fun u hu => ?_).trans
      (add_le_add (Law.pr_map ..).ge ((Law.pr_or_le ..).trans (add_le_add tooLong manyPass))))
    by_cases ok : u ∈ usable
    · exact .inl (by rw [dite_eq_left ok]; exact mem_filter.2 ⟨listed, hu⟩)
    · exact .inr (by simpa only [usable, mem_filter, mem_univ, true_and, not_and_or, ← not_le] using ok)

/-- **One sifting.** With `N²` tables the observer shortens a long list by `s` bits and loses hardly any rows. -/
theorem sift (dim : finrank F V = K) (small : K ≤ 2 ^ p.κ) (hr : 2 * r ≤ p.N) (c : SourceCode V) (one_le : 1 ≤ h)
    {s len : ℕ} (hs : p.N ≤ s) (long : p.N ^ 4 * s ≤ len) (fits : len ≤ p.a * K) {L : Finset V} (hL : #L ≤ 2 ^ len) :
    CanName (p.N ^ 4 * h * K) (writable p c h) fun ν L' =>
      #L' ≤ 2 ^ (len - s) ∧ overlooked p bet (K - r) ν L' ≤ overlooked p bet (K - r) ν L + 1 / 2 ^ p.κ := by
  classical
  have sizes := p.sizes
  have twice : 2 * s ≤ len :=
    (Nat.mul_le_mul_right s ((by omega : 2 ≤ p.N).trans (Nat.le_self_pow (by decide) _))).trans long
  have split : len - 2 * s + 2 * s = len := by omega
  obtain ⟨lists, few, short, catches⟩ := exists_sifted_lists p bet dim small hr c one_le (s := 2 * s) (len := len - 2 * s)
    (by omega) (by rw [Nat.mul_left_comm]; omega) (by omega) (split.symm ▸ hL)
  let union (trials : Fin (p.N * p.N) → lists) : Finset V := univ.biUnion fun i => trials i
  refine ⟨univ.image union, (Nat.cast_le.2 card_image_le).trans ?_, fun ν hν => ?_⟩
  · simp only [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) few _).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  obtain ⟨μ, hμ⟩ := catches ν hν
  have N_large : (1 : ℝ) ≤ p.N := Nat.one_le_cast.2 (by omega)
  obtain ⟨trials, missed⟩ := exists_trials_catching ν μ (catches := fun A x => x ∈ A.1)
    ((div_le_one (by linarith)).2 (by linarith)) hμ (p.N * p.N)
  refine ⟨union trials, mem_image_of_mem _ (mem_univ _), ?_, ?_⟩
  · have : p.N * p.N ≤ 2 ^ s :=
      sq p.N ▸ (Nat.pow_le_pow_right (by omega) (by decide)).trans
        (p.N_pow_le.trans (Nat.pow_le_pow_right two_pos (by omega)))
    calc _ ≤ ∑ _i : Fin (p.N * p.N), 2 ^ (len - 2 * s) := card_biUnion_le.trans (sum_le_sum fun i _ => short _ (trials i).2)
      _ ≤ 2 ^ s * 2 ^ (len - 2 * s) := by simpa using Nat.mul_le_mul_right (2 ^ (len - 2 * s)) this
      _ = _ := by rw [← pow_add]; congr 1; omega
  · have rare := missed.trans <| (p.decay_le (by omega)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right p.κ p.a)))
    refine (ν.pr_le_add fun x ⟨high, lost⟩ => ?_).trans (add_le_add le_rfl rare)
    by_cases listed : x ∈ L
    · exact .inr ⟨⟨listed, high⟩, fun i hi => lost (mem_biUnion.2 ⟨i, mem_univ i, hi⟩)⟩
    · exact .inl ⟨high, listed⟩

/-- **The vectors of high score can be listed.** After `N⁵` siftings the list has `N⁵` bits left. -/
theorem list_high_scores (dim : finrank F V = K) (small : K ≤ 2 ^ p.κ) (hr : 2 * r ≤ p.N) (c : SourceCode V)
    (one_le : 1 ≤ h) :
    CanName (p.N ^ 9 * h * K) (writable p c h) fun ν L =>
      #L ≤ 2 ^ p.N ^ 5 ∧ overlooked p bet (K - r) ν L ≤ p.N ^ 5 / 2 ^ p.κ := by
  have sizes := p.sizes
  have N_pos : 0 < p.N ^ 4 := Nat.pow_pos (by omega)
  have N_large : (1 : ℝ) ≤ (p.N ^ 4 : ℕ) := Nat.one_le_cast.2 N_pos
  have after (i : ℕ) : ∃ len ≤ p.a * K, (p.N ^ 5 < len → len ≤ (1 - 1 / (2 * (p.N ^ 4 : ℕ)) : ℝ) ^ i * (p.a * K : ℕ)) ∧
      CanName (i * (p.N ^ 4 * h * K)) (writable p c h) fun ν L =>
        #L ≤ 2 ^ len ∧ overlooked p bet (K - r) ν L ≤ i / 2 ^ p.κ := by
    induction i with
    | zero =>
      refine ⟨_, le_rfl, by simp, (CanName.const univ fun ν _ => ⟨?_, by simp [overlooked]⟩).mono (by simp)⟩
      rw [card_univ, ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank (K := F), dim, pow_mul]
      exact Nat.pow_le_pow_left p.card_le K
    | succ i ih =>
      obtain ⟨len, fits, decay, named⟩ := ih
      rw [Nat.cast_succ, add_one_mul, add_div]
      rcases le_or_gt len (p.N ^ 5) with done | long
      · exact ⟨len, fits, by omega, (named.mono (le_add_of_nonneg_right (by positivity))).weaken fun ν _ L hL =>
          ⟨hL.1, le_add_of_le_of_nonneg hL.2 (by positivity)⟩⟩
      have hs : p.N ≤ len / p.N ^ 4 := (Nat.le_div_iff_mul_le N_pos).2 (le_of_eq_of_le (by ring) long.le)
      refine ⟨len - len / p.N ^ 4, (Nat.sub_le ..).trans fits, fun _ => ?_, named.bind fun L => .of_nonempty fun _ hL => ?_⟩
      · have gain : (len : ℝ) ≤ (len / p.N ^ 4 : ℕ) * (2 * (p.N ^ 4 : ℕ)) := by
          have := (Nat.lt_mul_div_succ len N_pos).le.trans (Nat.mul_le_mul_left _ (by omega : _ ≤ 2 * (len / p.N ^ 4)))
          exact_mod_cast this.trans_eq (by ring)
        rw [← div_le_iff₀ (by linarith only [N_large])] at gain
        rw [Nat.cast_sub (Nat.div_le_self ..), pow_succ' _ i, mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (decay long) ?_)
        · rw [sub_mul, one_mul, one_div_mul_eq_div]; linarith only [gain]
        · rw [sub_nonneg, div_le_one] <;> linarith only [N_large]
      · exact ((sift p bet dim small hr c one_le hs (Nat.mul_div_le ..) fits hL.2.1).subset fun _ h => h.1).weaken
          fun ν hν L' hL' => ⟨hL'.1, hL'.2.trans (add_le_add hν.2.2 le_rfl)⟩
  obtain ⟨len, -, decay, named⟩ := after (p.N ^ 4 * p.N)
  have done : len ≤ p.N ^ 5 := not_lt.1 fun long => by
    have start : ((p.a * K : ℕ) : ℝ) ≤ 2 ^ (p.κ + p.a) := by
      rw [add_comm, pow_add]; exact_mod_cast Nat.mul_le_mul Nat.lt_two_pow_self.le small
    have := (decay long).trans (mul_le_mul (p.decay_le N_pos) start (Nat.cast_nonneg _) (by positivity))
    rw [one_div_mul_cancel (by positivity)] at this
    have : len ≤ 1 := by exact_mod_cast this
    have : 0 < p.N ^ 5 := Nat.pow_pos (by omega)
    omega
  exact (named.mono (le_of_eq (by push_cast; ring))).weaken fun ν _ L hL =>
    ⟨hL.1.trans (Nat.pow_le_pow_right two_pos done), hL.2.trans_eq (by push_cast; ring)⟩

end RandomShortening.Hashing
