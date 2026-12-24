import RedrawFloors.ChainInstance
import RedrawFloors.ChainCostStatement
import RedrawFloors.MainLengths
import RedrawFloors.GameChecks
import RedrawFloors.LevelFloors
/-! The lower bounds (c) to (e), applied to chain trees, and checks on the scheme. -/
open Real
noncomputable section
namespace PlainSigFloors
namespace Chain

lemma msgs (n : ℕ) : 2 ^ (2 * n) ≤ Fintype.card (Fin (2 ^ (2 * n))) := by simp
lemma up_one {a l : ℕ} (h : a ≤ 2 ^ l) : (a : ℝ) ≤ 2 ^ ((l : ℝ) + 1) :=
  le_trans (by exact_mod_cast h) (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith) |>.trans' (rpow_natCast 2 l).ge)

example (c : ℕ) (hc : 3 ≤ c) : ∃ n0 : ℕ, ∀ n ≥ n0, ∃ v l : ℕ,
    (1 - 1 / 2) * (n : ℝ) * logb 2 (2 ^ n : ℕ) * (n - logb 2 (2 ^ n : ℕ) / 2)
      ≤ l * logb 2 (exp 1 + exp 1 * v * n / l) * logb 2 ((n ^ c : ℕ) * v) ∧
    l * logb 2 (exp 1 + exp 1 * v * n / l) * logb 2 ((n ^ c : ℕ) * v) ≤ 150 * (c + 3) * (n : ℝ) ^ 3 := by
  obtain ⟨K, H⟩ := main_c (1 / 2) c (by norm_num)
  obtain ⟨n0, R⟩ := range_top K
  refine ⟨n0 + 4 ^ 13, fun n hn => ?_⟩
  obtain ⟨⟨enc, hA⟩, h⟩ := chain_instance n (by omega)
  obtain ⟨Q0, qS, v, l, a1, a2, -, a3, a4, -, a5⟩ := h enc hA _ c _ (Nat.pow_le_pow_right (by omega) hc) le_rfl (msgs n)
  exact ⟨v, l, H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l a1 (R n (by omega)) (a2 _ le_rfl).2.2 (by exact_mod_cast a3)
    (up_one a4), a5⟩

set_option synthInstance.maxSize 2000 in
example (c : ℕ) (hc : 3 ≤ c) : ∃ n0 : ℕ, ∀ n ≥ n0, ∃ l : ℕ,
    (1 - 1 / 2) * (n : ℝ) * logb 2 (2 ^ n : ℕ) * (n - logb 2 (2 ^ n : ℕ) / 2) ≤ l * logb 2 ((n ^ c : ℕ) * l / n) ∧
    l * logb 2 ((n ^ c : ℕ) * l / n) ≤ 30 * (c + 3) * (n : ℝ) ^ 3 := by
  obtain ⟨K, H⟩ := main_d (1 / 2) c (by norm_num)
  obtain ⟨n0, R⟩ := range_top K
  refine ⟨n0 + 4 ^ 13, fun n hn => ?_⟩
  obtain ⟨⟨enc, lst, hA, hl⟩, h⟩ := fixed_instance n (by omega)
  obtain ⟨Q0, qS, v, l, a1, a2, a0, a3, a4, -, a5⟩ :=
    h enc lst hA hl _ c _ (Nat.pow_le_pow_right (by omega) hc) le_rfl (msgs n)
  exact ⟨l, H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l a1 (R n (by omega)) (a2 _ le_rfl).2.1 a0 (by exact_mod_cast a3)
    (up_one a4), a5⟩

example (ε : ℝ) (e0 : 0 < ε) : ∃ n0 : ℕ, ∀ n ≥ n0, ∃ L : ℕ,
    (1 - ε) * (n : ℝ) ^ 2 ≤ L ∧ L ≤ (1 + ε) * (n : ℝ) ^ 2 := by
  obtain ⟨K, H⟩ := main_e ε 2 e0
  obtain ⟨n0, R⟩ := slot_instance.2 ε e0
  refine ⟨n0 + 4 ^ 13 + ⌈K⌉₊, fun n hn => ⟨(n + 5 * tOf n) ^ 2, ?_, by exact_mod_cast R n (by omega)⟩⟩
  obtain ⟨⟨enc, lst, hA, hD, hl⟩, h⟩ := slot_instance.1 n (by omega)
  obtain ⟨⟨Q0, qS, v, a1⟩, a2, -, a3, a4⟩ := h enc lst hA hD hl _ 2 _ le_rfl le_rfl (msgs n)
  refine H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1 (Nat.ceil_le.1 (by omega)) (a2 _ le_rfl).2.1 a3 ?_
  rw [← Nat.cast_mul]
  exact (up_one a4).trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

open scoped Classical in
/-- With one depth vector for all digests, the slot has no level lam > 0. -/
theorem constant_depths_no_level {w : ℕ} {K V Y M : Type} [Fintype K] [Fintype V] [Inhabited V] [Fintype Y]
    [Nonempty Y] [Fintype M] [Nontrivial M] (rV : Y → V) (e : K → Fin (w + 1)) (lam : ℝ) (hl : 0 < lam) :
    ¬ (SLOT rV (fun _ => e) M).Level lam 1 := by
  obtain ⟨m', m, hm⟩ := exists_pair_ne M
  refine replay_no_level _ m m' hm (fun z f r => ?_) lam hl
  obtain ⟨H, sH, -⟩ := ev_spec (α := Unit) rV (rV z) f Finset.univ default
  have hH := fun p => (sH.1 p (Finset.mem_univ p)).symm
  obtain ⟨v1, s1, t1⟩ := ev_spec (α := V × V) rV (rV z) f (tree u0) default
  obtain ⟨v2, s2, t2⟩ := ev_spec (α := V × (K → V)) rV (rV z) f chains default
  obtain ⟨v3, s3, t3⟩ := ev_spec (α := Bool) rV default f (path u0 s0 e)
    (put (fun g => H (.ch u0 s0 g (e g).rev), default))
  have e1 := (s1.up hH (fun p hp => ⟨fun _ => rfl, fun q hq hn => absurd (tree_closed hp q hq) hn⟩) _ (top_mem _)).1
  have e2 := fun g => (s2.up hH (fun p hp => ⟨fun _ => rfl, fun q hq hn => absurd (chains_closed p hp q hq) hn⟩) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (g, (e g).rev)))).1
  simp only [Scheme.pk, Scheme.sk, SLOT, gen, sign1, Q.run, (t1 _).1, (t2 _).1, e2, (t3 _).1, decide_eq_true_eq]
  exact (path_hon (s := s0) (e := e) hH (by convert s3)).trans e1.symm

open scoped Classical in
/-- With one digest for all messages, the tree has no level lam > 0. -/
theorem constant_digest_no_level {L h w c : ℕ} {K K' V Y M : Type} [Fintype K] [Fintype K'] [Fintype V]
    [Inhabited V] [Fintype Y] [Nonempty Y] [Fintype M] [Nontrivial M] (hL : 1 ≤ L) (rV : Y → V) (rI : Y → Idx L h)
    (d : K' → Word c) (enc : V → K → Fin (w + 1)) (lam : ℝ) (hl : 0 < lam) :
    ¬ (CHAIN rV rI (fun _ => d) enc M).Level lam 1 := by
  obtain ⟨m', m, hm⟩ := exists_pair_ne M
  refine replay_no_level _ m m' hm (fun z f r => ?_) lam hl
  obtain ⟨H, sH, -⟩ := ev_spec (α := Unit) rV (rV z) f Finset.univ default
  have hH := fun p => (sH.1 p (Finset.mem_univ p)).symm
  obtain ⟨R, hR⟩ : ∃ R, R = rV (f (.salt (rV z) m)) := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = rI (f (.ix (rV z) m)) := ⟨_, rfl⟩
  obtain ⟨v1, s1, t1⟩ := ev_spec (α := V × V) rV (rV z) f (tree fun _ => none) default
  obtain ⟨v2, s2, t2⟩ := ev_spec (α := Sig L h c K K' V) rV (rV z) f (all i) default
  obtain ⟨v3, s3, t3⟩ := ev_spec (α := Bool) rV default f (fpath i d) (putF (opening enc R i d H).2.2.1)
  have e1 := (s1.up hH (fun p hp => ⟨fun _ => rfl, fun q hq hn => absurd (tree_closed hp q hq) hn⟩) _ (top_mem _)).1
  have e2 := loc_opening (enc := enc) R i d v2 H fun p hp =>
    (s2.up hH (fun p hp => ⟨fun _ => rfl, fun q hq hn => absurd (all_closed p hp q hq) hn⟩) _ hp.1).1
  have e3 := (s3.up hH (fun p hp => ⟨fun s => absurd s (fpath_kids hp).1, fun q hq hn => by
    rcases (fpath_kids hp).2 q hq with e | ⟨g, rfl⟩ | ⟨g, j, rfl⟩
    · exact absurd e hn
    · rfl
    · simp [putF, opening]⟩) _ (mem_fpath.2 (Or.inr rfl))).1
  have := climb_hon (enc := enc) (R := R) (idx := i) (d := d) hH L le_rfl
  rw [root_zero hL, root_last] at this
  simp only [Scheme.pk, Scheme.sk, CHAIN, gen, sign, Q.run, (t1 _).1, ← hR, ← hi, (t2 _).1, e1, e2]
  exact (t3 _).1.trans (by rw [← e3] at this; exact this)

/-- Reflecting the depths brings a constant sum down to at most half of k w. -/
lemma half_sum {w k : ℕ} {V : Type} [Fintype V] (h : Fintype.card V * (k * w + 1) ≤ (w + 1) ^ k) :
    ∃ enc : V → Fin k → Fin (w + 1), Anti enc ∧ ∀ x, ∑ g, (enc x g : ℕ) ≤ k * w / 2 := by
  obtain ⟨enc, D, hA, hD⟩ := constSumExists w (Fin k) V (by simpa using h)
  by_cases hd : D ≤ k * w / 2
  · exact ⟨enc, hA, fun x => (hD x).trans_le hd⟩
  refine ⟨fun x g => (enc x g).rev, fun x y H => (hA y x fun g => Fin.rev_le_rev.1 (H g)).symm, fun x => ?_⟩
  have : ∑ g, ((enc x g).rev : ℕ) + ∑ g, (enc x g : ℕ) = k * w := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => w) fun g _ => by
      have := (enc x g).2
      rw [Fin.val_rev]; omega]
    simp
  have := hD x
  dsimp only
  omega

set_option exponentiation.threshold 107424 in
/-- Nine levels of arity 2 ^ 8, 38 chains of 15 steps opened at depths of sum at most 285, 31 groups of 2 ^ 10
secrets, and values of 142 bits: level 128 for 2 ^ 64 signatures of 107424 bits, with v = 2989 and q = 2 ^ 21. -/
theorem chain_128 : (∃ enc : Word 142 → Fin 38 → Fin (15 + 1), Anti enc ∧ ∀ x, ∑ g, (enc x g : ℕ) ≤ 285) ∧
    ∀ enc : Word 142 → Fin 38 → Fin (15 + 1), Anti enc → (∀ x, ∑ g, (enc x g : ℕ) ≤ 285) →
      ∀ (M : Type) [Fintype M] [Nonempty M], 2 ^ 256 ≤ Fintype.card M →
        let sc := CHAIN (fun y : Triple 142 9 8 10 31 => y.1) (fun y => y.2.1) (fun y => y.2.2) enc M
        sc.Main 3 (128 : ℕ) 156160 1500676 2989 (2 ^ 21) ∧ sc.Levels (128 : ℕ) (2 ^ 64) ∧
          Fintype.card (Sig 9 8 10 (Fin 38) (Fin 31) (Word 142)) = 2 ^ 107424 := by
  refine ⟨half_sum (k := 38) (w := 15) (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide +kernel),
    fun enc hA hD M _ _ hM => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := chain_forge_bound 9 8 15 10 (Fin 38) (Fin 31) (Word 142) _ M
    (fun y : Triple 142 9 8 10 31 => y.1) (fun y => y.2.1) (fun y => y.2.2) enc 285 27 38 31 2989
    ⟨bal_equiv (Equiv.refl _), bal_equiv (Equiv.prodComm _ _ |>.trans (Equiv.prodAssoc _ _ _)),
      by convert bal_equiv (Y := Triple 142 9 8 10 31) ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)) using 1; rfl,
      hA, hD, by decide, by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide +kernel,
      by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide +kernel⟩ (by simp) (by simp) (by decide)
  refine ⟨Scheme.main_of a1 a3 (by decide) (by decide) (by decide) (by decide) (by decide) hM,
    (a4 _ le_rfl).levels (by decide) (fun T => le_rfl)
      (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide +kernel), ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]

lemma slot_sized {b k w j n c q Q0 v l C : ℕ} [NeZero k] [NeZero C] (hj : k = j + (w + 1)) (hb : 0 < b) (hC : k + k ≤ C)
    (h0 : 2 ^ b + k * ((k + j - 1).descFactorial j / j.factorial) ≤ (2 * k - 1).descFactorial k / k.factorial)
    (h1 : Q0 = k * (w + 1) + 2) (h2 : v = k + 2) (h3 : Q0 + v ≤ q ∧ n ≤ q ∧ q ≤ n ^ c)
    (h4 : (2 * v + 3) * 2 ^ n ≤ 2 ^ b) (h5 : l = b * (C + 3)) :
    (∃ (enc : Word b → Fin k → Fin (w + 1)) (lst : Word b → Fin C → Fin k × Fin (w + 1)),
      Anti enc ∧ (∀ x, ∑ g, (enc x g : ℕ) = k) ∧ Lists enc lst) ∧
    ∀ (enc : Word b → Fin k → Fin (w + 1)) (lst : Word b → Fin C → Fin k × Fin (w + 1)),
      Anti enc → (∀ x, ∑ g, (enc x g : ℕ) = k) → Lists enc lst →
      ∀ (M : Type) [Fintype M] [Nonempty M], 2 ^ (2 * n) ≤ Fintype.card M →
        (SLOTF id enc lst M).Main c n Q0 Q0 v q ∧ (SLOTF id enc lst M).DetQuery ∧
        (SLOTF id enc lst M).Levels n 1 ∧ (SLOTF id enc lst M).LevelAny n 1 ∧
        Fintype.card (Word b) * Fintype.card (Word b × Word b × (Fin C → Word b)) = 2 ^ l := by
  subst h1 h2 h5
  refine ⟨?_, fun enc lst hA hD hl M _ _ hM => ?_⟩
  · simp only [← Nat.choose_eq_descFactorial_div_factorial] at h0
    obtain ⟨enc, hA, hD⟩ := sumK_of_count (V := Word b)
      ((Nat.add_le_add_left (card_tall_fin hj) _).trans (by simpa using h0))
    obtain ⟨lst, hl⟩ := listsExist w k _ (Fin C) _ enc (fun x => (hD x).le) (by simpa using hC)
    exact ⟨enc, lst, hA, hD, hl⟩
  have := word_nontrivial hb
  obtain ⟨a1, a2, a3, a4, a5⟩ := (slot_forge_bound _ _ _ _ M id enc k k
    (fun d => by convert Tree.unif_eq d; rfl) hA (fun x => (hD x).le) (by simp)).2 _ lst hl
  have wd : (2 * (k + 2) + 3) * 2 ^ n ≤ Fintype.card (Word b) := by simpa using h4
  refine ⟨Scheme.main_of a1 a3 (by omega) (by omega) h3.1 h3.2.1 h3.2.2 hM, a2,
    a4.levels le_rfl (fun T => le_add_of_nonneg_right (by positivity)) wd, a5.level wd, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1; ring

set_option exponentiation.threshold 19865 in
/-- A slot with fixed queries, 71 chains of 13 steps opened at depths of sum 71, and values of 137 bits: level 128
for one signature, with v = 73, q = 2 ^ 11, and a key and a signature of 19865 bits together. -/
theorem slot_128 : (∃ (enc : Word 137 → Fin 71 → Fin (13 + 1)) (lst : Word 137 → Fin 142 → Fin 71 × Fin (13 + 1)),
      Anti enc ∧ (∀ x, ∑ g, (enc x g : ℕ) = 71) ∧ Lists enc lst) ∧
    ∀ (enc : Word 137 → Fin 71 → Fin (13 + 1)) (lst : Word 137 → Fin 142 → Fin 71 × Fin (13 + 1)),
      Anti enc → (∀ x, ∑ g, (enc x g : ℕ) = 71) → Lists enc lst →
      ∀ (M : Type) [Fintype M] [Nonempty M], 2 ^ 256 ≤ Fintype.card M →
        (SLOTF id enc lst M).Main 2 (128 : ℕ) 996 996 73 (2 ^ 11) ∧ (SLOTF id enc lst M).DetQuery ∧
        (SLOTF id enc lst M).Levels (128 : ℕ) 1 ∧ (SLOTF id enc lst M).LevelAny (128 : ℕ) 1 ∧
        Fintype.card (Word 137) * Fintype.card (Word 137 × Word 137 × (Fin 142 → Word 137)) = 2 ^ 19865 :=
  slot_sized (j := 57) (n := 128) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide)
end Chain

lemma logb_le_of {x : ℝ} {a b : ℕ} (hx : 0 < x) (hb : 0 < b) (h : x ^ b ≤ 2 ^ a) : logb 2 x ≤ a / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb), mul_comm, ← logb_pow]
  exact (logb_le_logb_of_le one_lt_two (by positivity) h).trans_eq (by simp [logb_pow])

set_option exponentiation.threshold 415 in
/-- Corollary 9 at the size of chain_128: level 128 for 2 ^ 64 signatures with q = 2 ^ 21 needs v ≥ 19. -/
theorem floor_128 {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0]
    [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v : ℕ)
    (hm : sc.Main 3 (128 : ℕ) Q0 qS v (2 ^ 21)) (hL : sc.Level (128 : ℕ) (2 ^ 64)) : 19 ≤ v := by
  by_contra hv
  have v1 := hm.ver
  have run := hm.run
  have V1 : (1 : ℝ) ≤ v := by exact_mod_cast v1
  have V2 : (v : ℝ) ≤ 18 := by exact_mod_cast (by omega : v ≤ 18)
  have g : max 1 ⌈(Q0 : ℝ) / (2 ^ 21 : ℕ)⌉₊ = 1 :=
    max_eq_left (Nat.ceil_le.2 (by rw [Nat.cast_one, div_le_one (by positivity)]; exact_mod_cast hm.gen))
  have H := sc.no_rewind_level Q0 qS v (2 ^ 64) 64 (2 ^ 21 : ℕ) (128 : ℕ) hm.bounds v1
    (by exact_mod_cast (by omega : qS ≤ 2 ^ 21)) (by exact_mod_cast (by omega : v ≤ 2 ^ 21)) (by norm_num) hm.msgs hL
    (by
      rw [g, hm.complete, min_eq_left (by
        rw [rpow_natCast, le_div_iff₀ (by positivity)]; push_cast; linarith)]
      rw [Nat.cast_one, div_one, Nat.cast_pow, logb_pow]
      simp) (by decide)
  rw [hm.complete] at H
  have a : logb 2 (40 * (128 : ℕ) * (2 ^ 21 : ℕ) / 1 ^ 2) ≤ (100 : ℕ) / (3 : ℕ) :=
    logb_le_of (by positivity) (by decide) (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y, y = logb 2 (8.4 * (2 ^ 21 : ℕ) * (64 : ℕ) / (1 * v)) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := hy ▸ logb_nonneg one_lt_two (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
  have up : ∀ (u a b : ℕ), 0 < u → u ≤ v → 0 < b → (8.4 * 2 ^ 27 / u : ℝ) ^ b ≤ 2 ^ a → y ≤ a / b :=
    fun u a b u0 hu hb h => hy ▸ logb_le_of (by positivity) hb (le_trans (by
      have : (u : ℝ) ≤ v := by exact_mod_cast hu
      have : (0 : ℝ) < u := by exact_mod_cast u0
      rw [one_mul, show (8.4 * (2 ^ 21 : ℕ) * (64 : ℕ) : ℝ) = 8.4 * 2 ^ 27 by norm_num]
      gcongr) h)
  have fin : ∀ (w : ℕ) (z : ℝ), v ≤ w → y ≤ z → w * z ^ 2 < 12117 → False := fun w z hw hz h => by
    have : (v : ℝ) * y ^ 2 ≤ w * z ^ 2 := by gcongr
    rw [← hy] at H
    push_cast at H a
    linarith
  rcases (by omega : v ≤ 8 ∨ (9 ≤ v ∧ v ≤ 16) ∨ v = 17 ∨ v = 18) with h | h | h | h
  · exact fin 8 _ h (up 1 31 1 (by decide) v1 (by decide) (by norm_num)) (by norm_num)
  · exact fin 16 _ h.2 (up 9 27 1 (by decide) h.1 (by decide) (by norm_num)) (by norm_num)
  · exact fin 17 _ h.le (up 17 26 1 (by decide) h.ge (by decide) (by norm_num)) (by norm_num)
  · exact fin 18 _ h.le (up 18 415 16 (by decide) h.ge (by decide) (by norm_num)) (by norm_num)

example (M : Type) [Fintype M] [Nonempty M] (hM : 2 ^ 256 ≤ Fintype.card M) : 19 ≤ 2989 := by
  obtain ⟨⟨enc, hA, hD⟩, h⟩ := Chain.chain_128
  obtain ⟨a, b, -⟩ := h enc hA hD M hM
  exact floor_128 _ _ _ _ a (b _ le_rfl).2.2

section
variable {X Y M R0 R SK PK S : Type}
def LateR.any : LateR X Y M S → Any X Y M S
  | .giveup => .giveup
  | .out m s => .out m s
  | .query x k => .query x fun y => (k y).any
  | .sample x k => .sample x fun y => (k y).any
  | .rewind x y k => .rewind x y fun b => (k b).any
  | @LateR.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).any
def EarlyR.any : EarlyR X Y M S → Any X Y M S
  | .late a => a.any
  | .query x k => .query x fun y => (k y).any
  | .sign m k => .sign m fun y => (k y).any
  | @EarlyR.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).any
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

/-- A level with early redraws is a level in the late game. -/
theorem Scheme.levelAny_nest (sc : Scheme X Y M R0 R SK PK S) (lam : ℝ) (qs : ℕ) (h : sc.LevelAny lam qs) :
    sc.LevelT lam qs := fun A T hT hA => by
  have c1 : ∀ (a : LateR X Y M S) N T, a.any.Calls N T ↔ a.Calls T := fun a => by
    induction a <;> intro N T <;> simp only [LateR.any, LateR.Calls, Any.Calls, *]
  have c2 : ∀ (a : EarlyR X Y M S) N T, a.any.Calls N T ↔ a.Calls N T := fun a => by
    induction a <;> intro N T <;> simp only [EarlyR.any, EarlyR.Calls, Any.Calls, *]
  have l : ∀ sk pk ms (a : LateR X Y M S) f tab, sc.winAny sk pk a.any f ms tab = sc.winLateT pk ms a f tab := by
    intro sk pk ms a
    induction a <;> intro f tab <;> simp only [Scheme.winLateT, Scheme.winAny, LateR.any, *]
  have e : ∀ sk pk f (a : EarlyR X Y M S) ms tab,
      sc.winAny sk pk a.any f ms tab = sc.winEarlyT sk pk f a ms tab := by
    intro sk pk f a
    induction a <;> intro ms tab <;> simp only [Scheme.winEarlyT, Scheme.winAny, EarlyR.any, *]
  simpa only [Scheme.advAny, Scheme.advT, e] using h (fun k => (A k).any) T hT fun k => (c2 ..).2 (hA k)
end

open scoped Classical in
/-- One cell.  The key and every signature are its value at the time, and Ver compares the two. -/
def echo (Y : Type) [Fintype Y] [Nonempty Y] : Scheme Unit Y (Fin 3) Unit Unit Unit Y Y where
  μ _ := Law.unif Y
  coin0 := Law.unif Unit
  coin := Law.unif Unit
  Gen _ := .ask () fun a => .ret ((), a)
  Sign _ _ _ := .ask () fun b => .ret b
  Ver _ _ s := .ask () fun b => .ret (decide (b = s))

open scoped Classical in
/-- Redraw, sign, read, restore the key's value a, sign again, and restore the draw y.  Give up unless
the first signature and the read show y and the second signature shows a. -/
def redrawAndSign {Y : Type} (a : Y) : Any Unit Y (Fin 3) Y :=
  .sample () fun y => .sign 0 fun s => .query () fun y' => .rewind () a fun _ => .sign 1 fun s' =>
    .rewind () y fun _ => if s = y ∧ y' = y ∧ s' = a then .out 2 y else .giveup

/-- Early redraws and restores are within the budget, reach the signer, and last beyond its answer. -/
theorem early_redraw_takes_effect (Y : Type) [Fintype Y] [Nonempty Y] :
    (∀ a : Y, (redrawAndSign a).Calls 2 4) ∧ (echo Y).advAny redrawAndSign = 1 := by
  refine ⟨fun a => ?_, ?_⟩
  · simp only [redrawAndSign, Any.Calls]
    refine ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ =>
      ⟨by omega, fun _ => ?_⟩⟩⟩⟩⟩⟩
    split_ifs <;> trivial
  · simp [Scheme.advAny, Scheme.EW, Scheme.winAny, Scheme.pk, Scheme.sk, echo, redrawAndSign, Q.run, Q.calls, ind]

/-- The largeness used in (c) and (d) holds from some level on, here for η = 1/20 and c = 3. -/
theorem large_instance : ∃ K : ℝ, Large (1 / 20) (6 * 3 + 14) K ∧ ∀ lam, K ≤ lam → Large (1 / 20) (6 * 3 + 14) lam :=
  let ⟨K, _, _, h⟩ := large (η := 1 / 20) (D0 := 6 * 3 + 14) (by norm_num) (by norm_num); ⟨K, h K le_rfl, h⟩
end PlainSigFloors
#print axioms PlainSigFloors.Chain.constant_depths_no_level
#print axioms PlainSigFloors.Chain.constant_digest_no_level
#print axioms PlainSigFloors.Chain.chain_128
#print axioms PlainSigFloors.Chain.slot_128
#print axioms PlainSigFloors.floor_128
#print axioms PlainSigFloors.Scheme.levelAny_nest
#print axioms PlainSigFloors.early_redraw_takes_effect
#print axioms PlainSigFloors.large_instance
