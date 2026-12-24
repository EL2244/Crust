import Homomorphic.Paths.Growth

/-! # The rule succeeds on every vector (Lemma 6.3) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset Real

/-- **The numbers `fᵢ` and the inequalities (6.2).** The steps expand the search alternately by `G 0` and `G 1`, whose geometric
mean is `D`. The target size doubles with each pair of steps until it levels off. -/
theorem exists_targets {n ℓ' D : ℝ} {G : ℕ → ℝ} {r : ℕ} (periodic : ∀ i, G i = G (i % 2)) (large : 16 ≤ D) (up : D ≤ G 0)
    (mean : G 0 * G 1 = D ^ 2) (down : D * ℓ' ≤ G 1 * n) (one : 1 ≤ ℓ') (quarter : ℓ' ≤ n / 4) (rounds : n ≤ 2 ^ r) :
    ∃ f : ℕ → ℝ, f 0 ≤ ℓ' ∧ D * n / 4 ≤ G (2 * r) * f (2 * r) ∧
      ∀ i, D * ℓ' / 4 ≤ G i * f i ∧ 0 ≤ f (i + 1) ∧ f (i + 1) ≤ n / 4 ∧ f (i + 1) ≤ G i * f i / 4 := by
  have sixteen : 16 * ℓ' ≤ D * ℓ' := by nlinarith
  have up_pos : 0 ≤ G 0 := by linarith
  have down_pos : 0 ≤ G 1 := by by_contra neg; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = min (2 ^ j * ℓ') (min (n / 4) (G 1 * n / 16)) := ⟨_, fun _ => rfl⟩
  have lower (j) : ℓ' ≤ g j :=
    hg j ▸ le_min (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)) (le_min quarter (by linarith))
  have upper (j) : g j ≤ n / 4 ∧ g j ≤ G 1 * n / 16 := le_min_iff.1 (hg j ▸ min_le_right _ _)
  have double (j) : g (j + 1) ≤ 2 * g j := by
    have := upper (j + 1)
    have := lower (j + 1)
    have : g (j + 1) ≤ 2 * (2 ^ j * ℓ') := (hg _).trans_le ((min_le_left _ _).trans_eq (by ring))
    have : g (j + 1) / 2 ≤ g j := hg j ▸ le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith
  have expands (j) : D * ℓ' ≤ G 0 * g j := mul_le_mul up (lower j) (by linarith) up_pos
  refine ⟨fun i => if i % 2 = 0 then g (i / 2) else min (n / 4) (G 0 * g (i / 2) / 4), by simp [hg], ?_, fun i => ?_⟩
  · have : D * n ≤ G 0 * n := by nlinarith
    have : G 0 * n ≤ G 0 * (2 ^ r * ℓ') := mul_le_mul_of_nonneg_left (by nlinarith) up_pos
    have : 16 * (D * n) ≤ G 0 * G 1 * n := by rw [mean]; nlinarith [show 0 ≤ D * n by nlinarith]
    have : 0 ≤ D * n := by nlinarith
    rw [periodic]
    simp only [Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left r two_pos, hg, mul_min_of_nonneg _ _ up_pos, le_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [periodic]
  have := expands (i / 2)
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · simp only [even, ite_true, ite_eq_right (show ¬(i + 1) % 2 = 0 by omega), show (i + 1) / 2 = i / 2 by omega]
    exact ⟨by linarith, le_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  · have pair : G 1 * (G 0 * g (i / 2) / 4) = D * (D * g (i / 2)) / 4 := by linear_combination g (i / 2) / 4 * mean
    have := lower (i / 2)
    have once : D * ℓ' ≤ D * g (i / 2) := mul_le_mul_of_nonneg_left this (by linarith)
    have once' : 16 * g (i / 2) ≤ D * g (i / 2) := mul_le_mul_of_nonneg_right large (by linarith)
    have twice : 16 * (D * g (i / 2)) ≤ D * (D * g (i / 2)) := mul_le_mul_of_nonneg_right large (by linarith)
    simp only [odd, one_ne_zero, ite_false, ite_eq_left (show (i + 1) % 2 = 0 by omega), show (i + 1) / 2 = i / 2 + 1 by omega,
      mul_min_of_nonneg _ _ down_pos, pair]
    refine ⟨le_min (by linarith) (by linarith), by linarith [lower (i / 2 + 1)], (upper _).1, ?_⟩
    rw [le_div_iff₀ four_pos]
    exact le_min (by linarith [(upper (i / 2 + 1)).2]) (by linarith [double (i / 2)])

variable {n m k ℓ ℓ' : ℕ}

/-- The number `D`: roughly the factor by which a step expands the search, averaged over steps up and steps down. -/
def expansion (k n m' ℓ' : ℕ) : ℝ := m' / n * √(ℓ' / (2 * n)) ^ (k - 2)

/-- The targets for the search, whose step `i` expands by `Dᵢ = (m' / n) (ℓ' / 2n) ^ hᵢ`. -/
theorem exists_search_targets (m' : ℕ) (pos : 0 < ℓ') (quarter : 4 * ℓ' ≤ n) (large : 16 ≤ expansion k n m' ℓ') :
    let G (i : ℕ) : ℝ := m' / n * (ℓ' / (2 * n)) ^ hits k i
    let D := expansion k n m' ℓ'
    ∃ f : ℕ → ℝ, f 0 ≤ ℓ' ∧ D * n / 4 ≤ G (2 * Nat.clog 2 n) * f (2 * Nat.clog 2 n) ∧
      ∀ i, D * ℓ' / 4 ≤ G i * f i ∧ 0 ≤ f (i + 1) ∧ f (i + 1) ≤ n / 4 ∧ f (i + 1) ≤ G i * f i / 4 := by
  intro G D
  have one : (1 : ℝ) ≤ ℓ' := by exact_mod_cast pos
  have quarter : 4 * (ℓ' : ℝ) ≤ n := by exact_mod_cast quarter
  have hn : (0 : ℝ) < n := by linarith
  set θ := √(ℓ' / (2 * n))
  have nonneg : 0 ≤ θ := sqrt_nonneg _
  have square : θ ^ 2 = ℓ' / (2 * n) := sq_sqrt (by positivity)
  have scaled : (ℓ' : ℝ) = 2 * n * θ ^ 2 := by rw [square]; field_simp
  have half : θ ≤ 1 / 2 := sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  have hG (i) : G i = m' / n * θ ^ (2 * hits k i) := by rw [pow_mul, square]
  have hD : D = m' / n * θ ^ (k - 2) := rfl
  have anti {a b : ℕ} (le : a ≤ b) : m' / n * θ ^ b ≤ m' / n * θ ^ a :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one nonneg (by linarith) le) (by positivity)
  refine exists_targets (fun i => by simp [G, hits]) large (hG 0 ▸ anti (by unfold hits; omega)) ?_ ?_ one (by linarith)
    (by exact_mod_cast Nat.le_pow_clog one_lt_two n)
  · rw [hG, hG, hD, mul_mul_mul_comm, ← pow_add, show 2 * hits k 0 + 2 * hits k 1 = (k - 2) * 2 by unfold hits; omega]
    ring
  · calc D * ℓ' ≤ D * (θ * n) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg nonneg hn.le]) (by linarith)
      _ = m' / n * θ ^ (k - 2 + 1) * n := by rw [hD]; ring
      _ ≤ G 1 * n := mul_le_mul_of_nonneg_right (hG 1 ▸ anti (by unfold hits; omega)) hn.le

/-- The groups of rows are independent. -/
theorem map_groups {α : Type} (μ : Law α) (m t : ℕ) :
    ((μ.iid (Fin m)).map fun rows (i : Fin t) j => rows (member m i j)) = (μ.iid (Fin (m / t))).iid (Fin t) := by
  have distinct : Function.Injective fun p : Fin t × Fin (m / t) => member m p.1 p.2 := fun p q same =>
    Prod.swap_injective (finProdFinEquiv.injective (Fin.ext (Fin.mk.inj same)))
  have := congrArg (·.map fun x i j => x (i, j)) ((Law.pi_map_comp (fun _ => μ) distinct).trans (Law.pi_uncurry _))
  simpa using this

/-- For fixed sets of `ℓ'` positions, the search fails with probability at most `t exp (-D ℓ' / 64)`. -/
theorem pr_findPath_none_le {P : ℕ → Finset (Fin n)} (three : 3 ≤ k) (wide : 2 * k ≤ ℓ') (quarter : 4 * ℓ' ≤ n)
    (sizes : ∀ i ≤ pathLength n + 1, ℓ' ≤ #(P i)) (large : 16 ≤ expansion k n (m / pathLength n) ℓ') :
    (((fixedWeight n k).iid (Fin m)).pr fun rows => findPath k P rows = none) ≤
      pathLength n * exp (-(expansion k n (m / pathLength n) ℓ' * ℓ' / 64)) := by
  obtain ⟨f, first, last, next⟩ := exists_search_targets (m / pathLength n) (by omega) quarter large
  generalize expansion k n (m / pathLength n) ℓ' = D at *
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hx : (0 : ℝ) ≤ ℓ' / (2 * n) := by positivity
  have inside (i) (le : i ≤ pathLength n + 1) : (ℓ' : ℝ) / (2 * n) * n + k ≤ #(P i) := by
    have : 2 * (k : ℝ) ≤ ℓ' := by exact_mod_cast wide
    have : (ℓ' : ℝ) ≤ #(P i) := Nat.cast_le.2 (sizes i le)
    linarith [show (ℓ' : ℝ) / (2 * n) * n = ℓ' / 2 by field_simp]
  have few (i) : hits k i + 2 ≤ k := by unfold hits; omega
  -- The frontier keeps to its targets, and in the end it meets the last set.
  let Good (j : ℕ) (_ : j ≤ pathLength n) (F : Frontier n m) : Prop :=
    if j < pathLength n then f j ≤ #(reached F) else ∃ q ∈ P (pathLength n + 1), q ∈ reached F
  refine le_trans ?_ (pr_scan_le (X := fun _ => Frontier n m) (fun _ => (fixedWeight n k).iid (Fin (m / pathLength n)))
    (fun i => advance (P (i + 1)) (hits k i) (member m i)) (fun q => if q ∈ P 0 then some 0 else none) Good ?_
    (fun i F good => ?_) _ le_rfl)
  · rw [← Law.iid, ← map_groups, Law.pr_map]
    refine Law.pr_mono _ fun rows fails good => ?_
    obtain ⟨q, mem, found⟩ := (ite_eq_right (lt_irrefl _)).mp good
    have missed : search k P rows _ le_rfl q = none := by simpa [mem] using List.findSome?_eq_none_iff.1 fails q
    exact Option.isSome_iff_ne_none.1 (mem_filter.1 found).2 missed
  · exact (ite_eq_left (Nat.succ_pos _)).mpr (first.trans (Nat.cast_le.2 ((sizes 0 (by omega)).trans
      (card_le_card fun q mem => by simp [reached, mem]))))
  have entry : f i ≤ #(reached F) := (ite_eq_left i.2).mp good
  obtain ⟨reliable, nonneg, cap, growth⟩ := next i
  by_cases more : i + 1 < pathLength n
  · simp only [Good, ite_eq_left more, not_le]
    exact (pr_advance_small_le (few i) (by omega) hx (inside _ (by omega)) entry nonneg cap growth).trans
      (exp_le_exp.2 (by linarith))
  · simp only [Good, ite_eq_right more]
    refine (pr_advance_misses_le (few i) (by omega) hx (inside _ (by omega)) entry (inside _ le_rfl)).trans
      (exp_le_exp.2 (neg_le_neg ?_))
    rw [show i.val = 2 * Nat.clog 2 n by have := i.2; have : pathLength n = 2 * Nat.clog 2 n + 1 := rfl; omega]
    calc D * ℓ' / 64 ≤ D * ℓ' / 8 := by linarith [mul_nonneg (show 0 ≤ D by linarith) ℓ'.cast_nonneg]
      _ = D * n / 4 * (ℓ' / (2 * n)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right last hx

theorem le_card_piece {l : List (Fin n)} (distinct : l.Nodup) {i : ℕ} (long : ℓ' * (i + 1) ≤ l.length) : ℓ' ≤ #(piece ℓ' l i) := by
  have lt (j : Fin ℓ') : j + ℓ' * i < l.length := by linarith [j.2]
  refine (card_fin ℓ').ge.trans (card_le_card_of_injOn (fun j => l[j + ℓ' * i]'(lt j)) (fun j _ => ?_) fun j _ j' _ same => ?_)
  · refine mem_filter.2 ⟨mem_univ _, List.getElem_mem _, ?_⟩
    rw [distinct.idxOf_getElem, Nat.add_mul_div_left _ _ j.pos, Nat.div_eq_of_lt j.2, zero_add]
  · exact Fin.ext (Nat.add_right_cancel (distinct.getElem_inj_iff.1 same))

/-- **Lemma 6.3.** The rule looks at only `ℓ` ones of the vector, so a union bound covers all vectors. -/
theorem pr_not_alwaysSucceeds_le {L : ℝ} (three : 3 ≤ k) (fits : ℓ ≤ n) (hℓ' : ℓ' = ℓ / (pathLength n + 2)) (wide : 2 * k ≤ ℓ')
    (nonneg : 0 ≤ L) (large : 64 * (ℓ * log n + L) ≤ expansion k n (m / pathLength n) ℓ' * ℓ') :
    (((fixedWeight n k).iid (Fin m)).pr fun rows => ¬AlwaysSucceeds k ℓ rows) ≤ pathLength n * exp (-L) := by
  have total : ℓ' * (pathLength n + 2) ≤ ℓ := hℓ' ▸ Nat.div_mul_le_self _ _
  have shorter : ℓ' ≤ ℓ := hℓ' ▸ Nat.div_le_self _ _
  have quarter : 4 * ℓ' ≤ n := by
    have := Nat.clog_pos one_lt_two (show 1 < n by omega)
    unfold pathLength at total
    nlinarith
  have sixteen : 16 ≤ expansion k n (m / pathLength n) ℓ' := by
    have : 1 / 2 < log n := half_lt_log_two.trans_le (log_le_log two_pos (by exact_mod_cast show 2 ≤ n by omega))
    have : (ℓ' : ℝ) ≤ ℓ := Nat.cast_le.2 shorter
    have pos : (0 : ℝ) < ℓ' := Nat.cast_pos.2 (by omega)
    exact le_of_mul_le_mul_right (by nlinarith) pos
  calc _ ≤ ((fixedWeight n k).iid (Fin m)).pr fun rows =>
          ∃ y ∈ ({y | (List.ofFn y).Nodup} : Finset (Fin ℓ → Fin n)), findPath k (piece ℓ' (List.ofFn y)) rows = none := by
        refine Law.pr_mono _ fun rows fails => ?_
        obtain ⟨v, heavy, fails⟩ : ∃ v, ℓ ≤ hammingNorm v ∧ pathRule k ℓ rows v = none := by simpa [AlwaysSucceeds] using fails
        rw [← length_ones] at heavy
        have first : (List.ofFn fun j : Fin ℓ => (ones v)[j.val]) = (ones v).take ℓ :=
          List.ext_getElem (by simp [heavy]) (by simp)
        exact ⟨_, mem_filter.2 ⟨mem_univ _, first ▸ (nodup_ones v).sublist (List.take_sublist _ _)⟩, by rwa [first, hℓ']⟩
    _ ≤ _ := Law.pr_exists_mem_le_card_mul _ _ fun y mem => pr_findPath_none_le three wide quarter
        (fun i le => le_card_piece (mem_filter.1 mem).2 (by rw [List.length_ofFn]; nlinarith)) sixteen
    _ ≤ exp (ℓ * log n) * (pathLength n * exp (-(ℓ * log n + L))) := by
        gcongr
        · rw [exp_nat_mul, exp_log (Nat.cast_pos.2 (by omega))]
          exact_mod_cast (card_le_univ _).trans_eq (by simp)
        · linarith
    _ = _ := by rw [mul_left_comm, ← exp_add]; ring_nf

end Homomorphic
