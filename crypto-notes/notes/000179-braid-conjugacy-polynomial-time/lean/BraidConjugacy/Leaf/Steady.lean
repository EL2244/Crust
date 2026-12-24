import BraidConjugacy.Leaf.Disc
import BraidConjugacy.Braids.Time

/-!
# A small power of any braid does not rotate

A braid turns the directions at the base point, on average by some angle. By the pigeonhole principle a small power,
corrected by full twists, turns them very slowly. Its first iterates then reveal a fixed loop or an attracting leaf, so
in fact it does not turn at all. This takes the place of the bound on the power in the paper's Fact 8.6(b).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n : ℕ} {a b x : F} {g φ : Braid} {h : Word}

/-- No number of iterations of the braid `g` takes a loop around the boundary. -/
structure Steady (n : ℕ) (g : Braid) : Prop where
  mem : g ∈ Br 0 n
  lt_turn {x : F} : Essential n x → ∀ k : ℤ, g ^ k • x < turn n • x

theorem Steady.inv (hg : Steady n g) : Steady n g⁻¹ :=
  ⟨inv_mem hg.mem, fun hx k => by simpa using hg.lt_turn hx (-k)⟩

theorem Steady.conj (hg : Steady n g) (hφ : φ ∈ Br 0 n) : Steady n (φ * g * φ⁻¹) := by
  refine ⟨mul_mem (mul_mem hφ hg.mem) (inv_mem hφ), fun hx k => ?_⟩
  have := (act_lt_act φ).2 (hg.lt_turn (hx.smul (inv_mem hφ)) k)
  rwa [turn_smul_comm (inv_mem hφ), smul_inv_smul, ← mul_smul, ← mul_smul, ← conj_zpow] at this

/-- If the iterates of one loop stay below another loop, then no loop ever goes around. -/
theorem steady_of_above (hg : g ∈ Br 0 n) (ha : Essential n a) (hb : Essential n b) (above : Above g a b) :
    Steady n g := by
  refine ⟨hg, fun {x} hx k => not_le.1 fun le => ?_⟩
  have many (m : ℕ) : turn n ^ (m : ℤ) • x ≤ g ^ (m * k) • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← smul_zpow_smul, add_one_mul, ← zpow_smul_zpow]
      exact ((act_le_act _).2 ih).trans (by rwa [turn_smul_comm (zpow_mem hg _), act_le_act])
  obtain ⟨-, j, -, hj⟩ := hx.mem_basin_turn ha
  obtain ⟨-, m, -, hm⟩ := (hb.smul (zpow_mem (turn_mem n) j)).mem_basin_turn hx
  have := ((hm.trans (iterate_le hx.lt_turn (show m ≤ m.toNat by omega))).trans (many _)).trans ((act_le_act _).2 hj)
  rw [← turns_smul_comm (zpow_mem hg _), act_le_act] at this
  exact this.not_gt (above _)

theorem steady_of_fixed (hg : g ∈ Br 0 n) (ha : Essential n a) (fixed : g • a = a) : Steady n g :=
  steady_of_above hg ha (ha.smul (turn_mem n)) fun k => (zpow_smul_of_fixed fixed k).trans_lt ha.lt_turn

theorem Steady.essential_of_return {k : ℤ} (hg : Steady n g) (ha : Essential n a) (hx : x ∈ returns (g ^ k • a) a) :
    Essential n x :=
  have hk := ha.smul (zpow_mem hg.mem k)
  BraidConjugacy.essential_of_return hk ha (hg.lt_turn ha k) (by simpa using hg.lt_turn hk (-k)) hx

/-- A braid that turns slowly does not turn at all. -/
theorem steady_of_slow (hg : g ∈ Br 0 n) (ha : Essential n a) (slow : g ^ (iterations n : ℤ) • a < turn n • a)
    (slow' : g⁻¹ ^ (iterations n : ℤ) • a < turn n • a) : Steady n g := by
  have key {g : Braid} (hg : g ∈ Br 0 n) (slow : g ^ (iterations n : ℤ) • a < turn n • a) (up : a < g • a) :
      Steady n g := by
    obtain ⟨k, hk, u, hu, fixed⟩ | ⟨b, hb, next⟩ :=
      (disc n).exists_adjacent (disc_invariant hg) ha.toIsLoop up (iterations_eq n).ge
    · have ek := ha.smul (zpow_mem hg k)
      exact steady_of_fixed hg (essential_of_return ek ha ((iterate_le up (by omega)).trans_lt slow)
        (lt_of_le_of_lt (by simpa using iterate_le up (Int.natCast_nonneg k)) ek.lt_turn) hu) fixed
    · exact steady_of_above hg ha ((isLoop_of_nearby (ha.smul (zpow_mem hg _)).toIsLoop ha.toIsLoop
        hb).essential_of_moved hg next.smul_lt.ne) next.above
  rcases lt_trichotomy (g • a) a with down | fixed | up
  · simpa using (key (inv_mem hg) slow' (lt_inv_smul down)).inv
  · exact steady_of_fixed hg ha fixed
  · exact key hg slow up

/-- The loop around the first peg is essential. -/
theorem essential_first (hn : 2 ≤ n) : Essential n (of 0) := by
  simpa using essential_around (lo := 0) (hi := 0 + 1) (n := n) (by omega) (by omega) (by omega)

/-- **Every braid has a steady power,** up to full twists. -/
theorem exists_steady_power {L : ℕ} (hn : 2 ≤ n) (hg : g ∈ Br 0 n) (short : Short L g) :
    ∃ q : ℕ, 0 < q ∧ q ≤ iterations n ∧ ∃ p : ℤ, p.natAbs ≤ 6 * (q * L) + 3 ∧ Steady n (turn n ^ p * g ^ q) := by
  have ha := essential_first hn
  have pos : (0 : ℤ) < iterations n := by rw [iterations_eq]; omega
  -- `τ j` is the number of whole turns that `j` blocks of iterations make. Two of these numbers are congruent.
  choose τ τ₀ τ₁ using fun j : ℕ =>
    exists_floor ha.lt_turn ((ha.smul (zpow_mem hg (j * iterations n))).mem_basin_turn ha)
  obtain ⟨i, j, hij, hj, p, hp⟩ : ∃ i j, i < j ∧ j ≤ iterations n ∧ (iterations n : ℤ) ∣ τ i - τ j := by
    obtain ⟨i, hi, j, hj, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .range (iterations n + 1))
      (t := .Ico (0 : ℤ) (iterations n)) (f := fun j => τ j % iterations n) (by simp)
      fun j _ => Finset.mem_Ico.2 ⟨Int.emod_nonneg (τ j) pos.ne', Int.emod_lt_of_pos (τ j) pos⟩
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne ne with h | h
    exacts [⟨i, j, h, by omega, Int.ModEq.dvd e.symm⟩, ⟨j, i, h, by omega, Int.ModEq.dvd e⟩]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  -- Powers of `g` and turns commute, so an inequality between two of their products can be shifted.
  let at' (s t : ℤ) : F := turn n ^ s • g ^ t • of 0
  have shift {s t s' t' : ℤ} (x y : ℤ) (h : at' s t < at' s' t') : at' (x + s) (y + t) < at' (x + s') (y + t') := by
    simpa only [at', ← zpow_smul_zpow, turns_smul_comm (zpow_mem hg y), act_lt_act] using h
  have power (k : ℤ) : (turn n ^ p * g ^ q) ^ k • (of 0 : F) = at' (p * k) (q * k) := by
    rw [(((commute_turn hg).zpow_left p).pow_right q).mul_zpow, ← zpow_natCast g, ← zpow_mul, ← zpow_mul, mul_smul]
  have within (i j : ℕ) : at' (τ i - τ j) ((j - i) * iterations n) < turn n • of 0 := by
    have h : at' (-τ j) (j * iterations n) < at' (1 + -τ i) (i * iterations n) :=
      ((act_lt_act _).2 (τ₁ j)).trans_le (le_trans (by simp only [zpow_smul_zpow]; simp) ((act_le_act _).2 (τ₀ i)))
    have := shift (τ i) (-(i * iterations n)) h
    rwa [neg_add_cancel, show τ i + (1 + -τ i) = 1 by omega, neg_add_eq_sub, ← sub_mul,
      show at' 1 0 = turn n • of 0 by simp [at']] at this
  have steady : Steady n (turn n ^ p * g ^ q) := by
    refine steady_of_slow (mul_mem (zpow_mem (turn_mem n) p) (pow_mem hg q)) ha ?_ ?_
    · rw [power]
      convert within i (i + q) using 2 <;> push_cast <;> linarith
    · rw [inv_zpow', power]
      convert within (i + q) i using 2 <;> push_cast <;> linarith
  refine ⟨q, by omega, by omega, p, ?_, steady⟩
  -- A short braid moves a small loop by few turns, so `p` is small.
  have bound (k : ℤ) (hk : k.natAbs = 1) : p * k ≤ 6 * (q * L : ℕ) + 3 := by
    have ek := ha.smul (zpow_mem hg (q * k))
    have small := (short.zpow (q * k)).small (small_norm (of 0))
    rw [Int.natAbs_mul, hk, Int.natAbs_natCast, mul_one, norm_of] at small
    have h := (steady.lt_turn ha k).trans
      ((act_lt_act _).2 (lt_turns_of_small ha ek ((small_norm (of 0)).mono (by simp)) small))
    rw [power, smul_zpow_smul] at h
    have := (strictMono_iterates ek.lt_turn).lt_iff_lt.1 h
    omega
  have := bound 1 rfl
  have := bound (-1) rfl
  omega

/-! ## Finding the power -/

/-- The integers from `-N` to `N`. -/
def integersUpTo (N : ℕ) : List ℤ := Int.range (-N) (N + 1)

@[polytime] theorem polyTime_integersUpTo : PolyTime integersUpTo := by polytime [Int.range]

theorem mem_integersUpTo {N : ℕ} {t : ℤ} (h : t.natAbs ≤ N) : t ∈ integersUpTo N := Int.mem_range_iff.2 (by omega)

/-- A word for an integer power. -/
def integerPower (w : Word) (t : ℤ) : Word := powWord w t.toNat ++ powWord (invRev w) (-t).toNat

@[simp] theorem braid_integerPower (w : Word) (t : ℤ) : braid (integerPower w t) = braid w ^ t := by
  obtain ⟨k, rfl | rfl⟩ := t.eq_nat_or_neg <;> simp [integerPower]

theorem OnStrands.integerPower (hh : OnStrands 0 n h) (t : ℤ) : OnStrands 0 n (integerPower h t) :=
  onStrands_append.2 ⟨hh.powWord _, (onStrands_invRev.2 hh).powWord _⟩

/-- The word for `p` turns and `q` copies of `h`, where `e = (q, p)`. -/
def turnedPower (n : ℕ) (e : ℕ × ℤ) (h : Word) : Word := integerPower (invRev (fullTwistWord n)) e.2 ++ powWord h e.1

theorem braid_turnedPower (n : ℕ) (e : ℕ × ℤ) (h : Word) :
    braid (turnedPower n e h) = turn n ^ e.2 * braid h ^ e.1 := by
  simp only [turnedPower, braid_append, braid_integerPower, braid_invRev, braid_powWord, turn, fullTwist]

theorem OnStrands.turnedPower (hh : OnStrands 0 n h) (e : ℕ × ℤ) : OnStrands 0 n (turnedPower n e h) :=
  onStrands_append.2 ⟨(onStrands_invRev.2 (onStrands_fullTwistWord n)).integerPower _, hh.powWord _⟩

/-- Whether the iterations of `g` move the loop around the first peg up by less than a turn. -/
def isSlow (n : ℕ) (g : Word) : Bool :=
  loopLT n (powWord g (iterations n), [(0, true)]) (invRev (fullTwistWord n), [(0, true)])

theorem isSlow_iff (hn : 2 ≤ n) (hh : OnStrands 0 n h) :
    isSlow n h ↔ braid h ^ (iterations n : ℤ) • (of 0 : F) < turn n • of 0 := by
  have first := (essential_first hn).toIsLoop
  rw [isSlow, loopLT_iff (by exact first.smul (hh.powWord _).mem)
    (by exact first.smul (onStrands_invRev.2 (onStrands_fullTwistWord n)).mem)]
  simp only [loop, braid_powWord, braid_invRev, zpow_natCast]
  rfl

/-- The exponents of a steady power of `h`. -/
def steadyExponents (n : ℕ) (h : Word) : ℕ × ℤ :=
  (((List.range (iterations n)).flatMap fun q => (integersUpTo (6 * ((q + 1) * h.length) + 3)).map (q + 1, ·)).find?
    fun e => isSlow n (turnedPower n e h) && isSlow n (invRev (turnedPower n e h))).getD (1, 0)

@[polytime] theorem polyTime_iterations : PolyTime iterations := by polytime

@[polytime] theorem polyTime_integerPower : PolyTime fun p : Word × ℤ => integerPower p.1 p.2 := by polytime

@[polytime] theorem polyTime_turnedPower : PolyTime fun p : ℕ × (ℕ × ℤ) × Word => turnedPower p.1 p.2.1 p.2.2 := by
  polytime

@[polytime] theorem polyTime_steadyExponents : PolyTime fun p : ℕ × Word => steadyExponents p.1 p.2 := by polytime

/-- **The search finds a steady power.** -/
theorem steadyExponents_spec (hn : 2 ≤ n) (hh : OnStrands 0 n h) :
    0 < (steadyExponents n h).1 ∧ Steady n (braid (turnedPower n (steadyExponents n h) h)) := by
  have test (e : ℕ × ℤ) : (isSlow n (turnedPower n e h) && isSlow n (invRev (turnedPower n e h))) ↔
      Steady n (braid (turnedPower n e h)) := by
    rw [Bool.and_eq_true, isSlow_iff hn (hh.turnedPower e), isSlow_iff hn (onStrands_invRev.2 (hh.turnedPower e)),
      braid_invRev]
    exact ⟨fun s => steady_of_slow (hh.turnedPower e).mem (essential_first hn) s.1 s.2,
      fun s => ⟨s.lt_turn (essential_first hn) _, s.inv.lt_turn (essential_first hn) _⟩⟩
  unfold steadyExponents
  generalize found : List.find? _ _ = o
  cases o with
  | some e =>
    obtain ⟨q, -, mem⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some found)
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 mem
    exact ⟨q.succ_pos, (test (q + 1, p)).1 (by simpa only using List.find?_some found)⟩
  | none =>
    obtain ⟨q, pos, hq, p, hp, steady⟩ := exists_steady_power hn hh.mem (short_braid h)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 pos
    exact absurd ((test (q + 1, p)).2 (by rwa [braid_turnedPower])) (List.find?_eq_none.1 found _
      (List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, List.mem_map.2 ⟨p, mem_integersUpTo hp, rfl⟩⟩))

/-! ## The next fixed loop -/

/-- If `g` moves no loop up, then the fixed loops just before and after `a` are among the returns of its first
iterates. -/
theorem Steady.exists_brackets (hg : Steady n g) (veers : ∀ x : F, g • x ≤ x) (ha : Essential n a) (moved : g • a ≠ a) :
    ∃ k ≤ iterations n, ∃ y, (y ∈ returns (g⁻¹ ^ k • a) a ∨ y⁻¹ ∈ returns (g⁻¹ ^ k • a) a) ∧ Essential n y ∧
      g • y = y ∧ y < a ∧ a < y⁻¹ ∧ ∀ x, Simple x → g • x = x → y < x → y⁻¹ ≤ x := by
  have up := lt_inv_smul ((veers a).lt_of_ne moved)
  have same {x : F} : g⁻¹ • x = x ↔ g • x = x := inv_smul_eq_iff.trans eq_comm
  obtain ⟨k, hk, y, hy, fixed⟩ | ⟨b, -, next⟩ :=
    (disc n).exists_adjacent (disc_invariant hg.inv.mem) ha.toIsLoop up (iterations_eq n).ge
  swap
  · exact absurd (by simpa using lt_inv_smul next.smul_lt) (veers b).not_gt
  have ey := hg.inv.essential_of_return ha hy
  have fixed' : g⁻¹ • y⁻¹ = y⁻¹ := by rw [smul_inv', fixed]
  simp only [← same, ← zpow_natCast]
  rcases mem_crossings_iff_fromLeft.1 hy.1 with l | l
  · exact ⟨k, hk, y, .inl hy, ey, fixed,
      brackets_of_fixed (i := k) (j := 0) ha.simple up fixed (by rwa [zpow_zero, one_smul])⟩
  · exact ⟨k, hk, y⁻¹, .inr (by rwa [inv_inv]), ey.inv, fixed',
      brackets_of_fixed (i := 0) (j := k) ha.simple up fixed' (by rwa [zpow_zero, one_smul])⟩

end BraidConjugacy
