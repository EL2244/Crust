import BraidConjugacy.Leaf.Growth

/-!
# Two attracting leaves cannot be very close

This is the counterpart of the paper's Proposition 17.2. A braid shifts the chain of closest returns of its attracting
leaf by a fixed number of places. If the leaves of two short braids run together for very long, then both braids shift
the same chain, so they stretch the same part of the disc. If they also take equally long to get to the same place, then
their shifts are equal, and they agree on that part.

It follows that conjugating one short braid by a high power of `g` gives another only if it commutes with `g` there.
-/

noncomputable section

namespace BraidConjugacy

variable {n H j p p' : ℕ} {a v v' x y z : F} {g g' e e' χ : Braid} {m t : ℤ}

/-! ## The chain of returns is periodic -/

/-- The braid moves every return on its axis ahead by `p` places. -/
def ShiftsBy (g : Braid) (a : F) (p : ℕ) : Prop := ∀ m w, OnAxis g a m 0 w → index a (g • w) = index a w + p

/-- A braid moves all the returns on its axis ahead by the same positive number of places. -/
theorem OnAxis.exists_shiftsBy (hv : OnAxis g a m 0 v) (ha : Simple a) (up : a < g • a) (moved : g • v ≠ v) :
    ∃ p, 0 < p ∧ ShiftsBy g a p := by
  have rv := hv.mem_returns (zpow_smul_mem_basin (1 + m)) (iterate_le up (by omega))
  have next := hv.smul_mem ha up moved (zpow_smul_mem_basin _) le_rfl
  have rv' : g • v ∈ returns _ a := ⟨crossings_inv_subset (ha.act _) rv.1 next, rv.2.act g⟩
  have lt : index a v < index a (g • v) := not_le.1 fun le =>
    moved ((before_of_index_le ha rv' rv le).antisymm rv'.1 (before_of_mem_crossings_inv (ha.act _) ha rv next))
  refine ⟨index a (g • v) - index a v, by omega, fun m' w hw => ?_⟩
  -- The shift is the number of returns that are gained by pulling the transversal back.
  have gain {k : ℤ} {u : F} (hu : OnAxis g a k 0 u) (hk : k ≤ max m m') :
      index a (g • u) + (returns (g ^ max m m' • a) a).ncard =
        index a u + (returns (g ^ max m m' • a) (g ^ (-1 : ℤ) • a)).ncard := by
    have h := index_add_index (ha.act _) ha (hu.mem_returns (zpow_smul_mem_basin _) (iterate_le up hk))
    have h' := index_add_index (ha.act _) (ha.act _)
      ⟨hu.mem _ (zpow_smul_mem_basin _) _ (zpow_smul_mem_basin (-1)) (iterate_le up hk) (iterate_le up (by omega)),
        hu.simple⟩
    rw [← index_act g _ u, smul_zpow_smul, neg_add_cancel, zpow_zero, one_smul] at h'
    omega
  have := gain hv (le_max_left ..)
  have := gain hw (le_max_right ..)
  omega

/-- The returns of the iterates of `z` to `a` form a chain that is periodic from `v` on, with period `p`. -/
structure PeriodicChain (n H : ℕ) (g : Braid) (a z v : F) (p : ℕ) : Prop where
  onAxis : OnAxis g a (iterations n - 1) 0 v
  pos : 0 < p
  /-- The first period ends after polynomially many returns. -/
  le : index a v + p ≤ scale H 5
  shifts : ShiftsBy g a p
  index_eq (k : ℕ) : index a (g ^ (k : ℤ) • v) = index a v + k * p
  /-- After a polynomial delay, each iteration of `z` makes one more period of returns. -/
  mem (k : ℕ) (t : ℤ) : k + scale H 11 ≤ t → g ^ (k : ℤ) • v ∈ returns (g ^ t • z) a
  /-- So it adds exactly `p` to their number. -/
  count : ∃ c ≤ scale H 13, ∀ k : ℕ, (returns (g ^ (k + scale H 11 : ℤ) • z) a).ncard = k * p + c

/-- **The returns of the iterates of a small loop become periodic early.** -/
theorem Modest.exists_periodicChain (hg : Modest n H g) (same : SameLeaf n g a z) (small : Small (scale H 3) a)
    (small' : Small (scale H 3) z) : ∃ v p, PeriodicChain n H g a z v p := by
  obtain ⟨ha, hz, up, -⟩ := id same
  obtain ⟨v, hv⟩ := hg.exists_onAxis ha up
  obtain ⟨p, pos, shifts⟩ := hv.exists_shiftsBy ha.simple up (hg.moved (hg.essential_of_onAxis ha hv))
  have index_eq (k : ℕ) : index a (g ^ (k : ℤ) • v) = index a v + k * p := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← smul_zpow_smul, shifts _ _ (hv.later up k), ih, Nat.succ_mul, add_assoc]
  have mem (k : ℕ) (t : ℤ) (ht : k + scale H 11 ≤ t) : g ^ (k : ℤ) • v ∈ returns (g ^ t • z) a := by
    have base {t : ℤ} (j : ℤ) (hj : j = 0 ∨ j = -1) (ht : scale H 11 ≤ t) : v ∈ returns (g ^ t • z) (g ^ j • a) :=
      hg.mem_returns_iterate same small small' hv hj ht
    induction k generalizing t with
    | zero => simpa using base 0 (.inl rfl) (by omega)
    | succ k ih =>
      -- From `v` on, the returns to `a` are also returns to `g⁻¹ • a`, and `g` takes those to returns to `a`.
      have h := ih (t - 1) (by omega)
      have h₀ : v ∈ returns (g ^ (t - 1) • z) a := by simpa using base (t := t - 1) 0 (.inl rfl) (by omega)
      have h₁ := base (t := t - 1) (-1) (.inr rfl) (by omega)
      have closer := (before_of_index_le ha.simple h₀ h (by rw [index_eq]; omega)).inv
        (hz.simple.act _) ha.simple h₀.1 h
      simpa only [smul_zpow_smul, sub_add_cancel, neg_add_cancel, zpow_zero, one_smul, Nat.cast_succ] using
        act_mem_returns g ⟨inv_mem_crossings.1
          (mem_crossings_of_encloses (inv_mem_crossings.2 h.1) (inv_mem_crossings.2 h₁.1) closer), h.2⟩
  have few : (returns (g ^ (scale H 11 : ℤ) • z) a).ncard ≤ scale H 13 :=
    hg.ncard_returns_le (hz.smul (zpow_mem hg.mem _)).toIsLoop ha.toIsLoop
      (hg.short.small_zpow (small'.raise 11) (by omega)) (small.raise 12)
  refine ⟨v, p, hv, pos, ?early, shifts, index_eq, mem, _, few, fun k => ?count⟩
  case early =>
    rw [← one_mul p, ← index_eq]
    exact (index_le_ncard ((hv.later up 1).mem_returns (zpow_smul_mem_basin _) le_rfl).1).trans
      (hg.ncard_returns_le (ha.smul (zpow_mem hg.mem _)).toIsLoop ha.toIsLoop
        (hg.short.small_zpow small (by have := hg.le_scale 3; omega)) (small.raise 4))
  case count =>
    -- The number of returns after `g ^ k • v` does not depend on `k`.
    have h₀ := index_add_index (u := v) (hz.simple.act (g ^ (scale H 11 : ℤ))) ha.simple
      (by simpa only [Nat.cast_zero, zpow_zero, one_smul] using mem 0 (scale H 11) (by omega))
    have h := index_add_index (hz.simple.act _) ha.simple (mem k _ le_rfl)
    conv_lhs at h => rw [index_eq, ← zpow_smul_zpow, ← smul_inv', index_act]
    omega

/-! ## Comparing two chains -/

namespace PeriodicChain

/-- If the iterates of `y` and `z` come close, then many consecutive iterates of `v'` under `g'` lie between two
iterates of `v` under `g`, and so on the axis of `g`. -/
theorem onAxis_of_close (chain : PeriodicChain n H g a z v p) (chain' : PeriodicChain n H g' a y v' p')
    (ha : Simple a) (up : a < g • a) (ht : scale H 14 ≤ t)
    (close : g' ^ t • y ∈ Set.uIcc (g ^ (t - 1) • z) (g ^ (t + 1) • z))
    (lo : scale H 5 ≤ j) (hi : j ≤ scale H 6) :
    OnAxis g a (scale H 7 + (iterations n - 1)) 0 (g' ^ (j : ℤ) • v') := by
  have sizes := And.intro (scale_lt H 6 7) (And.intro (scale_lt H 7 11) (scale_lt H 11 14))
  have shared (k : ℕ) (hk : k ≤ scale H 7) : g ^ (k : ℤ) • v ∈ returns (g' ^ t • y) a :=
    ⟨mem_crossings_of_between (chain.mem k _ (by omega)).1 (chain.mem k _ (by omega)).1 close,
      chain.onAxis.simple.act _⟩
  have mem := chain'.mem j t (by omega)
  have := chain.le
  have := chain'.le
  refine ((chain.onAxis.later up 0).mono up (by omega) le_rfl).between (chain.onAxis.later up _) ha mem
    (before_of_index_le ha (shared 0 (Nat.zero_le _)) mem ?_) (before_of_index_le ha mem (shared _ le_rfl) ?_)
  all_goals rw [chain.index_eq, chain'.index_eq]
  · have := Nat.le_mul_of_pos_right j chain'.pos
    omega
  · have := Nat.le_mul_of_pos_right (scale H 7) chain.pos
    have : _ ≤ scale H 7 := mul_le_scale (q := p') hi (by have := scale_lt H 5 6; omega)
    omega

/-- If two late iterates coincide, then the periods are equal, as we see by counting their returns. -/
theorem period_eq (chain : PeriodicChain n H g a z v p) (chain' : PeriodicChain n H g' a y v' p')
    (ht : scale H 14 ≤ t) (eq : g ^ t • z = g' ^ t • y) : p = p' := by
  have sizes := And.intro (scale_lt H 11 13) (scale_lt H 13 14)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + scale H 11 := ⟨(t - scale H 11).toNat, by omega⟩
  obtain ⟨c, hc, count⟩ := chain.count
  obtain ⟨c', hc', count'⟩ := chain'.count
  have total : k * p + c = k * p' + c' := by rw [← count, ← count', eq]
  rcases lt_trichotomy p p' with lt | e | lt
  · have := Nat.mul_succ .. ▸ Nat.mul_le_mul_left k (Nat.succ_le_of_lt lt); omega
  · exact e
  · have := Nat.mul_succ .. ▸ Nat.mul_le_mul_left k (Nat.succ_le_of_lt lt); omega

/-- Two braids with the same period agree where their axes overlap. -/
theorem smul_eq (chain : PeriodicChain n H g a z v p) (chain' : PeriodicChain n H g' a y v' p) (ha : Simple a)
    (up : a < g • a) (h : OnAxis g a m 0 (g' ^ (j : ℤ) • v')) (h' : OnAxis g a m 0 (g' ^ ((j + 1 : ℕ) : ℤ) • v')) :
    g' • g' ^ (j : ℤ) • v' = g • g' ^ (j : ℤ) • v' := by
  have step := (h.later up 1).mem_returns (zpow_smul_mem_basin _) le_rfl
  rw [Nat.cast_one, zpow_one] at step
  rw [smul_zpow_smul, ← Nat.cast_succ]
  refine eq_of_index_eq ha (h'.mem_returns (zpow_smul_mem_basin _) (iterate_le up (by omega))) step ?_
  rw [chain.shifts _ _ h, chain'.index_eq, chain'.index_eq, Nat.succ_mul, add_assoc]

end PeriodicChain

/-- If a late iterate of `y` under `g'` lies among the late iterates of `z` under `g`, then one small loop lies below
both leaves. -/
theorem Modest.exists_common_transversal (hg : Modest n H g) (hg' : Modest n H g') (hz : Essential n z)
    (hy : Essential n y) (sz : Small H z) (sy : Small H y) (ht : scale H 8 < t)
    (close : g' ^ t • y ∈ Set.uIcc (g ^ (t - 1) • z) (g ^ (t + 1) • z)) :
    ∃ a, Small (scale H 3) a ∧ SameLeaf n g a z ∧ SameLeaf n g' a y := by
  obtain ⟨a, same, small, below⟩ := hg.exists_sameLeaf hz sz
  obtain ⟨a', same', small', below'⟩ := hg'.exists_sameLeaf hy sy
  -- The higher of `a` and `a'` will do. If it were above the other leaf, it would separate the two late iterates.
  rcases le_total a a' with le | le
  · refine ⟨a', small', same.of_mem_basin same'.essential
      ((mem_basin_or_above mem_basin_self le).resolve_right fun above => (below' t (by omega)).not_gt ?_), same'⟩
    have lt (k : ℤ) (hk : scale H 8 ≤ k) := hg.iterate_lt same (sz.mono (BraidConjugacy.le_scale H 3)) small' above hk
    exact close.2.trans_lt (max_lt (lt _ (by omega)) (lt _ (by omega)))
  · refine ⟨a, small, same, same'.of_mem_basin same.essential ((mem_basin_or_above mem_basin_self le).resolve_right
      fun above => (hg'.iterate_lt same' (sy.mono (BraidConjugacy.le_scale H 3)) small above ht.le).not_ge ?_)⟩
    exact (le_min (below (t - 1) (by omega)) (below (t + 1) (by omega))).trans close.1

/-- **Braids with close leaves stretch the same part of the disc.** If moreover two late iterates with the same exponent
coincide, then the braids agree on that part. -/
theorem Modest.core_subset (hg : Modest n H g) (hg' : Modest n H g') (hz : Essential n z) (hy : Essential n y)
    (sz : Small H z) (sy : Small H y) (ht : scale H 14 ≤ t)
    (close : g' ^ t • y ∈ Set.uIcc (g ^ (t - 1) • z) (g ^ (t + 1) • z)) :
    core n g' ⊆ core n g ∧ (g ^ t • z = g' ^ t • y → ∀ x ∈ core n g', g • x = g' • x) := by
  obtain ⟨a, small, same, same'⟩ :=
    hg.exists_common_transversal hg' hz hy sz sy (by have := scale_lt H 8 14; omega) close
  obtain ⟨v, p, chain⟩ := hg.exists_periodicChain same small (sz.mono (BraidConjugacy.le_scale H 3))
  obtain ⟨v', p', chain'⟩ := hg'.exists_periodicChain same' small (sy.mono (BraidConjugacy.le_scale H 3))
  obtain ⟨ha, -, up, -⟩ := same
  -- Some `n + 2` consecutive iterates of `v'` lie on the axis of `g`, and they fill the core of `g'`.
  have onAxis (j : ℕ) (hj : j ≤ n + 1) := chain.onAxis_of_close (j := j + scale H 5) chain' ha.simple up ht close
    (Nat.le_add_left ..) (by have := hg.le_scale 5; have := scale_lt H 5 6; omega)
  have fills {γ : Braid} (hγ : γ ∈ Br 0 n) {x : F} (hx : x ∈ core n g')
      (h : ∀ j ≤ n, γ • g' ^ ((j + scale H 5 : ℕ) : ℤ) • v' = g' ^ ((j + scale H 5 : ℕ) : ℤ) • v') : γ • x = x :=
    fixes_core hg'.mem hγ ((hg'.essential_of_onAxis ha chain'.onAxis).smul (zpow_mem hg'.mem (scale H 5)))
      (by simpa only [zpow_smul_zpow, Nat.cast_add] using h) hx
  refine ⟨fun x hx γ hγ c hc fixes => fills hγ hx fun j hj =>
    hg.mem_core_of_onAxis ha (onAxis j (by omega)) γ hγ c hc fixes, fun eq x hx => ?_⟩
  obtain rfl := chain.period_eq chain' ht eq
  rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul]
  refine fills (mul_mem (inv_mem hg.mem) hg'.mem) hx fun j hj => ?_
  rw [mul_smul, inv_smul_eq_iff]
  exact chain.smul_eq chain' ha.simple up (onAxis j (by omega))
    (by rw [Nat.add_right_comm]; exact onAxis (j + 1) (by omega))

/-! ## High powers -/

/-- The braids `e` and `e'` agree on the core of `g`, map it into itself, and commute with `g` there. -/
def CommuteOnCore (n : ℕ) (g e e' : Braid) : Prop :=
  ∀ x ∈ core n g, e • x ∈ core n g ∧ e' • x = e • x ∧ g • e • x = e • g • x

theorem CommuteOnCore.symm (h : CommuteOnCore n g e e') (hg : g ∈ Br 0 n) : CommuteOnCore n g e' e := fun x hx => by
  rw [(h x hx).2.1, (h _ (smul_mem_core hg (.refl g) hx)).2.1]
  exact ⟨(h x hx).1, rfl, (h x hx).2.2⟩

/-- A braid that commutes with `g` on the core commutes with its powers there. -/
theorem zpow_smul_comm_of_core (hg : g ∈ Br 0 n) (h : ∀ x ∈ core n g, g • e • x = e • g • x) (hx : x ∈ core n g)
    (k : ℤ) : g ^ k • e • x = e • g ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [← smul_zpow_smul, ih, h _ (zpow_smul_mem_core hg hx k), smul_zpow_smul]
  | pred k ih =>
    rw [← smul_left_cancel_iff g, h _ (zpow_smul_mem_core hg hx _), smul_zpow_smul, smul_zpow_smul, sub_add_cancel, ih]

/-- **The exponent is small, or it does not matter.** Let `χ` be a high power of `g` on the core. If it conjugates one
short braid to another, then they commute with `g` on the core. Compare the paper's Lemma 17.3. -/
theorem Modest.commuteOnCore (hg : Modest n H g) (he : e ∈ Br 0 n) (he' : e' ∈ Br 0 n) (hχ : χ ∈ Br 0 n)
    (short : Short H e) (short' : Short H e') (hx : Essential n x) (mem : x ∈ core n g) (small : Small H x)
    (conj : e' * χ = χ * e) (power : ∀ y ∈ core n g, χ • y = g ^ t • y) (ht : scale (4 * H) 14 ≤ t.natAbs) :
    CommuteOnCore n g e e' := by
  have inner {y : F} (hy : y ∈ core n g) := zpow_smul_mem_core hg.mem hy
  wlog pos : 0 ≤ t generalizing e e' χ t
  · exact (this (t := -t) he' he (inv_mem hχ) short' short
      (by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← conj, mul_inv_cancel_right])
      (fun y hy => by rw [inv_smul_eq_iff, power _ (inner hy _)]; simp) (by omega) (by omega)).symm hg.mem
  -- The iterate of `e • x` under `g` is close to that of `e' • x` under `e' * g * e'⁻¹`.
  have image {y : F} (hy : y ∈ core n g) : χ • e • y = (e' * g * e'⁻¹) ^ t • e' • y := by
    rw [← mul_smul, ← conj, conj_zpow]
    simp only [mul_smul, inv_smul_smul, power y hy]
  have big := hg.mono (show H ≤ 4 * H by omega)
  have close := hg.smul_mem_uIcc (γ := g ^ (-t) * χ) (mul_mem (zpow_mem hg.mem _) hχ) hx
    (fun k => by rw [mul_smul, power _ (inner mem k), zpow_neg, inv_smul_smul]) (hx.smul he) t
  rw [mul_smul, zpow_neg, smul_inv_smul, image mem] at close
  obtain ⟨subset, agree⟩ := big.core_subset
    ⟨hg.toStretches.conj he', ((short'.mul hg.short).mul short'.inv).mono (by omega), big.short_turn, big.pegs_le⟩
    (hx.smul he) (hx.smul he') ((short.small small).mono (by omega)) ((short'.small small).mono (by omega))
    (by omega) close
  -- So `e'` maps the core into itself, and then so does `e`.
  have into {y : F} (hy : y ∈ core n g) : e • y ∈ core n g := by
    have h := inner (subset (smul_mem_core_conj he' (inner hy t))) (-t)
    suffices e • y = g ^ (-t) • e' • g ^ t • y by rwa [this]
    rw [← smul_left_cancel_iff χ, power _ h, ← mul_smul, ← conj, mul_smul, power y hy, zpow_neg, smul_inv_smul]
  -- Now the two iterates are equal, so `g` and `e' * g * e'⁻¹` agree.
  have comm (y : F) (hy : y ∈ core n g) : g • e' • y = e' • g • y := by
    simpa only [mul_smul, inv_smul_smul] using
      agree (by rw [← power _ (into mem), image mem]) _ (smul_mem_core_conj he' hy)
  have same {y : F} (hy : y ∈ core n g) : e' • y = e • y := by
    rw [← smul_left_cancel_iff (g ^ t), zpow_smul_comm_of_core hg.mem comm hy, ← power y hy, ← power _ (into hy),
      ← mul_smul, conj, mul_smul]
  exact fun y hy => ⟨into hy, same hy, by rw [← same hy, comm y hy, same (smul_mem_core hg.mem (.refl g) hy)]⟩

end BraidConjugacy
