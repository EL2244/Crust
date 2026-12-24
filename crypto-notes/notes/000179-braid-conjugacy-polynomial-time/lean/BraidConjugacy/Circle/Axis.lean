import BraidConjugacy.Circle.Wide
import BraidConjugacy.Circle.Basins
import BraidConjugacy.Circle.Mirror

/-!
# The attracting leaf crosses the repelling leaf early

The iterates `g ^ i • a` approach the attracting leaf as `i` grows, and the repelling leaf as `i` falls. We show that a
return that is wide for a few iterates remains a return all the way to these limits. So a number of iterations that
depends only on the surface reveals a closest return of the attracting leaf, however slowly the iterates converge. This
is the counterpart of the paper's Lemma 12.1 and Proposition 12.2.
-/

noncomputable section

namespace BraidConjugacy

variable {G Γ : Type*} [Group G] [LinearOrder G] [SurfaceGroup G] [Group Γ] [MulDistribMulAction Γ G]
  [PreservesOrder Γ G] {g : Γ} {a r s t u u₁ u₂ u₃ : G}

/-! ## Consecutive iterates of a return -/

/-- The crossings from the left of `r` with `t` that come after `u₁`, up to `u₂`. -/
def stretch (r t u₁ u₂ : G) : Set G := {z | FromLeft r t z ∧ u₁ < z ∧ z ≤ u₂}

theorem finite_stretch : (stretch r t u₁ u₂).Finite := (SurfaceGroup.finite_crossings r t).subset fun _ h => h.1.mem

theorem FromLeft.mul_le_mul (ht : Simple t) (h₁ : FromLeft r t u₁) (h₂ : FromLeft r t u₂) (h : u₁ ≤ u₂) :
    u₂ * t ≤ u₁ * t := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  exact not_lt.1 fun h' => Apart.not_cross ht u₁ u₂
    (.inl ⟨.inl ⟨h, h₂.lt.trans h₁.lt_mul⟩, .inl ⟨h₁.lt.trans h₁.lt_mul, h'⟩⟩)

/-- If the lift of `r` that passes the return `u₃` starts early, then it runs beside the stretch from `u₂` to `u₃`, and
finds a copy of it inside the stretch from `u₁` to `u₂`. -/
theorem ncard_stretch_lt (ht : Simple t) (simple : Simple u₁) (h₁ : FromLeft r t u₁) (h₂ : FromLeft r t u₂)
    (h₃ : FromLeft r t u₃) (h₂₃ : u₂ < u₃) (i₁₂ : u₁⁻¹ < u₂⁻¹) (i₂₃ : u₂⁻¹ < u₃⁻¹) (early : u₂ * u₁⁻¹ < u₃ * u₂⁻¹) :
    (stretch r t u₂ u₃).ncard < (stretch r t u₁ u₂).ncard := by
  obtain ⟨w, rfl⟩ : ∃ w, u₃ = w * u₂ := ⟨u₃ * u₂⁻¹, by simp⟩
  rw [mul_inv_cancel_right] at early
  obtain ⟨p₁, p₂, p₃⟩ := fromLeft_iff.1 h₂
  have beyond : u₂ * t < u₂ * u₁⁻¹ := mul_lt_mul_of_lt_inv h₁.lt_inv i₁₂
  have w₁ : w * u₂ < w * r := by simpa [mul_assoc] using mul_lt_mul_of_lt_inv p₁ ((p₂.trans p₃).trans i₂₃)
  have w₂ : w * r < w * u₂ * t := by simpa [mul_assoc] using mul_lt_mul_of_lt_inv p₂ (p₃.trans i₂₃)
  -- The deck transformation `w⁻¹` keeps the order of this stretch, and takes its crossings to crossings.
  have turn {x y : G} (h : x < y) (hy : y ≤ u₂ * t) : w⁻¹ * x < w⁻¹ * y :=
    mul_lt_mul_of_lt_inv h (by simpa using hy.trans_lt (beyond.trans early))
  have low {z : G} (hz : FromLeft r t z) : z ≤ u₂ * t := (hz.lt.trans h₂.lt_mul).le
  have copy {z : G} (hz : FromLeft r t z) (z₂ : u₂ ≤ z) (z₃ : z ≤ w * u₂) : FromLeft r t (w⁻¹ * z) := by
    have e₁ := w₂.trans_le (hz.mul_le_mul ht h₃ z₃)
    have e₂ := h₂.mul_le_mul ht hz z₂
    exact ⟨one_lt_of_lt (turn hz.one_lt (low hz)), by simpa using turn (z₃.trans_lt w₁) (e₁.le.trans e₂),
      by simpa [mul_assoc] using turn e₁ e₂⟩
  -- Even the copy of `u₂` comes after `u₁`, since it is closer and `u₁` is a closest return.
  have closer : u₁⁻¹ < (w⁻¹ * u₂)⁻¹ := by
    simpa using mul_lt_mul_of_inv_le (g := u₂⁻¹) (by simpa using (low h₂).trans beyond.le) early
  have start : u₁ < w⁻¹ * u₂ := (lt_or_gt_of_ne fun e => closer.ne (congrArg _ e)).resolve_right fun h =>
    closer.not_gt ((copy h₂ le_rfl h₂₃.le).inv_lt_inv h₁ simple h)
  rw [Nat.lt_iff_add_one_le, ← Set.ncard_insert_of_notMem (a := u₂) (fun h => lt_irrefl _ h.2.1) finite_stretch]
  refine Set.ncard_le_ncard_of_injOn (w⁻¹ * ·) ?_ (fun _ _ _ _ => mul_left_cancel) finite_stretch
  have le {z : G} (h : z ≤ w * u₂) : w⁻¹ * z ≤ u₂ :=
    h.eq_or_lt.elim (by simp +contextual) fun h => by simpa using (turn h (low h₃)).le
  rintro z (rfl | ⟨hz, z₂, z₃⟩)
  · exact ⟨copy h₂ le_rfl h₂₃.le, start, le h₂₃.le⟩
  · exact ⟨copy hz z₂.le z₃, start.trans (turn z₂ (low hz)), le z₃⟩

/-- If four consecutive iterates of `u` are returns of `r`, then `u` lies in the basin of `r`, and the other end of the
chord from `g • u` along `u⁻¹` lies above it. The reason is that `g` maps each stretch into the next, so that the
stretches cannot get shorter. -/
theorem overtakes (hr : Simple r) (hu : Simple u) (up : r < g • r) (up' : u < g • u)
    (h : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → FromLeft r s (g ^ k • u)) : Above g r (g • u * u⁻¹) ∧ ∃ k : ℤ, r < g ^ k • u := by
  have h₀ : FromLeft r s u := by simpa using h 0 le_rfl (by omega)
  have inv_up : u⁻¹ < g • u⁻¹ := by
    simpa [smul_inv'] using h₀.inv_lt_inv (h 1 (by omega) (by omega)) (hu.act _) (by simpa)
  have inv_lt {i j : ℤ} (hij : i < j) : (g ^ i • u)⁻¹ < (g ^ j • u)⁻¹ := by
    simpa only [smul_inv'] using strictMono_iterates inv_up hij
  -- The later iterates also cross the shorter transversal `u⁻¹`.
  have l (k : ℤ) (k₁ : 0 < k) (k₃ : k ≤ 3) : FromLeft r u⁻¹ (g ^ k • u) :=
    (h k k₁.le k₃).mono (h k k₁.le k₃).lt le_rfl h₀.lt_inv.le (by simpa using inv_lt k₁)
  have l₁ : FromLeft r u⁻¹ (g • u) := by simpa using l 1 (by omega) (by omega)
  have shift (k : ℤ) : g ^ k • (g • u * u⁻¹) = g ^ (k + 1) • u * (g ^ k • u)⁻¹ := by
    rw [smul_mul', smul_inv', zpow_smul_smul]
  -- If the far end moved up, then the second stretch would be shorter than the first, which `g` maps into it.
  have down : g • (g • u * u⁻¹) ≤ g • u * u⁻¹ := not_lt.1 fun early => by
    refine (ncard_stretch_lt hu.inv (hu.act _) (l 1 (by omega) (by omega)) (l 2 (by omega) (by omega))
      (l 3 (by omega) le_rfl) (strictMono_iterates up' (by omega)) (inv_lt (by omega)) (inv_lt (by omega)) ?_).not_ge
      (Set.ncard_le_ncard_of_injOn (g • ·) ?_ (fun _ _ _ _ => smul_left_cancel g) finite_stretch)
    · have := strictMono_iterates early (show (1 : ℤ) < 2 by omega)
      simp only [shift] at this
      exact this
    rintro z ⟨hz, z₁, z₂⟩
    rw [← act_lt_act g, smul_zpow_smul] at z₁
    rw [← act_le_act g, smul_zpow_smul] at z₂
    have lt := z₂.trans_lt (l 3 (by omega) le_rfl).lt
    have := crossings_inv_subset hr l₁.mem
      (smul_inv' g u ▸ ((hz.act g).mono lt up.le le_rfl (hz.act g).lt_inv).mem)
    obtain ⟨c₁, c₂, c₃⟩ := (mem_crossings.1 this).resolve_right fun h => lt.not_gt h.2.2
    exact ⟨⟨c₁, c₂, c₃⟩, z₁, z₂⟩
  have above : Above g r (g • u * u⁻¹) := fun k => (iterate_le up (le_max_left k 0)).trans_lt <|
    ((act_lt_act _).2 l₁.lt_mul).trans_le (by simpa using iterate_ge down (le_max_right k 0))
  refine ⟨above, ?_⟩
  -- If the iterates of `u` never passed `r`, then they would all be crossings of `r` with `s`.
  by_contra! never
  refine up'.ne' (fixed_of_finite (SurfaceGroup.finite_crossings r s) fun k => ?_)
  induction k with
  | zero => simpa using h₀.mem
  | succ k ih =>
    refine crossings_inv_subset hr ih
      (FromLeft.mem ⟨(h₀.act _).one_lt, (strictMono_iterates up' (lt_add_one _)).trans_le (never _), ?_⟩)
    rw [Nat.cast_succ, ← shift]
    exact (above.zpow_smul _).lt mem_basin_self

/-! ## The axis -/

/-- `u` is a return of every late iterate of `a` to every early one, and so of the attracting leaf to the repelling one.
Such returns form a line on which `g` acts by a shift. -/
structure OnAxis (g : Γ) (a : G) (i j : ℤ) (u : G) : Prop where
  simple : Simple u
  mem : ∀ r ∈ basin g a, ∀ s ∈ basin g a, g ^ i • a ≤ r → s ≤ g ^ j • a → u ∈ crossings r s

omit [SurfaceGroup G] in
theorem OnAxis.zpow_smul {i j : ℤ} (h : OnAxis g a i j u) (t : ℤ) : OnAxis g a (t + i) (t + j) (g ^ t • u) := by
  refine ⟨h.simple.act _, fun r hr s hs hi hj => ?_⟩
  rw [← zpow_smul_zpow, ← act_le_act (g ^ (-t))] at hi hj
  simpa using (act_mem_crossings (g ^ t)).2
    (h.mem _ (zpow_smul_mem hr (-t)) _ (zpow_smul_mem hs (-t)) (by simpa using hi) (by simpa using hj))

omit [SurfaceGroup G] in
theorem OnAxis.conj {i j : ℤ} (h : OnAxis g a i j u) (γ : Γ) : OnAxis (γ * g * γ⁻¹) (γ • a) i j (γ • u) := by
  refine ⟨h.simple.act _, fun r hr s hs hi hj => ?_⟩
  have back {x : G} (hx : x ∈ basin (γ * g * γ⁻¹) (γ • a)) : γ⁻¹ • x ∈ basin g a := by
    simpa [mul_assoc] using act_mem_basin γ⁻¹ hx
  rw [← act_le_act γ⁻¹] at hi hj
  simp only [conj_zpow, mul_smul, inv_smul_smul] at hi hj
  simpa using (act_mem_crossings γ).2 (h.mem _ (back hr) _ (back hs) hi hj)

omit [SurfaceGroup G] in
theorem OnAxis.mono {i j i' j' : ℤ} (h : OnAxis g a i j u) (up : a < g • a) (hi : i ≤ i') (hj : j' ≤ j) :
    OnAxis g a i' j' u :=
  ⟨h.simple, fun r hr s hs h₁ h₂ => h.mem r hr s hs ((iterate_le up hi).trans h₁) (h₂.trans (iterate_le up hj))⟩

/-- A return that is wide for three iterations is fixed, or it lies on the axis in one of its two directions. -/
theorem onAxis_of_wide {i j : ℤ} (ha : Simple a) (hu : Simple u) (up : a < g • a) (moved : g • u ≠ u)
    (wide : Wide (g ^ i • a) (g ^ (i + 3) • a) (g ^ j • a) (g ^ (j + 3) • a) u) (left : u < g ^ i • a) :
    OnAxis g a i j u ∨ OnAxis g a j i u⁻¹ := by
  have l (k p q : ℤ) (hp : i + k ≤ p ∧ p ≤ i + k + 3) (hq : j + k ≤ q ∧ q ≤ j + k + 3) :
      FromLeft (g ^ p • a) (g ^ q • a) (g ^ k • u) := by
    have := wide (g ^ (p - k) • a) (g ^ (q - k) • a) (iterate_le up (by omega)) (iterate_le up (by omega))
      (iterate_le up (by omega)) (iterate_le up (by omega))
    obtain ⟨c₁, c₂, c₃⟩ := (mem_crossings.1 this).resolve_right fun h =>
      (left.trans_le (iterate_le up (by omega))).not_gt h.2.2
    simpa only [zpow_smul_zpow, add_sub_cancel] using FromLeft.act (g ^ k) ⟨c₁, c₂, c₃⟩
  have l₀ (p q : ℤ) (hp : i ≤ p ∧ p ≤ i + 3) (hq : j ≤ q ∧ q ≤ j + 3) : FromLeft (g ^ p • a) (g ^ q • a) u := by
    simpa using l 0 p q (by omega) (by omega)
  have corner := l₀ i j (by omega) (by omega)
  have both := l₀ (i + 1) (j + 1) (by omega) (by omega)
  have both' := l 1 (i + 1) (j + 1) (by omega) (by omega)
  rw [zpow_one] at both'
  rcases lt_or_gt_of_ne moved with down | up'
  · -- `u` lies below the basin and `u⁻¹` above it.
    have down' := both'.inv_lt_inv both hu down
    rw [← smul_inv'] at down'
    refine .inr ⟨hu.inv, fun r hr s hs hj hi => inv_mem_crossings.2 (corner.mono ?_ hi hj ?_).mem⟩
    · exact not_le.1 fun h =>
        down.not_gt (lt_smul_of_mem_basin up (basin_convex hs (zpow_smul_mem_basin i) h left.le))
    · exact not_le.1 fun h =>
        down'.not_gt (lt_smul_of_mem_basin up (basin_convex (zpow_smul_mem_basin j) hr corner.lt_inv.le h))
  -- `u` and `u⁻¹` both lie in the basin, by `overtakes` and its mirror image.
  have four (k : ℤ) (h₀ : 0 ≤ k) (h₃ : k ≤ 3) := l k (i + 3) (j + 3) (by omega) (by omega)
  have rises (p : ℤ) := lt_smul_of_mem_basin up (zpow_smul_mem_basin (g := g) (a := a) p)
  have above := (overtakes (ha.act _) hu (rises _) up' four).1
  have inv_up : u⁻¹ < g • u⁻¹ := smul_inv' g u ▸ both.inv_lt_inv both' (hu.act g) up'
  have falls {x : G} (h : x < g • x) : Mirror.of x < g⁻¹ • Mirror.of x :=
    (Mirror.of_lt_of (b := g⁻¹ • x)).2 ⟨fun e => h.ne (by simp [inv_smul_eq_iff.1 e]),
      .inr (by simpa using (act_lt_act g⁻¹).2 h)⟩
  have back (k : ℤ) : g⁻¹ ^ k • Mirror.of (g ^ (3 : ℤ) • u⁻¹) = Mirror.of (g ^ (-k + 3) • u)⁻¹ :=
    show g⁻¹ ^ k • g ^ (3 : ℤ) • u⁻¹ = (g ^ (-k + 3) • u)⁻¹ by rw [inv_zpow', zpow_smul_zpow, smul_inv']
  obtain ⟨k, hk⟩ := (overtakes (g := g⁻¹) (Mirror.simple_of (ha.act (g ^ (j + 3))))
    (Mirror.simple_of (hu.inv.act (g ^ (3 : ℤ)))) (falls (rises _))
    (falls (lt_smul_of_mem_basin inv_up (zpow_smul_mem_basin 3)))
    fun k h₀ h₃ => back k ▸ Mirror.fromLeft_of (four (-k + 3) (by omega) (by omega))).2
  rw [back, Mirror.of_lt_of, ← smul_inv'] at hk
  have inside : u⁻¹ ∈ basin g a := ⟨j, -(-k + 3) + (j + 3), corner.lt_inv.le, by
    rw [← zpow_smul_zpow, zpow_neg, ← act_le_act (g ^ (-k + 3)), smul_inv_smul]
    exact (hk.2.resolve_left fun e => (rises (j + 3)).ne (by simp [e])).le⟩
  refine .inl ⟨hu, fun r ⟨_, p, _, hp⟩ s hs hi hj => ?_⟩
  have lt := (left.trans_le hi).trans_le hp
  -- A late loop crosses the inverse of each early iterate of `u` at the next iterate. So it crosses all these
  -- inverses at `u`, and they go down to the repelling leaf.
  have link (k : ℤ) (hk : k < 0) : g ^ (k + 1) • u ∈ crossings (g ^ p • a) (g ^ k • u)⁻¹ := by
    refine FromLeft.mem ⟨(corner.act _).one_lt, (iterate_le up' (show k + 1 ≤ 0 by omega)).trans_lt (by simpa), ?_⟩
    simpa only [smul_mul', smul_inv', zpow_smul_smul, zpow_smul_zpow, sub_add_cancel]
      using above.zpow_smul k (p - (i + 3))
  have chain (m : ℕ) : u ∈ crossings (g ^ p • a) (g ^ (-m - 1 : ℤ) • u)⁻¹ := by
    induction m with
    | zero => simpa using link (-1) (by omega)
    | succ m ih =>
      exact crossings_inv_subset (ha.act _) (link _ (by omega))
        (by rwa [show (-(m + 1 : ℕ) - 1 + 1 : ℤ) = -m - 1 by omega])
  obtain ⟨q, -, hq, -⟩ := mem_basin_trans (mem_basin_symm inside) hs
  obtain ⟨c₁, c₂, c₃⟩ := (mem_crossings.1 (chain q.natAbs)).resolve_right fun h => lt.not_gt h.2.2
  refine (FromLeft.mono ⟨c₁, c₂, c₃⟩ (left.trans_le hi) hp ?_ (hj.trans_lt corner.lt_inv)).mem
  rw [← smul_inv']
  exact (iterate_le inv_up (by omega)).trans hq

/-- The number of iterations after which a return on the axis has appeared. -/
def iterationsFor (D : ℕ) : ℕ := 3 * wedgesFor D

/-- The homeomorphism `g` maps the surface to itself. -/
def Surface.Invariant (S : Surface G) (g : Γ) : Prop := ∀ (k : ℤ), ∀ x ∈ S.loops, g ^ k • x ∈ S.loops

/-- Some return to `a` of one of its first `m` iterates is fixed. -/
def RevealsFixed (g : Γ) (m : ℕ) (a : G) : Prop := ∃ k ≤ m, ∃ u ∈ returns (g ^ (k : ℤ) • a) a, g • u = u

theorem revealsFixed_of_mem {m : ℕ} {i j : ℤ} (hu : u ∈ returns (g ^ i • a) (g ^ j • a)) (fixed : g • u = u)
    (h : i - j ≤ m) (h' : j - i ≤ m) : RevealsFixed g m a := by
  wlog hij : j ≤ i generalizing i j u
  · exact this (inv_mem_returns hu) (by rw [smul_inv', fixed]) h' h (by omega)
  refine ⟨(i - j).toNat, by omega, u, ?_, fixed⟩
  have := act_mem_returns (g ^ (-j)) hu
  rwa [zpow_smul_of_fixed fixed, zpow_smul_zpow, zpow_smul_zpow, neg_add_cancel, zpow_zero, one_smul,
    show -j + i = (i - j).toNat by omega] at this

/-- **A few iterations reveal the axis,** unless they reveal a fixed loop. -/
theorem Surface.exists_onAxis (S : Surface G) (hS : S.Invariant g) (ha : a ∈ S.loops) (up : a < g • a) :
    RevealsFixed g (iterationsFor S.bound) a ∨ ∃ u, g • u ≠ u ∧ OnAxis g a (iterationsFor S.bound) 0 u := by
  obtain ⟨i, hi, j, hj, u, hu, wide⟩ := S.exists_wide (fun i => g ^ (3 * i : ℤ) • a) (fun _ _ => hS _ _ ha)
    fun i _ => strictMono_iterates up (by omega)
  simp only [Nat.cast_succ, mul_add_one] at wide
  have cross := wide _ _ le_rfl (iterate_le up (by omega)) le_rfl (iterate_le up (by omega))
  replace hu := S.simple hu
  unfold iterationsFor
  by_cases moved : g • u = u
  · exact .inl (revealsFixed_of_mem ⟨cross, hu⟩ moved (by omega) (by omega))
  have moved' : g • u⁻¹ ≠ u⁻¹ := by simpa [smul_inv'] using moved
  obtain h | h : OnAxis g a (3 * i) (3 * j) u ∨ OnAxis g a (3 * j) (3 * i) u⁻¹ := by
    rcases mem_crossings_iff_fromLeft.1 cross with l | l
    · exact onAxis_of_wide (S.simple ha) hu up moved wide l.lt
    · simpa only [inv_inv] using (onAxis_of_wide (S.simple ha) hu.inv up moved'
        (fun r s r₀ r₁ s₀ s₁ => inv_mem_crossings.2 (wide s r s₀ s₁ r₀ r₁)) l.lt).symm
  -- We shift the return along the axis until its transversal is `a`.
  all_goals
    refine .inr ?_
    have still {v : G} (hv : g • v ≠ v) (t : ℤ) : g • g ^ t • v ≠ g ^ t • v := by
      rwa [smul_zpow_smul, ← zpow_smul_smul, ne_eq, smul_left_cancel_iff]
  · exact ⟨_, still moved _, (h.zpow_smul (-(3 * j))).mono up (by omega) (by omega)⟩
  · exact ⟨_, still moved' _, (h.zpow_smul (-(3 * i))).mono up (by omega) (by omega)⟩

end BraidConjugacy
