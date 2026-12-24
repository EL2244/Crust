import Walking.Minicrypt.RandomOracle.RisingThreshold.Schedules
import Walking.Minicrypt.HeavyQueries.TotalProbability
/-! Constructs attack schedules for a size parameter μ by prepending one step at a time. Proves that loss 8c is
attainable in O(μ/c²) steps for 0<c≤1/8, and that O(μ/c) further steps extend the schedule for c=1/20 to any
smaller positive c. -/
namespace HeavyQueries
open QueryModel Scheduling

theorem le_of_mul {c x y : Rat} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  apply Rat.not_lt.1
  intro hl
  have := Rat.mul_lt_mul_of_pos_left hl hc
  grind

theorem exists_inv {x : Rat} (h : 0 < x) : ∃ y, 0 < y ∧ x * y = 1 :=
  ⟨x⁻¹, Rat.inv_pos.2 h, Rat.mul_inv_cancel _ (by grind)⟩

theorem exists_ceil {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ N : Nat, b ≤ N * a ∧ N * a ≤ b + a := by
  obtain ⟨i, i0, e⟩ := exists_inv ha
  obtain ⟨N, h1, h2⟩ := exists_nat_between (b * i) (Rat.mul_nonneg hb (Rat.le_of_lt i0))
  have g1 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt ha)
  have g2 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt ha)
  have e1 : b * i * a = b := by grind
  have e2 : (b * i + 1) * a = b + a := by grind
  exact ⟨N, e1 ▸ g1, e2 ▸ g2⟩

theorem le_div_of {μ x y : Rat} (h : 0 < μ) (e : x * μ ≤ y) : x ≤ y / μ := by
  refine le_of_mul h ?_
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
  exact e

def cons (a : Rat) (f : Nat → Rat) : Nat → Rat
  | 0 => a
  | j + 1 => f j

theorem push {μ : Rat} {N : Nat} {s : Numbers} (hμ : 0 < μ) (h : Schedule μ N s) (e c d l : Rat)
    (e0 : 0 < e) (e1 : e < 1 / 2) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (c1 : c ≤ s.c 0) (d1 : d ≤ s.d 0)
    (l0 : 2 * e ≤ l) (ht : e * (1 + s.V N - (l + 2 * c + 2 * d)) ≤ c * (1 - 2 * e))
    (hq : (s.lam 0 + 2 * s.c 0 + 2 * s.d 0 - (l + 2 * c + 2 * d)) * μ ≤ s.d 0 * e) :
    ∃ s', Schedule μ (N + 1) s' ∧ s'.lam 0 = l ∧ s'.c 0 = c ∧ s'.d 0 = d ∧ s'.V (N + 1) = s.V N := by
  refine ⟨⟨cons e s.ε, cons c s.c, cons d s.d, cons l s.lam⟩, ⟨?_, ?_, h.last, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl⟩
  · intro j hj
    cases j with
    | zero => exact ⟨e0, e1, c0, d0, show 0 ≤ l by grind⟩
    | succ j => exact h.range j (by omega)
  · intro j hj
    cases j with
    | zero => exact ⟨c1, d1⟩
    | succ j => exact h.mono j (by omega)
  · intro j hj
    cases j with
    | zero => exact l0
    | succ j => exact h.guess j (by omega)
  · intro j hj
    cases j with
    | zero => exact ht
    | succ j => exact h.time j (by omega)
  · intro j hj
    cases j with
    | zero => exact le_div_of hμ hq
    | succ j => exact h.query j (by omega)

theorem phase2 {μ c : Rat} (hμ : 0 < μ) (c0 : 0 < c) (N : Nat) : ∀ l : Rat, 2 * c ≤ l → l ≤ 1 →
    2 * μ * ((1 - l) * (1 - l + 4 * c)) + c * (1 - l * l) ≤ N * (8 * c * c) →
    ∃ s, Schedule μ N s ∧ s.lam 0 = l ∧ s.c 0 = c ∧ s.d 0 = 2 * c ∧ s.V N = 6 * c := by
  have le := @Rat.le_of_lt
  induction N with
  | zero =>
    intro l h1 h2 h3
    have e : l = 1 := by
      apply Classical.byContradiction
      intro hn
      have x : 0 < 1 - l := by grind
      have a := Rat.mul_pos hμ (Rat.mul_pos x (show 0 < 1 - l + 4 * c by grind))
      have b := Rat.mul_pos c0 (Rat.mul_pos x (show 0 < 1 + l by grind))
      simp only [Rat.natCast_ofNat] at h3
      grind
    refine ⟨⟨fun _ => 1 / 4, fun _ => c, fun _ => 2 * c, fun _ => 1⟩,
      ⟨fun j _ => by grind, fun j _ => by grind, by grind, fun j _ => by grind,
        fun j _ => ?_, fun j _ => by omega⟩, e.symm, rfl, rfl, ?_⟩
    · simp only [Numbers.V, Numbers.W]; grind
    · simp only [Numbers.V]; grind
  | succ N ih =>
    intro l h1 h2 h3
    have hN : (0 : Rat) ≤ N := by exact_mod_cast Nat.zero_le _
    have cc := Rat.mul_nonneg hN (le (Rat.mul_pos c0 c0))
    have one := ih 1 (by grind) (by grind) (by grind)
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at h3
    by_cases hl : l = 1
    · obtain ⟨s, hs, a1, a2, a3, a4⟩ := one
      have := push hμ hs (1 / 4) c (2 * c) l (by grind) (by grind) (by grind) (by grind) (by grind)
        (by grind) (by grind) (by rw [a4, hl]; grind) (by rw [a1, a2, a3, hl]; grind)
      rwa [a4] at this
    · have x : 0 < 1 - l := by grind
      have y0 : 0 < 1 - l + 2 * c := by grind
      obtain ⟨z, z0, ez⟩ := exists_inv y0
      obtain ⟨i, i0, ei⟩ := exists_inv hμ
      have e0 := Rat.mul_pos c0 z0
      have ee : c * z * (1 - l + 2 * c) = c := by grind
      generalize c * z = e at e0 ee
      clear ez
      have l0 : 2 * e ≤ l := le_of_mul y0 (by
        have := Rat.mul_nonneg (le x) (show 0 ≤ l - 2 * c by grind)
        grind)
      have t0 := Rat.mul_pos (Rat.mul_pos c0 e0) i0
      have et : c * e * i * μ = c * e := by grind
      generalize c * e * i = t at t0 et
      clear ei
      have : ∃ l', l' ≤ l + 2 * t ∧ ∃ s, Schedule μ N s ∧ s.lam 0 = l' ∧ s.c 0 = c ∧
          s.d 0 = 2 * c ∧ s.V N = 6 * c := by
        by_cases hc : 1 ≤ l + 2 * t
        · exact ⟨1, hc, one⟩
        · refine ⟨l + 2 * t, Rat.le_refl, ih _ (by grind) (by grind) ?_⟩
          have ct := Rat.mul_pos c0 t0
          have p1 := Rat.mul_nonneg (le ct) (show 0 ≤ l - 2 * e by grind)
          have p2 := Rat.mul_pos ct t0
          have q : 2 * μ * ((1 - (l + 2 * t)) * (1 - (l + 2 * t) + 4 * c))
              = 2 * μ * ((1 - l) * (1 - l + 4 * c)) - 8 * c * c + 8 * (c * t * e) := by grind
          rw [q]
          clear q et ee
          grind
      obtain ⟨l', hl', s, hs, a1, a2, a3, a4⟩ := this
      have := push hμ hs e c (2 * c) l e0 (by grind) (by grind) (by grind) (by grind)
        (by grind) l0 (by rw [a4]; grind) (by
          rw [a1, a2, a3]
          have := Rat.mul_le_mul_of_nonneg_right hl' (le hμ)
          grind)
      rwa [a4] at this

theorem second {μ c : Rat} (hμ : 0 < μ) (c0 : 0 < c) (c1 : c ≤ 1 / 8) :
    ∃ (N : Nat) (s : Numbers), N * (8 * c * c) ≤ (2 * μ + c) * (1 - 4 * c * c) + 8 * c * c ∧
      Schedule μ N s ∧ s.lam 0 = 2 * c ∧ s.c 0 = c ∧ s.d 0 = 2 * c ∧ s.V N = 6 * c := by
  have cc := Rat.mul_pos c0 c0
  have c2 := Rat.mul_le_mul_of_nonneg_left c1 (Rat.le_of_lt c0)
  obtain ⟨N, h1, h2⟩ := exists_ceil (a := 8 * c * c) (b := (2 * μ + c) * (1 - 4 * c * c))
    (by grind) (Rat.mul_nonneg (by grind) (by grind))
  obtain ⟨s, hs⟩ := phase2 hμ c0 N (2 * c) (by grind) (by grind) (by grind)
  exact ⟨N, s, h2, hs⟩

theorem phase1 {μ : Rat} (hμ : 0 < μ) {N : Nat} {s : Numbers} (hs : Schedule μ N s)
    (a1 : s.lam 0 = 2 * (1 / 20)) (a2 : s.c 0 = 1 / 20) (a3 : s.d 0 = 2 * (1 / 20))
    (a4 : s.V N = 6 * (1 / 20)) (n : Nat) : ∀ c r : Rat, 0 < c → r * c = 1 → 20 ≤ r →
    26 * μ * (r - 20) ≤ n * 5 →
    ∃ s, Schedule μ (N + n) s ∧ s.lam 0 = 2 * c ∧ s.c 0 = c ∧ s.d 0 = 2 * c ∧
      s.V (N + n) = 6 * (1 / 20) := by
  have le := @Rat.le_of_lt
  induction n with
  | zero =>
    intro c r c0 e r0 h
    simp only [Rat.natCast_ofNat] at h
    have : r ≤ 20 := le_of_mul hμ (by grind)
    have : r = 20 := by grind
    have : c = 1 / 20 := by grind
    subst this
    exact ⟨s, hs, a1, a2, a3, a4⟩
  | succ n ih =>
    intro c r c0 e r0 h
    have hN : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le _
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at h
    obtain ⟨i, i0, ei⟩ := exists_inv hμ
    have : ∃ r', 20 ≤ r' ∧ r' ≤ r ∧ 26 * μ * (r - r') ≤ 5 ∧ 26 * μ * (r' - 20) ≤ n * 5 := by
      by_cases hc : r - 5 / 26 * i ≤ 20
      · have := Rat.mul_le_mul_of_nonneg_left hc (le hμ)
        exact ⟨20, by grind, r0, by grind, by grind⟩
      · exact ⟨r - 5 / 26 * i, by grind, by grind, by grind, by grind⟩
    clear ei
    obtain ⟨r', b1, b2, b3, b4⟩ := this
    obtain ⟨c', c0', e'⟩ := exists_inv (show 0 < r' by grind)
    obtain ⟨s', hs', f1, f2, f3, f4⟩ := ih c' r' c0' e' b1 b4
    have cc := le (Rat.mul_pos c0 c0')
    have g1 := Rat.mul_le_mul_of_nonneg_right b2 cc
    have g2 := Rat.mul_le_mul_of_nonneg_right b3 cc
    have g3 := Rat.mul_le_mul_of_nonneg_right r0 (le c0)
    have k1 : r' * (c * c') = c := by grind
    have k2 : r * (c * c') = c' := by grind
    have k3 : 26 * μ * (r - r') * (c * c') = 26 * (μ * c' - μ * c) := by grind
    rw [k1, k2] at g1
    rw [k3] at g2
    rw [e] at g3
    clear k1 k2 k3 e e'
    have c2 := Rat.mul_pos c0 c0
    have := push hμ hs' (10 / 13 * c) c (2 * c) (2 * c) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by rw [f4]; grind) (by rw [f1, f2, f3]; grind)
    rwa [f4] at this

end HeavyQueries
