import HyperbolicNonsofic.Hyperbolicity.SlimTriangles

/-!
# Guessing geodesics

To show that a graph is hyperbolic, one need not know its geodesics. It is enough to guess a path between each two
vertices in such a way that the guesses form slim triangles. The true geodesics are then forced to stay close to the
guesses, so their triangles are slim too. This lemma is due to Masur and Schleimer, and to Bowditch.
-/

namespace HyperbolicNonsofic

variable {V : Type} {G : SimpleGraph V} {L : V → V → Set V} {h : ℕ} {x y : V} {c : ℕ → V}

/-- One can get from `x` to `y` inside `L x y` in steps of length at most `h`. These sets are small when `x` and `y` are
neighbours, and they form slim triangles. -/
structure IsGuess (G : SimpleGraph V) (L : V → V → Set V) (h : ℕ) : Prop where
  start_mem : ∀ x y, x ∈ L x y
  joins : ∀ x y, Relation.ReflTransGen (fun a b => b ∈ L x y ∧ G.dist a b ≤ h) x y
  small : ∀ x y, G.dist x y ≤ 1 → ∀ v ∈ L x y, G.dist v x ≤ h
  slim : Slim G L h

/-- The guess between `c i` and `c j` stays within `R` of the part of `c` between them. -/
def StaysNear (G : SimpleGraph V) (L : V → V → Set V) (c : ℕ → V) (i j R : ℕ) : Prop :=
  ∀ v ∈ L (c i) (c j), ∃ t, i ≤ t ∧ t ≤ j ∧ G.dist v (c t) ≤ R

namespace IsGuess

variable (guess : IsGuess G L h) (hG : G.Connected)
include guess hG

/-- By repeated halving, a guess strays from a geodesic by at most a multiple of the logarithm of its length. -/
theorem staysNear_log (hc : IsGraphGeodesic G x y c) (k : ℕ) {i j : ℕ} (hij : i ≤ j) (short : j - i ≤ 2 ^ k) :
    StaysNear G L c i j (k * h + h) := by
  induction k generalizing i j with
  | zero =>
    have := guess.small (c i) (c j) (by rw [hc.dist_eq i j hij]; omega)
    exact fun v hv => ⟨i, le_rfl, hij, by simpa using this v hv⟩
  | succ k ih =>
    intro v hv
    obtain ⟨w, hw, near⟩ := guess.slim _ _ (c ((i + j) / 2)) v hv
    obtain hw | hw := hw
    all_goals
      obtain ⟨t, _, _, _⟩ := ih (by omega) (by omega) w hw
      exact ⟨t, by omega, by omega, (hG.dist_triangle (v := w)).trans (by rw [Nat.succ_mul]; omega)⟩

/-- The logarithmic bound improves itself to a constant one. To bound the distance from `v` to the geodesic, cut out a
piece of constant length around a point that is fairly close to `v`. The guesses for the two remaining pieces are too
far from `v` to matter. -/
theorem staysNear (hc : IsGraphGeodesic G x y c) {k R : ℕ} (hR : R = k * h + 3 * h)
    (hk : 2 * (2 * R + 3 * h + 1) ≤ 2 ^ k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.dist x y) : StaysNear G L c i j R := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j with | _ n ih
  replace ih (a b) (h : a ≤ b ∧ b ≤ j ∧ b - a < j - i) := ih (b - a) (by omega) h.1 (by omega) rfl
  intro v hv
  have of_short {a b w} (hw : w ∈ L (c a) (c b)) (_ : G.dist v w ≤ 2 * h ∧ i ≤ a ∧ a ≤ b ∧ b ≤ j ∧ b - a ≤ 2 ^ k) :
      ∃ t, i ≤ t ∧ t ≤ j ∧ G.dist v (c t) ≤ R := by
    obtain ⟨t, _, _, _⟩ := guess.staysNear_log hG hc k (by omega) (by omega) w hw
    exact ⟨t, by omega, by omega, (hG.dist_triangle (v := w)).trans (by omega)⟩
  by_cases short : j - i ≤ 2 ^ k
  · exact of_short hv ⟨by simp, le_rfl, hij, le_rfl, short⟩
  obtain ⟨t, _, _, _⟩ : ∃ t, i ≤ t ∧ t ≤ j ∧ G.dist v (c t) ≤ R + h := by
    obtain ⟨w, hw | hw, _⟩ := guess.slim _ _ (c (i + 1)) v hv
    all_goals
      obtain ⟨t, _, _, _⟩ := ih _ _ (by omega) w hw
      exact ⟨t, by omega, by omega, (hG.dist_triangle (v := w)).trans (by omega)⟩
  -- A guess for a shorter piece that comes near `v` must belong to a piece that comes near `t`.
  have reaches {a b w} (hw : w ∈ L (c a) (c b)) (hab : G.dist v w ≤ 2 * h ∧ a ≤ b ∧ b ≤ j ∧ b - a < j - i) :
      t ≤ b + (2 * R + 3 * h) ∧ a ≤ t + (2 * R + 3 * h) := by
    obtain ⟨s, _, _, _⟩ := ih a b hab.2 w hw
    have := hG.dist_triangle (u := v) (v := w) (w := c s)
    have := triangle_inequalities hG (c s) v (c t)
    obtain le | le := le_total s t <;> have := hc.dist_eq _ _ le <;> omega
  obtain ⟨u, hu | hu, _⟩ := guess.slim _ _ (c (max i (t - (2 * R + 3 * h + 1)))) v hv
  · have := reaches hu (by omega)
    exact of_short hu (by omega)
  obtain ⟨w, hw, _⟩ := guess.slim _ _ (c (min j (t + (2 * R + 3 * h + 1)))) u hu
  have := hG.dist_triangle (u := v) (v := u) (w := w)
  obtain hw | hw := hw
  · exact of_short hw (by omega)
  · have := reaches hw (by omega)
    exact of_short hw (by omega)

/-- If a guess stays near a geodesic, then the geodesic stays near the guess, which cannot jump past any part of it. -/
theorem geodesic_near (hc : IsGraphGeodesic G x y c) {R : ℕ} (near : ∀ v ∈ L x y, ∃ t, G.dist v (c t) ≤ R) (t : ℕ) :
    ∃ v ∈ L x y, G.dist v (c t) ≤ 3 * R + h := by
  by_contra! far
  have behind {v} (hv : Relation.ReflTransGen (fun a b => b ∈ L x y ∧ G.dist a b ≤ h) x v) :
      v ∈ L x y ∧ ∃ s ≤ t, G.dist v (c s) ≤ R := by
    induction hv with
    | refl => exact ⟨guess.start_mem x y, 0, t.zero_le, by simp [hc.start]⟩
    | @tail a b _ step ih =>
      obtain ⟨ha, s, hs, _⟩ := ih
      obtain ⟨s', hs'⟩ := near b step.1
      refine ⟨step.1, s', not_lt.1 fun ahead => ?_, hs'⟩
      have := hc.dist_eq s t hs
      have := hc.dist_eq s s' (by omega)
      have := far a ha
      have := hG.dist_triangle (u := a) (v := c s) (w := c t)
      have := hG.dist_triangle (u := a) (v := b) (w := c s')
      have := triangle_inequalities hG (c s) a (c s')
      omega
  obtain ⟨hy, s, _, close⟩ := behind (guess.joins x y)
  have := far y hy
  rw [G.dist_comm, hc.dist_finish] at this close
  omega

/-- Guesses and geodesics are a bounded distance apart. -/
theorem exists_bound : ∃ R, ∀ {x y c}, IsGraphGeodesic G x y c →
    (∀ v ∈ L x y, ∃ t, G.dist v (c t) ≤ R) ∧ ∀ t, ∃ v ∈ L x y, G.dist v (c t) ≤ 3 * R + h := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * (2 * (k * h + 3 * h) + 3 * h + 1) ≤ 2 ^ k := by
    have large := (18 * h + 2).lt_two_pow_self.le
    refine ⟨(18 * h + 2) + (18 * h + 2), ?_⟩
    rw [pow_add]
    exact le_trans (by nlinarith [h.zero_le, (h * h).zero_le]) (Nat.mul_le_mul large large)
  refine ⟨k * h + 3 * h, fun {x y c} hc => ?_⟩
  have whole := guess.staysNear hG hc rfl hk (Nat.zero_le _) le_rfl
  rw [StaysNear, hc.start, hc.finish _ le_rfl] at whole
  have near (v) (hv : v ∈ L x y) := (whole v hv).imp fun _ h => h.2.2
  exact ⟨near, guess.geodesic_near hG hc near⟩

/-- **A graph in which geodesics can be guessed is hyperbolic.** -/
theorem isHyperbolic : IsHyperbolic G := by
  obtain ⟨R, bound⟩ := guess.exists_bound hG
  choose c hc using exists_isGraphGeodesic hG
  refine isHyperbolic_of_slim hG hc (δ := (3 * R + h) + (h + R)) ?_
  rintro x y z _ ⟨t, rfl⟩
  obtain ⟨u, hu, to_guess⟩ := (bound (hc x y)).2 t
  obtain ⟨v, hv, across⟩ := guess.slim x y z u hu
  obtain ⟨w, hw, to_geodesic⟩ : ∃ w ∈ Set.range (c x z) ∪ Set.range (c z y), G.dist v w ≤ R := by
    obtain hv | hv := hv <;> obtain ⟨s, hs⟩ := (bound (hc _ _)).1 v hv
    exacts [⟨_, .inl ⟨s, rfl⟩, hs⟩, ⟨_, .inr ⟨s, rfl⟩, hs⟩]
  rw [G.dist_comm] at to_guess
  exact ⟨w, hw, hG.dist_triangle.trans (add_le_add to_guess (hG.dist_triangle.trans (add_le_add across to_geodesic)))⟩

end IsGuess

end HyperbolicNonsofic
