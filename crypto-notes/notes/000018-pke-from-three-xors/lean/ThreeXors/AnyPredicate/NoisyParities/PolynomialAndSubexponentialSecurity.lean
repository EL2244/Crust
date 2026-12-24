import ThreeXors.AnyPredicate.NoisyParities.ConclusionAtOneLength
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PolynomialAndSubexponentialHardness

/-! # Polynomial and subexponential security

The conclusion at one length gives the conclusions under polynomial and subexponential hardness (`fromSrc`).
Pseudorandom noisy parities also make the hint problem hard, so they suffice on their own, while a noisy generator with
any predicate suffices together with a hard hint problem (`rows`).

This belongs to step 8 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.WeakPrfs.Lin Filter

/-- At every large key length 2^u there is a noisy local generator with advantage 1/(eu), against the sizes that L
allows. The circuit for its hypergraph has size 2^(cu). -/
def SrcL {k : ℕ} (P : V k → F2) (a b d c e : ℕ) (L : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → Src P a b u (u + u / d) (2 ^ j) (2 ^ (c * u)) (1 / ((e * u : ℕ) : ℝ))

/-- Noisy local generators and a hard hint problem give A in the polynomial case and X in the subexponential case. -/
def FromSrc (A X : Prop) : Prop :=
  ∀ k d b, 0 < d → ∃ e, 0 < e ∧ ∀ (P : V k → F2) a c, 2 * a ≤ b → ThreeXors.InBothCasesWithHint A X (SrcL P a b d c e)

/-- At every large key length 2^u, noisy parities on a uniform hypergraph are pseudorandom with advantage 1/u², against
the sizes that L allows. -/
def UniL (k a b d : ℕ) (L : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → Uni (xr k) a b u (V (u + u / d)) (2 ^ j) (1 / (u : ℝ) ^ 2)

theorem one_div_natCast_antitone {x y : ℕ} (pos : 0 < x) (le : x ≤ y) : (1 : ℝ) / (y : ℝ) ≤ 1 / (x : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast pos) (Nat.cast_le.2 le)

/-- Take the level β = jm in the polynomial case, and β = 2^(m/s) for a large enough s in the subexponential case. -/
theorem fromSrc {κ : Type} {Concl : κ → ℕ → ℕ → Prop} {A X : Prop} (Co : Core Concl)
    (of_pol : ∀ c, (∀ j, ∃ N, ∀ m ≥ N, Concl c m (j * m)) → A)
    (of_sub : ∀ c s N, 0 < s → (∀ m ≥ N, Concl c m (2 ^ (m / s))) → X) :
    FromSrc A X := fun k d b hd => by
  obtain ⟨e, he, Co⟩ := Co k d b hd
  refine ⟨e, he, fun P a c₀ ha => ?_⟩
  obtain ⟨C, Y, c, f, m₀, hY, core⟩ := Co c₀
  replace core := core P a ha
  have gap {m z : ℕ} (p : 0 < m) (lo : m ≤ z) := one_div_natCast_antitone (Nat.mul_pos he p) (Nat.mul_le_mul_left e lo)
  refine ⟨fun T H => ?_, fun r r' hr hr' T ⟨N', H⟩ => ?_⟩
  -- The polynomial case. The level jm needs both assumptions against size 2^(qm).
  · refine of_pol c fun j => ?_
    obtain ⟨q, hq⟩ : ∃ q, q = f * (j + 1) := ⟨_, rfl⟩
    obtain ⟨N, T⟩ := T q
    obtain ⟨N', H⟩ := H q
    have ev : ∀ᶠ m : ℕ in atTop, q * m ≤ 2 ^ (m / e) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos he) one_pos
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨m₀ + m₁ + N + N' + j + 1, fun m hm => ?_⟩
    have W : f * (j * m + m) = q * m := by rw [hq]; ring
    refine core m (by omega) _ (W ▸ ev m (by omega)) (fun z lo hi => ?_) fun z lo => ?_
    · rw [W]
      exact (T z (by omega) _ (Nat.mul_le_mul_left q lo)).mono le_rfl le_rfl (gap (by omega) lo)
    · have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
      rw [W]
      exact HintHardAt.mono (L := q * (Y * z)) (fun g => H _ (by omega) (ThreeXors.Bridge.hintSolved g))
        (Nat.mul_le_mul_left _ (by omega))
  -- The subexponential case. With s twice as large as needed, even the square of the level is within the assumptions.
  · obtain ⟨N, T⟩ := T
    obtain ⟨s, hs⟩ : ∃ s, s = 2 * (r + r' + e) := ⟨_, rfl⟩
    have spos : 0 < s := by omega
    have ev : ∀ᶠ m : ℕ in atTop, f * (m + 1) ≤ 2 ^ (m / s) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos spos) one_pos
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine of_sub c s (m₀ + m₁ + N + N' + 1) spos fun m hm => ?_
    have ev := ev m (by omega)
    have B := Nat.two_pow_pos (m / s)
    have two {ρ x : ℕ} (pos : 0 < ρ) (le : 2 * ρ ≤ s) (hx : m ≤ x) : 2 ^ (m / s) * 2 ^ (m / s) ≤ 2 ^ (x / ρ) := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right two_pos
        ((Nat.le_div_iff_mul_le pos).2 (le_trans ?_ ((Nat.div_mul_le_self m s).trans hx)))
      rw [← two_mul, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ le
    have main : f * (2 ^ (m / s) + m) ≤ 2 ^ (m / s) * 2 ^ (m / s) := by
      refine le_trans ?_ (Nat.mul_le_mul_right _ ev)
      generalize 2 ^ (m / s) = B' at *
      rw [mul_assoc, add_mul, one_mul, add_comm]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ B) _)
    refine core m (by omega) _ (main.trans (two he (by omega) le_rfl)) (fun z lo hi => ?_) fun z lo => ?_
    · exact (T z (by omega) _ (main.trans (two hr (by omega) lo))).mono le_rfl le_rfl (gap (by omega) lo)
    · have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
      exact HintHardAt.mono (L := 2 ^ (Y * z / r')) (fun g => H _ (by omega) (ThreeXors.Bridge.hintSolved g))
        (main.trans (two hr' (by omega) (lo.trans zY)))

theorem SrcL.mono {k : ℕ} {P : V k → F2} {a b d c e e' : ℕ} {L : ℕ → ℕ → Prop} (he : 0 < e) (le : e ≤ e') :
    SrcL P a b d c e' L → SrcL P a b d c e L :=
  fun ⟨N, H⟩ => ⟨N + 1, fun u hu j hj => (H u (by omega) j hj).mono le_rfl le_rfl
    (one_div_natCast_antitone (Nat.mul_pos he (by omega)) (Nat.mul_le_mul_right u le))⟩

/-- Two conclusions hold together, once the advantage is small enough for both. -/
theorem FromSrc.and {A X A' X' : Prop} (p : FromSrc A X) (p' : FromSrc A' X') :
    FromSrc (A ∧ A') (X ∧ X') := fun k d b hd =>
  let ⟨e, he, h⟩ := p k d b hd
  let ⟨e', he', h'⟩ := p' k d b hd
  ⟨e + e', by omega, fun P a c ha =>
    ⟨fun T H =>
      ⟨(h P a c ha).1 (fun j => (T j).mono he (by omega)) H, (h' P a c ha).1 (fun j => (T j).mono he' (by omega)) H⟩,
     fun s r hs hr T H =>
      ⟨(h P a c ha).2 s r hs hr (T.mono he (by omega)) H, (h' P a c ha).2 s r hs hr (T.mono he' (by omega)) H⟩⟩⟩

theorem FromSrc.imp {A X A' X' : Prop} (p : FromSrc A X) (α : A → A') (ξ : X → X') : FromSrc A' X' := fun k d b hd =>
  let ⟨e, he, h⟩ := p k d b hd
  ⟨e, he, fun P a c ha => ⟨fun T H => α ((h P a c ha).1 T H), fun s r hs hr T H => ξ ((h P a c ha).2 s r hs hr T H)⟩⟩

/-- Noisy parities make the hint problem hard, in both the polynomial and the subexponential case. -/
theorem hint_hard_of_noisy_parities (H : ParitiesMakeHintHard) {k d a b : ℕ} (hd : 0 < d) (ha : 2 * a ≤ b) :
    ((∀ j, UniL k a b d (ThreeXors.polynomialSize j)) → ThreeXors.HintHardPolynomially) ∧
    ∀ s, 0 < s → UniL k a b d (ThreeXors.subexponentialSize s) →
      ∃ r, 0 < r ∧ ThreeXors.HintHardSubexponentially r := by
  obtain ⟨F, z₀, F0, H⟩ := H k d b hd
  refine ⟨fun T j => ?_, fun s s0 T => ?_⟩
  -- The polynomial case. For 2^y hidden bits, use the key lengths from 2^z on, where z = y/F.
  · obtain ⟨N, T⟩ := T (F * ((j + 1) * (2 * F)))
    have ev : ∀ᶠ z : ℕ in atTop, F * ((j + 1) * (2 * F)) * z ≤ 2 ^ z := by growth
    obtain ⟨N₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨(N + N₁ + z₀ + 1) * F, fun y hy => ?_⟩
    have z1 : N + N₁ + z₀ + 1 ≤ y / F := (Nat.le_div_iff_mul_le F0).2 hy
    have hi := LongLabels.div_hi F0 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hy)
    have lo : F * (y / F) ≤ y := Nat.mul_div_le _ _
    generalize y / F = z at *
    have a' : F * (j * y + y) ≤ F * ((j + 1) * (2 * F)) * z := by
      rw [mul_assoc, mul_assoc, ← add_one_mul]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)
    exact H a z y _ ha (by omega) lo (a'.trans (ev z (by omega))) fun u hu =>
      T u (by omega) _ (a'.trans (Nat.mul_le_mul_left _ hu))
  -- The subexponential case takes the same z, and gives hardness for size 2^(2^(z/(2s))).
  · obtain ⟨N, T⟩ := T
    obtain ⟨N₁, ev⟩ := LongLabels.grow F (2 * F) s s0
    refine ⟨F * s * 2, by positivity, (N + N₁ + z₀ + 1) * F, fun y hy => ?_⟩
    have z1 : N + N₁ + z₀ + 1 ≤ y / F := (Nat.le_div_iff_mul_le F0).2 hy
    have hi := LongLabels.div_hi F0 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hy)
    have lo : F * (y / F) ≤ y := Nat.mul_div_le _ _
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    generalize y / F = z at *
    have a' : F * (2 ^ (z / s / 2) + y) ≤ 2 ^ (z / s) := le_trans (Nat.mul_le_mul_left F (by omega)) (ev z (by omega))
    exact H a z y _ ha (by omega) lo (a'.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _))) fun u hu =>
      T u (by omega) _ (a'.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right hu)))

/-- In both cases, the assumption on noisy parities gives advantage 1/u² at a slightly smaller stretch. -/
theorem small_advantage_of_noisy_parities (I : ParityAssumptionTranslates) (Sh : FewerParitiesLowerAdvantage)
    {k d a b : ℕ} (hd : 0 < d) :
    ((∀ j, ParitiesPseudorandom k d a (b + 1) (ThreeXors.polynomialSize j)) →
      ∀ j, UniL k a b (d + 1) (ThreeXors.polynomialSize j)) ∧
    ∀ s, 0 < s → ParitiesPseudorandom k d a (b + 1) (ThreeXors.subexponentialSize s) →
      UniL k a b (d + 1) (ThreeXors.subexponentialSize (2 * s)) := by
  obtain ⟨C, Sh⟩ := Sh
  obtain ⟨N, Sh⟩ := Sh k d hd
  refine ⟨fun T q => ?_, fun s hs T => ?_⟩
  · obtain ⟨N', T⟩ := I k d a b _ (T (q + C))
    refine ⟨N + N', fun u hu j hj => Sh u (by omega) a b j (T u (by omega) _ ?_)⟩
    have hj' : j ≤ q * u := hj
    show j + C * u ≤ (q + C) * u
    rw [Nat.add_mul]; omega
  · obtain ⟨N', T⟩ := I k d a b _ T
    obtain ⟨N₁, h⟩ := AnyPredicate.subexponential_absorbs_polynomial C s hs
    exact ⟨N + N' + N₁, fun u hu j hj => Sh u (by omega) a b j (T u (by omega) _ (h u (by omega) j hj))⟩

/-- Noisy parities with advantage 1/u² are noisy local generators with advantage 1/(eu), for every e > 0. -/
theorem UniL.src {k a b d e : ℕ} {L : ℕ → ℕ → Prop} (he : 0 < e) : UniL k a b d L → SrcL (xr k) a b d 0 e L :=
  fun ⟨N, H⟩ =>
  ⟨N + e, fun u hu j hj => ((H u (by omega) j hj).mono le_rfl (by
    have := one_div_natCast_antitone (Nat.mul_pos he (show 0 < u by omega))
      (Nat.mul_le_mul_right u (show e ≤ u by omega))
    rwa [Nat.cast_mul u u, ← sq] at this)).src⟩

/-- What follows from noisy generators and a hard hint problem follows from each of the two assumptions in
`FromNoisyGenerators`, since noisy parities give both. -/
theorem rows (I : ParityAssumptionTranslates) (Wi : GeneratorAssumptionTranslates) (Sh : FewerParitiesLowerAdvantage)
    (H : ParitiesMakeHintHard) {A X : Prop} (p : FromSrc A X) : FromNoisyGenerators A X := by
  refine ⟨fun k d a b hd hb => ?_, fun k d b hd => ?_⟩
  -- Noisy parities: lower the advantage, and use them both as the generator and for the hint problem.
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨e, he, p⟩ := p k (d + 1) b (by omega)
    obtain ⟨p1, p2⟩ := p (xr k) a 0 (by omega)
    obtain ⟨s1, s2⟩ := small_advantage_of_noisy_parities I Sh (k := k) (a := a) (b := b) hd
    obtain ⟨h1, h2⟩ := hint_hard_of_noisy_parities H (k := k) (d := d + 1) (a := a) (b := b) (by omega) (by omega)
    refine ⟨fun T => p1 (fun j => (s1 T j).src he) (h1 (s1 T)), fun s hs T => ?_⟩
    obtain ⟨r, hr, h⟩ := h2 (2 * s) (by omega) (s2 s hs T)
    exact p2 (2 * s) r (by omega) hr ((s2 s hs T).src he) h
  -- A noisy generator only has to be translated.
  · obtain ⟨e, he, p⟩ := p k d (b - 1) hd
    refine ⟨e, he, fun P a c hb => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨p1, p2⟩ := p P a (c + 6) (by omega)
    exact ⟨fun T => p1 fun j => Wi k d a b c e P _ hd (T j), fun s r hs hr T => p2 s r hs hr (Wi k d a b c e P _ hd T)⟩

end NoisyParity
