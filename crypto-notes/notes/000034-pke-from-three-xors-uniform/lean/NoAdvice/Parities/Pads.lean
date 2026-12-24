import NoAdvice.Parities.Round
import NoAdvice.Pads.Tree
import ThreeXors.AnyPredicate.NoisyParities.ParametersForPads

/-! # Pads from a noisy local generator

We take the constants of Three XORs. The tree has n = 2^(Ej) z coordinates, so Ej rounds lead from addresses of length
about z to addresses of length n. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Filter
open Pke.Halving.GameStep (Pl)

/-- The delegation for one round, from addresses of 32 · 2^s y bits to addresses of half that length. -/
theorem NoisyGenerator.delegates {α : Type} [HasInput α] {e : α → Unif.Tree} {k d b r x s κ T τ l : ℕ} {P : V k → F2}
    {z y f z' top : α → ℕ} (gen : NoisyGenerator e P r b d z fun a => 1 / (2 * (2 ^ κ * top a) : ℕ))
    (lookups : GivesLookups k d b x) (noise : 2 * r ≤ b) (hκ : κ = x * (s + 5 + 1)) (T_pos : 0 < T)
    (digest : (κ + 2) * τ ≤ 2 ^ s) (hz : LogSize e z) (hy : LogSize e y) (hf : LogSize e f) (hz' : LogSize e z')
    (small : Negligible e fun a => 1 / 2 ^ 2 ^ z a)
    (merges : Merges e (Fin (2 ^ κ)) (Fin T) (fun a => 2 * y a) (fun a => 2 * y a) (fun a => 2 * y a * τ)
      (fun a => Fin (2 ^ (2 * y a / 2 ^ l))) fun a => Fin (2 ^ (2 * y a / 2 ^ l)))
    (range : ∀ a, f a + z a ≤ y a ∧ z' a + z a + 2 ≤ top a ∧ 2 * ((κ + 4) * 2 ^ κ * (2 * y a / 2 ^ l)) ≤ z a ∧
      2 * (κ + 1 + (κ + 2) * 2 ^ κ * (κ + 2) + 2 * 2 ^ κ * (T + 3)) ≤ z a) :
    Delegates e (Pl (κ + 2) T) (fun a => 32 * (2 ^ s * y a)) (fun a => 16 * (2 ^ s * y a)) f (fun a => z a + z a)
      (fun a => 2 ^ κ * top a + (z a + z a)) fun a => z' a + 1 := by
  have : x ≤ κ := hκ ▸ Nat.le_mul_of_pos_right _ (by omega)
  have longer (a) : y a ≤ 2 ^ s * y a := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)
  have terms (a) : 2 ^ κ * (z' a + 1 + z a + 1) ≤ 2 ^ κ * top a := Nat.mul_le_mul_left _ (by have := range a; omega)
  have hN (c) := (hy.const_mul (2 ^ s)).const_mul c
  refine (lookups (l := s + 5) noise (congrArg _ hκ) (hN 32) hy (hz'.add (.const 1)) hz
    (fun a => ⟨by have := range a; omega, by have := longer a; omega, le_of_eq (by ring)⟩) small
    (gen.mono (fun a => by have := range a; omega)
      fun a => one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 (Nat.mul_le_mul_left 2 (terms a))))).delegates
    (merges.decomposes (Q := κ + 1) (A := z) (Nat.two_pow_pos κ) T_pos (Nat.pow_lt_pow_right one_lt_two κ.lt_succ_self)
      (hy.const_mul 2) ((hy.const_mul 2).mul_const τ) hy hf (fun a => ?_) fun a => ?_)
    (hN 32) (hN 16) hy hf hz fun a => ?_
  all_goals obtain ⟨_, _, _, _⟩ := range a
  · exact ⟨(pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)), by omega⟩
  · generalize 2 * y a / 2 ^ l = q at *
    calc _ = (κ + 4) * 2 ^ κ * q + (κ + 1 + (κ + 2) * 2 ^ κ * (κ + 2) + 2 * 2 ^ κ * (T + 3)) := by ring
      _ ≤ _ := by omega
  · have : (κ + 1 + 1) * (2 * y a * τ) ≤ 2 * (2 ^ s * y a) :=
      le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (y a) digest))
    have := longer a
    have := terms a
    omega

/-- The constants. There are 2^κ lookups in a product, T blocks for each digest, fewer than 2^Q blocks in all the rounds
together, and g players on a floor. -/
private theorem exists_constants (x E j₀ : ℕ) :
    ∃ j g s κ T τ l Q : ℕ, 0 < T ∧ GivesMerges (2 ^ κ) T τ l ∧ κ = x * (s + 5 + 1) ∧ j₀ ≤ j ∧ 2 ≤ g ∧ g ^ g = 2 ^ j ∧
      1 + (2 * E + 4) * j * ((κ + 2) * T + 1) < 2 ^ Q ∧ 512 * (Q + 1) ^ 3 ≤ g ∧ g ≤ j ∧ (κ + 2) * τ ≤ 2 ^ s ∧
      2 ^ κ + 32 * 2 ^ s + 2 ≤ 2 ^ j ∧ 3 * ((2 * E + 4) * j) + 4 ≤ 2 ^ j ∧
      4 * 2 ^ ((2 * E + 4) * j) * ((κ + 3) * 2 ^ κ) ≤ 2 ^ l := by
  have first (E R : ℕ) : ∀ᶠ w : ℕ in atTop, (E + 2) * ((22 * w + (x + 2)) * R) + 5 ≤ 2 ^ w := by growth
  have second : ∀ᶠ w : ℕ in atTop, 46 * w + 3 ≤ 2 ^ w := by growth
  obtain ⟨w, ⟨T, τ, T_pos, hT, hτ, merges⟩, c₁, c₂, c₃⟩ :=
    (eventually_merges.and ((first (2 * E + 4) (2 ^ (x + 2))).and (second.and (eventually_ge_atTop (j₀ + 5))))).exists
  obtain ⟨le, players, windows, gj, rest⟩ :=
    NoisyParity.co_nums c₁ c₂ ((Nat.le_add_left ..).trans c₃) hT hτ rfl rfl rfl rfl
  have large : j₀ + 2 ≤ 2 ^ (22 * w + (x + 2)) := le_trans (by clear * - c₃; omega) Nat.lt_two_pow_self.le
  exact ⟨_, _, _, _, T, τ, _, _, T_pos, merges _ (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos le), rfl,
    ((Nat.le_add_right ..).trans large).trans gj, (Nat.le_add_left ..).trans large, (pow_mul ..).symm, players,
    windows, gj, rest⟩

/-- **A noisy local generator gives pads** (Proposition 11.2(a), the part on pads). -/
theorem generator_gives_pads (k b : ℕ) {d E : ℕ} (hd : 0 < d) (hE : 0 < E) (j₀ : ℕ) :
    ∃ j ≥ j₀, ∃ g, 2 ≤ g ∧ g ^ g ≤ 2 ^ j ∧ ∃ F z₀, 0 < F ∧
      ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {P : V k → F2} {r : ℕ} {z : α → ℕ},
        2 * r ≤ b → LogSize e z → (∀ a, z₀ ≤ z a) → Negligible e (fun a => 1 / 2 ^ 2 ^ z a) →
        NoisyGenerator e P r b d z (fun a => 1 / (F * z a : ℕ)) →
        NodesHavePads e (fun a => 2 ^ (E * j) * z a) g fun a => 2 ^ j * z a := by
  obtain ⟨x, -, lookups⟩ := exists_givesLookups k b hd
  obtain ⟨j, g, s, κ, T, τ, l, Q, T_pos, merges, hκ, large, two, hg, players, windows, gj, digest, cost, steps, few⟩ :=
    exists_constants x E j₀
  have rounds_le : E * j ≤ (2 * E + 4) * j := Nat.mul_le_mul_right _ (by omega)
  have chunk : 2 ^ j ≤ 2 ^ (E * j) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hE)
  have square : 16 * (2 ^ (E * j) * 2 ^ (E * j)) ≤ 2 ^ ((2 * E + 4) * j) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (show 4 ≤ 4 * j by omega))).trans_eq (by ring)
  refine ⟨j, large, g, two, hg.le, ?_⟩
  generalize E * j = I at *
  obtain ⟨f₀, p, h, C, merges⟩ := merges
  obtain ⟨L, _, _, _, card, rounds⟩ := exists_rounds (Pl (κ + 2) T) I
  obtain ⟨teams⟩ := Teams.nonempty (L := L) (Q := Q) (lt_of_le_of_lt (by
    simp only [card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ rounds_le) 1) players)
  refine ⟨2 * (2 ^ κ * (3 * 2 ^ I)),
    f₀ + teams.terms + Fintype.card L + 2 * (κ + 1 + (κ + 2) * 2 ^ κ * (κ + 2) + 2 * 2 ^ κ * (T + 3)),
    by positivity, fun {α _ e P r z} noise hz long small gen => ?_⟩
  have more (i v : ℕ) : v ≤ 2 ^ i * v := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
  -- The tilings are drawn and checked, for all widths up to M.
  obtain ⟨M, hM, eq⟩ : ∃ M : α → ℕ, LogSize e M ∧ ∀ a, M a = 2 * (2 ^ I * (3 * (2 ^ I * z a))) * C :=
    ⟨_, ((((hz.const_mul _).const_mul 3).const_mul _).const_mul 2).mul_const C, fun _ => rfl⟩
  have := hM.ptime
  refine NodesHavePads.choosing (fun a (i : Fin (p + 1) × {W : Fin (M a + 1) // 0 < W.val})
    (ω : Fin (128 * h * i.2.1) × Fin i.1 → Fin i.2.1) => IsTiling h ω) two (small.double_exponent fun a => more j (z a))
    (by ptime) (by ptime) (pdec_isTiling (p := p) (by ptime) (fun q => Nat.le_of_lt_succ q.1.2.1.2)
      ((hM.pull _ (ptree_ext.pull _ ptree_ext)).of_le (by ptime) fun q => Nat.le_of_lt_succ q.1.2.2.1.2)
      (by ptime) .var) fun {α' _ e' φ} hφ tilings => ?_
  -- It remains to build a generator in two parts, with blocks of f bits and the error rate 2^-z'.
  refine HasTwoParts.nodesHavePads (c := 2 ^ κ + 32 * 2 ^ s) ?_ teams ((hz.const_mul _).pull φ hφ.code) two
    (cost.trans hg.ge) (le_trans (by omega) (Nat.le_self_pow two_ne_zero g))
    ((Nat.pow_le_pow_right two_pos (by omega)).trans hg.ge) (fun a => le_trans (by have := long (φ a); omega) (more ..))
    ((small.double_exponent fun a => more j (z a)).pull φ hφ.code hφ.same)
  intro β _ e'' ψ hψ z' f hz' hf range
  have all := hψ.trans hφ
  have tilings : HasTilings e'' p h fun a => M (φ (ψ a)) := Chooses.pull tilings ψ hψ.code
  have hz := hz.pull _ all.code
  have hn := hz.const_mul (2 ^ I)
  have hf := (hn.add (.const 1)).of_le hf fun a => (range a).2.2
  have hz' := hf.of_le hz' fun a => (range a).2.1
  have hN := ((hf.add hz).const_mul (2 ^ s)).const_mul 16
  have room (a) : I * (z a + z a + 1) + 4 * z a ≤ 2 ^ j * z a :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left I (show _ ≤ 3 * z a by have := long a; omega)) _).trans
      (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (z a) (show 3 * I + 4 ≤ 2 ^ j by omega)))
  have weak : NoisyGenerator e'' P r b d (fun a => z (φ (ψ a)))
      fun a => 1 / (2 * (2 ^ κ * (z' a + 2 ^ j * z (φ (ψ a)))) : ℕ) := by
    intro _ _ _ χ hχ u hu le
    obtain ⟨W, place, hW, time, samples⟩ := gen (hχ.trans all) hu le
    refine ⟨W, place, hW, time, samples.mono fun c => ?_⟩
    dsimp only
    generalize χ c = a
    obtain ⟨_, _, (_ : f a ≤ 2 ^ I * z (φ (ψ a)) + 1)⟩ := range a
    refine one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.mul_pos two_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega))))
      (Nat.cast_le.2 ?_)
    simp only [mul_assoc]
    have := Nat.mul_le_mul_right (z (φ (ψ a))) chunk
    have := more I (z (φ (ψ a)))
    have := long (φ (ψ a))
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
  -- The I rounds do this. Each needs a table of lookups and a digest.
  refine ((rounds hN hf (hz.add hz) ((hz'.add (hz.const_mul (2 ^ j))).const_mul (2 ^ κ)) hz' (fun _ => le_rfl)
    fun t lt v hv le => ?_).shorter (hN.const_mul _) hn hf fun a =>
      Nat.mul_le_mul_left _ (by have := more s (f a + z (φ (ψ a))); omega)).mono (fun a => ?_) fun a => ?_
  · have hy := (hf.add hz).const_mul (2 ^ t)
    have bound (a) : 2 * (2 ^ t * (f a + z (φ (ψ a)))) ≤ 2 * (2 ^ I * (3 * (2 ^ I * z (φ (ψ a))))) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos lt.le) (by
        have : f a ≤ 2 ^ I * z (φ (ψ a)) + 1 := (range a).2.2
        have := more I (z (φ (ψ a)))
        have := long (φ (ψ a))
        omega))
    have := NoisyGenerator.delegates (e := e'') (P := P) (r := r) (b := b) (d := d) (z := fun a => z (φ (ψ a)))
      (top := fun a => z' a + 2 ^ j * z (φ (ψ a))) @weak lookups noise hκ T_pos digest hz hy hf hv
      (small.pull _ all.code all.same)
      (merges tilings (hy.const_mul 2) fun a => ⟨by have := long (φ (ψ a)); have := more t (f a + z (φ (ψ a))); omega,
        (Nat.mul_le_mul_right C (bound a)).trans (eq _).ge⟩)
      fun a => ⟨more .., by have := le a; have := room (φ (ψ a)); have := long (φ (ψ a)); omega, ?_,
        (Nat.le_add_left ..).trans (long _)⟩
    · convert this using 1 <;> exact funext fun a => by ring
    · refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos l)
      have quotient := (Nat.div_mul_le_self _ (2 ^ l)).trans (bound a)
      generalize 2 * (2 ^ t * (f a + z (φ (ψ a)))) / 2 ^ l = q at quotient ⊢
      generalize z (φ (ψ a)) = y at quotient ⊢
      calc _ = 2 * (κ + 4) * 2 ^ κ * (q * 2 ^ l) := by ring
        _ ≤ 2 * (κ + 4) * 2 ^ κ * (2 * (2 ^ I * (3 * (2 ^ I * y)))) := Nat.mul_le_mul_left _ quotient
        _ = 12 * (κ + 4) * (2 ^ κ * 2 ^ I * 2 ^ I * y) := by ring
        _ ≤ 64 * (κ + 3) * (2 ^ κ * 2 ^ I * 2 ^ I * y) := Nat.mul_le_mul_right _ (by omega)
        _ = y * (4 * (16 * (2 ^ I * 2 ^ I)) * ((κ + 3) * 2 ^ κ)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 square)).trans few)
  · have := room (φ (ψ a))
    have := more s (z' a + 2 ^ j * z (φ (ψ a)))
    dsimp only
    rw [add_mul (2 ^ κ), mul_assoc]
    omega
  · rw [← mul_assoc]
    exact Nat.mul_le_mul (le_add_left (by omega)) (Nat.add_le_add_left (more ..) _)

end NoAdvice
