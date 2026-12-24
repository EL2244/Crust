import WhiteBox.Lattice.Access

/-!
# The key gives away the LWE secret

The leaked addresses encode a fresh uniform vector `u`, and the masks at these addresses add up to `± (⟨z, u⟩ + e₀)`. That is
just one more LWE sample. So the public string and the leakage can be simulated from `N + 1` samples. A key that the
adversary finds reveals the masks, and their differences reveal `z`.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography Finset

variable {σ : Sizes}

/-- What the adversary is given: `W`, the leaked addresses and their entries. -/
abbrev View (σ : Sizes) : Type := Str σ.length × Addresses σ.params × Entries σ.params

/-! ## The reduction, with uniform residues -/

/-- The reduction chooses the vectors `w`, the randomness of the masks at the leaked addresses, and the masked tables. -/
abbrev Choices (σ : Sizes) : Type := Residues σ (Fin σ.d) × Residues σ (Spot σ) × Residues σ (Spot σ × F2)

/-- The view that is made from the LWE samples `(A i, y i)`. Sample 0 gives the leakage, and the others give the program. -/
def simulate (A : Fin (σ.N + 1) → Fin σ.d → ZMod σ.Q) (y : Fin (σ.N + 1) → ZMod σ.Q) : Choices σ → View σ
  | (w, x, T') =>
    let leaked : Residues σ (Spot σ) :=
      fun h s => T' h (s, address (A 0) (toWords w) h s) - sign h * withSum (reduce h (y 0)) (x h) s
    (publish (writeMatrix (A ·.succ)) (y ·.succ) T', addresses (A 0) (toWords w),
      fun ℓ => toWords leaked (table.symm ℓ).1 (table.symm ℓ).2)

/-- The masks are the differences between the masked tables and the key. Those for the lowest bit of word `j` give `z j`. -/
def extract (T' : Residues σ (Spot σ × F2)) (k : Key σ.params) (j : Fin σ.d) : ZMod σ.Q :=
  let mask (h : Fin 2) (c : F2) := T' h ((1, j, 0), c) - residues (keyWords k) h ((1, j, 0), c)
  lift fun h => sign h * (mask h 1 - mask h 0)

theorem extract_masks (T : Residues σ (Spot σ × F2)) (z e₀ x) : extract (T + masks z e₀ x) (keyOf T) = z := by
  funext j
  rw [← lift_reduce (z j), extract]
  refine congrArg lift (funext fun h => ?_)
  have low : slope z h (1, j, 0) = reduce h (z j) := by simp [slope, sign]
  simp only [keyWords_keyOf, residues_toWords, Pi.add_apply, masks, low, F2.cast_val, ite_true, zero_ne_one, ite_false]
  linear_combination reduce h (z j) * sign_mul_sign (R := ZMod (σ.q h)) h

/-- After a change of variables, the simulated view is the real one. -/
theorem simulate_eq (A : Fin (σ.N + 1) → Fin σ.d → ZMod σ.Q) (z e w x) (T : Residues σ (Spot σ × F2)) :
    simulate A (fun i => A i ⬝ᵥ z + (e i : ℤ))
        (w, x + fun h s => (address (A 0) (toWords w) h s).val * slope z h s, T + masks z (e 0) x) =
      (compile (writeMatrix (A ·.succ)) (keyOf T) (z, e, x), addresses (A 0) (toWords w),
        entries (keyOf T).1 (addresses (A 0) (toWords w))) := by
  refine Prod.ext (by simp [simulate, compile]) (Prod.ext rfl (funext fun ℓ => ?_))
  simp only [simulate, map_add, ← sum_slope z (A 0) w, Pi.add_apply, withSum_add, masks, add_sub_cancel_right]
  rfl

/-- The leakage game, for given laws of the addresses, the public coins, the compiler's secret and the key. -/
def game (c : Law (Addresses σ.params)) (ρ₀ : Law (PublicCoins σ)) (secret : Law (Secret σ)) (k : Law (Key σ.params)) :
    Law (View σ × Key σ.params) :=
  c.bind fun c => ρ₀.bind fun ρ₀ => secret.bind fun secret => k.map fun k => ((compile ρ₀ k secret, c, entries k.1 c), k)

/-- The game in which every word is a uniform residue. -/
def residueGame (σ : Sizes) (χ : Law ℤ) : Law (View σ × Key σ.params) :=
  game (law fun x : Residues σ (Fin σ.d) × (Fin σ.d → ZMod σ.Q) => addresses x.2 (toWords x.1)) (law writeMatrix)
    ((unif _).prod ((χ.iid _).prod (unif _))) (law keyOf)

/-- LWE with `N + 1` samples and the noise `χ`. -/
abbrev Sizes.lwe (σ : Sizes) (χ : Law ℤ) := Cryptography.lwe σ.Q σ.d (σ.N + 1) (χ.map Int.cast)

/-- The solver for LWE, whose choices are drawn from `choices`. -/
def solver (choices : Law (Choices σ)) (adversary : View σ → Law (Key σ.params))
    (samples : Matrix (Fin (σ.N + 1)) (Fin σ.d) (ZMod σ.Q) × (Fin (σ.N + 1) → ZMod σ.Q)) : Law (Fin σ.d → ZMod σ.Q) :=
  choices.bind fun chosen => (adversary (simulate samples.1 samples.2 chosen)).map (extract chosen.2.2)

variable (adversary : View σ → Law (Key σ.params)) (χ : Law ℤ)

/-- With uniform residues the reduction loses nothing. -/
theorem success_residueGame_le :
    success adversary (residueGame σ χ) ≤ success (solver (unif _) adversary) (σ.lwe χ).planted := by
  let wins (A z) (e : Fin (σ.N + 1) → ℤ) (chosen : Choices σ) : ℝ :=
    (adversary (simulate A (fun i => A i ⬝ᵥ z + e i) chosen)).pr (extract chosen.2.2 · = z)
  have unfolded : success (solver (unif _) adversary) (σ.lwe χ).planted = (unif _).ex fun w => (law fun A => A).ex fun A =>
      (unif _).ex fun z => (χ.iid _).ex fun e => (unif _).ex fun x => (unif _).ex fun T' => wins A z e (w, x, T') := by
    simp only [success, solver, Law.pr_bind, ex_unif_pair]
    rw [Law.ex_comm]
    simp only [NoisyEquations.planted, Cryptography.lwe, Law.iid, Law.pi_map]
    rfl
  rw [unfolded, law_finCons, residueGame, law_prod]
  refine Law.ex_mono (unif _) fun w => Law.ex_mono (unif _) fun u => Law.ex_mono (unif _) fun A =>
    Law.ex_mono (unif _) fun z => Law.ex_mono (χ.iid _) fun e => ?_
  -- The change of variables shifts the randomness of the masks, and then the tables. Both stay uniform.
  refine le_of_le_of_eq (Law.ex_mono (unif _) fun x => ?_)
    (ex_unif_comp (law_add_right fun h s => (address u (toWords w) h s).val * slope z h s) _)
  refine le_of_le_of_eq (Law.ex_mono (unif _) fun T => ?_) (ex_unif_comp (law_add_right (masks z (e 0) x)) _)
  refine le_of_le_of_eq ?_ (congrArg (fun view => (adversary view).pr _) (simulate_eq (Fin.cons u A) z e w x T)).symm
  exact Law.pr_mono _ fun k same => (congrArg _ same).trans (extract_masks T z _ x)

/-! ## The reduction, with fair coins -/

/-- The choices are read from uniform words. -/
def fairChoices (σ : Sizes) : Law (Choices σ) := (law residues).prod ((law residues).prod (law residues))

/-- The real game is close to the game with uniform residues. -/
theorem close_leakage {r : ℕ} {seed : Str r → Seed σ} {χ' : Law ℤ} (samples : law seed = seedLaw σ χ') :
    Close (5 * σ.slack + (σ.N + 1 : ℕ) * statDist χ χ') (compiler seed).leakage (residueGame σ χ) := by
  have real : (compiler seed).leakage = game (unif _) (unif _) ((law seed).map Seed.secret) (unif _) :=
    (law_prod' _).trans (Law.bind_congr _ fun c => (law_prod _).trans (Law.bind_congr _ fun ρ₀ => law_prod' _))
  have secret := (close_readVector (σ := σ)).prod
    (((close_statDist χ χ').symm.iid (Fin (σ.N + 1))).prod (close_residues σ.card_spots))
  have key := (close_toWords σ.card_entries).symm.map keyWords.symm
  rw [unif_map, law_bijective keyWords.symm.bijective] at key
  rw [real, samples]
  refine Close.mono (close_addresses.symm.bind_bind fun _ => close_writeMatrix.symm.bind_bind fun _ =>
    secret.bind_bind fun _ => key.map _) ?_
  rw [Fintype.card_fin]
  linarith

/-- **Unbreakability under leakage.** The solver finds `z` almost as often as the adversary finds the key. -/
theorem success_leakage_le {r : ℕ} {seed : Str r → Seed σ} {χ' : Law ℤ} (samples : law seed = seedLaw σ χ') :
    success adversary (compiler seed).leakage ≤
      success (solver (fairChoices σ) adversary) (σ.lwe χ).planted + (8 * σ.slack + (σ.N + 1 : ℕ) * statDist χ χ') := by
  have games : |success adversary (compiler seed).leakage - success adversary (residueGame σ χ)| ≤ _ :=
    (close_leakage χ samples).abs_ex_sub_le (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..
  have fair := (close_residues σ.card_coordinates).prod ((close_residues σ.card_spots).prod (close_residues σ.card_entries))
  rw [unif_prod_unif, unif_prod_unif] at fair
  have solvers : |success (solver (fairChoices σ) adversary) (σ.lwe χ).planted -
      success (solver (unif _) adversary) (σ.lwe χ).planted| ≤ _ := Law.abs_ex_sub_le_const _ fun _ => fair.bind_left _ _
  linarith [(abs_le.1 games).2, (abs_le.1 solvers).1, success_residueGame_le adversary χ]

end WhiteBox.Lattice
