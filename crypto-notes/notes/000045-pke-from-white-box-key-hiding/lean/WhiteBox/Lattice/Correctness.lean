import WhiteBox.Lattice.Compiler

/-!
# The program is almost always right

Its first pass adds a small number `ν` too much to `y`, and its second pass adds `ν` too little. The two errors cancel
unless `y` is close to wrapping around between the passes.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography Finset

variable {σ : Sizes} {b B : ℕ}

/-! ## The error of one pass -/

/-- The error `ν = e₀ - ⟨e, r⟩`. -/
def drift (e : Fin (σ.N + 1) → ℤ) (r : Str σ.N) : ℤ := e 0 - subsetSum r (e ·.succ)

theorem natAbs_drift_le {e : Fin (σ.N + 1) → ℤ} (small : ∀ i, (e i).natAbs ≤ B) (r : Str σ.N) :
    (drift e r).natAbs ≤ (σ.N + 1) * B := by
  have term (i : Fin σ.N) : |(r i).val * e i.succ| ≤ B := by
    have := small i.succ
    rw [F2.cast_val, abs_le]
    split_ifs <;> omega
  have sum : |subsetSum r (e ·.succ)| ≤ (σ.N * B : ℕ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => term i).trans (by simp))
  have := abs_le.1 sum
  have := small 0
  rw [drift, Nat.succ_mul]
  omega

/-- Each pass of the program adds up the true entries, and `± ν`. -/
theorem programPass_eq (A : Rows σ) (T : Residues σ (Spot σ × F2)) (z e x r) (w : Residues σ (Fin σ.d)) (h y) :
    let c := address (hash A r) (toWords w)
    programPass (T + masks z (e 0 : ℤ) x) c (subsetSum r fun i => A i ⬝ᵥ z + e i.succ) h y =
      toWord σ.b (residue (σ.q h) y + ∑ s, T h (s, c h s) + sign h * (drift e r : ZMod (σ.q h))) := by
  have offset : (subsetSum r fun i => A i ⬝ᵥ z + e i.succ) = hash A r ⬝ᵥ z + e 0 - drift e r := by
    simp only [drift, hash, subsetSum, dotProduct, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    push_cast
    ring
  simp only [programPass, Pi.add_apply, sum_add_distrib, sum_masks, offset, map_sub, map_intCast]
  exact congrArg _ (by ring)

/-! ## Two things that go right for most words -/

/-- The word `y` does not wrap around when `ν` is added. -/
def NoWrap (ν : ℤ) (y : Str b) : Prop := 0 ≤ num y + ν ∧ num y + ν < (2 ^ b : ℕ)

theorem pr_not_noWrap (ν : ℤ) : (unif (Str b)).pr (¬NoWrap ν ·) ≤ ν.natAbs / 2 ^ b := by
  let edge (i : Fin ν.natAbs) : Str b := bin b (if ν < 0 then i else 2 ^ b - 1 - i)
  have onEdge (y : Str b) (wraps : ¬NoWrap ν y) : ∃ i, y = edge i := by
    have := num_lt y
    unfold NoWrap at wraps
    refine ⟨⟨if ν < 0 then num y else 2 ^ b - 1 - num y, by split_ifs <;> omega⟩, (bin_num y).symm.trans (congrArg _ ?_)⟩
    dsimp only
    split_ifs <;> omega
  refine (Law.pr_mono _ onEdge).trans ((Law.pr_exists_le_card_mul_const _ fun i => (pr_unif_eq (edge i)).le).trans ?_)
  simp [div_eq_mul_inv]

/-- An error that does not wrap around is the same error for the second modulus. -/
theorem NoWrap.residue_eq {x : ZMod (σ.q 0)} {ν : ℤ} (inside : NoWrap ν (toWord σ.b x)) :
    residue (σ.q 1) (toWord σ.b (x + (ν : ZMod (σ.q 0)))) = residue (σ.q 1) (toWord σ.b x) + ν := by
  simp only [NoWrap, residue, num_toWord (σ.q_le 0)] at inside ⊢
  obtain ⟨n, same⟩ := Int.eq_ofNat_of_zero_le inside.1
  have cast (q : ℕ) : (x.val : ZMod q) + ν = n := by
    simpa only [Int.cast_add, Int.cast_natCast] using congrArg (Int.cast (R := ZMod q)) same
  rw [cast, show x + ν = n by rw [← cast, ZMod.natCast_zmod_val], ZMod.val_natCast,
    Nat.mod_eq_of_lt (show n < σ.q 0 from Int.ofNat_lt.1 (same ▸ inside.2))]

variable (ρ₀ : PublicCoins σ) (T : Residues σ (Spot σ × F2))

/-- On the word `y`, pass `h` of the cipher is ordinary modular addition of the entries at the addresses `c`. -/
def AddsUp (c : Fin 2 → Spot σ → F2) (h : Fin 2) (y : Str σ.b) : Prop :=
  cipherPass (keyOf T).1 c h y = toWord σ.b (residue (σ.q h) y + ∑ s, T h (s, c h s))

theorem pr_not_addsUp (c : Fin 2 → Spot σ → F2) (h : Fin 2) :
    (unif (Str σ.b)).pr (¬AddsUp T c h ·) ≤ (2 * σ.M + 1) / 2 ^ σ.b := by
  have : NeZero (2 ^ σ.b - h.val) := inferInstanceAs (NeZero (σ.q h))
  have entries : cipherPass (keyOf T).1 c h =
      combineAll (operation σ.b_pos h) fun i => toWords T h (spot.symm i, c h (spot.symm i)) := by
    simp only [cipherPass, keyOf, keyWords, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  have sum : ∑ s, T h (s, c h s) = ∑ i, residues (toWords T) h (spot.symm i, c h (spot.symm i)) := by
    rw [residues_toWords, spot.symm.sum_comp fun s => T h (s, c h s)]
  unfold AddsUp
  rw [entries, sum]
  exact pr_combineAll_ne σ.b_pos h _ fun i => (num_toWord (σ.q_le h) _).trans_lt (ZMod.val_lt _)

/-! ## The two errors cancel -/

/-- The program is wrong on the input `v`. -/
def Errs (k : Key σ.params) (secret : Secret σ) (v : Block σ.params) : Prop :=
  run (compile ρ₀ k secret) v ≠ encrypt (rounds (readMatrix ρ₀)) k v

/-- **The two errors cancel** if both passes of the cipher add up, and the word between them does not wrap around. -/
theorem errors_cancel {z e x y r} {w : Residues σ (Fin σ.d)} {c} (hc : c = address (hash (readMatrix ρ₀) r) (toWords w))
    (first : AddsUp T c 0 y) (second : AddsUp T c 1 (cipherPass (keyOf T).1 c 0 y))
    (inside : NoWrap (drift e r) (cipherPass (keyOf T).1 c 0 y)) :
    ¬Errs ρ₀ (keyOf T) (z, e, x) (pack (y, r, toWords w)) := by
  subst hc
  unfold AddsUp at first second
  rw [first] at inside
  simp only [Errs, ne_eq, not_not, encrypt_rounds, run, compile, publish, left_append, right_append, readVector_writeVector,
    readTables_writeTables, Equiv.symm_apply_apply, keyWords_keyOf, residues_toWords, program, programPass_eq]
  rw [second, first, sign_zero, sign_one, one_mul, inside.residue_eq]
  exact congrArg (fun y : ZMod (σ.q 1) => pack (toWord σ.b y, r, _)) (by ring)

/-- If no word of the key or of `w` is `∞`, the program is right for most `y`. -/
theorem pr_errs_word (secret : Secret σ) (r : Str σ.N) (w : Residues σ (Fin σ.d)) :
    ((unif (Str σ.b)).pr fun y => Errs ρ₀ (keyOf T) secret (pack (y, r, toWords w))) ≤
      (4 * σ.M + 2 + (drift secret.2.1 r).natAbs) / 2 ^ σ.b := by
  obtain ⟨z, e, x⟩ := secret
  let c := address (hash (readMatrix ρ₀) r) (toWords w)
  let Late (y : Str σ.b) : Prop := ¬AddsUp T c 1 y ∨ ¬NoWrap (drift e r) y
  -- The word between the passes is uniform too.
  have between : law (cipherPass (keyOf T).1 c 0) = unif _ := law_combineAll ..
  calc _ ≤ (unif _).pr (¬AddsUp T c 0 ·) + (unif _).pr fun y => Late (cipherPass (keyOf T).1 c 0 y) :=
        Law.pr_le_add _ fun y wrong => by
          simp only [Late, ← not_and_or]
          exact fun ⟨first, second, inside⟩ => errors_cancel ρ₀ T rfl first second inside wrong
    _ ≤ (unif _).pr (¬AddsUp T c 0 ·) + ((unif _).pr (¬AddsUp T c 1 ·) + (unif (Str σ.b)).pr (¬NoWrap (drift e r) ·)) :=
        add_le_add le_rfl ((pr_unif_comp between Late).trans_le (Law.pr_or_le ..))
    _ ≤ (2 * σ.M + 1) / 2 ^ σ.b + ((2 * σ.M + 1) / 2 ^ σ.b + (drift e r).natAbs / 2 ^ σ.b) :=
        add_le_add (pr_not_addsUp T c 0) (add_le_add (pr_not_addsUp T c 1) (pr_not_noWrap _))
    _ = _ := by ring

/-- If no word of the key is `∞` and the noise is at most `B`, the program is right on most inputs. -/
theorem pr_errs {secret : Secret σ} (small : ∀ i, (secret.2.1 i).natAbs ≤ B) :
    (unif (Block σ.params)).pr (Errs ρ₀ (keyOf T) secret) ≤ (4 * σ.M + 2 + (σ.N + 1) * B : ℕ) / 2 ^ σ.b + σ.slack := by
  rw [← pr_unif_equiv ((Equiv.prodComm _ _).trans pack), pr_unif_prod]
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) ?_).trans
    (add_le_add le_rfl ((pr_unif_snd _).trans_le (pr_not_toWords σ.card_coordinates)))
  rintro ⟨r, _⟩ good
  obtain ⟨w, rfl⟩ := not_not.1 good
  refine (pr_errs_word ρ₀ T secret r w).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.add_le_add_left (natAbs_drift_le small r) (4 * σ.M + 2)

/-! ## Most coins of the compiler are good -/

variable {r : ℕ} {seed : Str r → Seed σ} {χ : Law ℤ}

theorem pr_key_not_residues : ((unif (compiler seed).Coins).pr fun ρ => ¬∃ T, toWords T = keyWords ρ.2.1) ≤ σ.slack := by
  rw [pr_unif_snd fun ρ : Key σ.params × Str r => ¬∃ T, toWords T = keyWords ρ.1,
    pr_unif_fst fun k => ¬∃ T, toWords T = keyWords k, pr_unif_equiv keyWords fun y => ¬∃ T, toWords T = y]
  exact pr_not_toWords σ.card_entries

theorem pr_large_noise (samples : law seed = seedLaw σ χ) :
    ((unif (compiler seed).Coins).pr fun ρ => ∃ i, B < ((seed ρ.2.2).2.1 i).natAbs) ≤
      (σ.N + 1 : ℕ) * χ.pr (B < ·.natAbs) := by
  have marginal : (law fun ρ : (compiler seed).Coins => (seed ρ.2.2).2.1) = χ.iid _ := by
    rw [law_snd fun ρ : Key σ.params × Str r => (seed ρ.2).2.1, law_snd fun ρ => (seed ρ).2.1, ← law_map seed (·.2.1),
      samples]
    simp [seedLaw, Law.prod]
  refine (congrArg (·.pr fun e => ∃ i, B < (e i).natAbs) marginal).trans_le ?_
  simpa only [Fintype.card_fin] using
    Law.pr_exists_le_card_mul_const _ fun i : Fin (σ.N + 1) => (Law.pr_pi_apply (fun _ => χ) i (B < ·.natAbs)).le

/-- **Correctness,** for noise that is rarely larger than `B`. -/
theorem error_le (samples : law seed = seedLaw σ χ) (B : ℕ) : (compiler seed).error ≤
    (4 * σ.M + 2 + (σ.N + 1) * B : ℕ) / 2 ^ σ.b + σ.slack + (σ.slack + (σ.N + 1 : ℕ) * χ.pr (B < ·.natAbs)) := by
  have rare := (Law.pr_or_le _ _ _).trans (add_le_add (pr_key_not_residues (seed := seed)) (pr_large_noise (B := B) samples))
  rw [Generator.error, pr_unif_prod]
  refine (Law.ex_le_add_pr _ (add_nonneg (by positivity) σ.slack_nonneg) (fun _ => Law.pr_le_one ..) ?_).trans
    (add_le_add le_rfl rare)
  rintro ⟨ρ₀, k, ρ₁⟩ good
  obtain ⟨T, same⟩ := not_not.1 (not_or.1 good).1
  obtain rfl : keyOf T = k := keyWords.symm_apply_eq.2 same
  simp only [left_compile]
  exact pr_errs ρ₀ T (secret := (seed ρ₁).secret) fun i => not_lt.1 fun large => good (.inr ⟨i, large⟩)

end WhiteBox.Lattice
