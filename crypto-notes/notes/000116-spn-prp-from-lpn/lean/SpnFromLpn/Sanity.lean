import SpnFromLpn.Deck
import SpnFromLpn.Main
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sanity
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Birthday

/-!
# Tests of the definitions

The hypotheses of the main theorems are what they seem, and the conclusion fails for a bad wiring, a bad S-box, too few
rounds or an attacker with unlimited time. The shared library tests LPN itself, in `Shared.Cryptography.Noise.Sanity`.
-/

namespace SpnFromLpn.Sanity
open Complexity Cryptography Equiv Filter

/-! ## The hypotheses -/

/-- Exactly `n²` rounds are always allowed. -/
theorem enoughRounds_square {b : ℕ → ℕ} {L : ∀ N, Wiring (b N)} (h : Explicit L) : EnoughRounds b fun N => (4 * b N) ^ 2 :=
  ⟨((Shared.PolyBounded.const 4).mul h.short).pow 2, .of_forall fun _ => le_rfl⟩

/-- The rate `1 / √N` is low enough, whatever the constant is. -/
theorem lowNoise_inv_sqrt (C : ℕ) : LowNoise C fun N => 1 / Real.sqrt N :=
  show ∀ᶠ N : ℕ in atTop, 1 / Real.sqrt N ≤ 1 / Real.logb 2 N ^ C by growth

/-- A constant rate is not low. -/
theorem constant_not_lowNoise {C : ℕ} (hC : 0 < C) {p : ℝ} (pos : 0 < p) : ¬LowNoise C fun _ => p := fun low => by
  have small : ∀ᶠ N : ℕ in atTop, 1 / Real.logb 2 N ^ C < p := by growth
  obtain ⟨N, le, lt⟩ := (Eventually.and low small).exists
  exact lt.not_ge le

/-- The assumption lies between two familiar ones. It follows from hardness at the rate `1 / √N`, and it implies hardness at
every constant rate. -/
theorem assumption_between {C : ℕ} (hC : 0 < C) :
    let assumption := DecisionLPN Polynomially fun N => 1 / Real.logb 2 N ^ C
    ((DecisionLPN Polynomially fun N => 1 / Real.sqrt N) → assumption) ∧
      (assumption → ∀ p : ℝ, 0 < p → p ≤ 1 / 2 → DecisionLPN Polynomially fun _ => p) := by
  have small {p : ℝ} (pos : 0 < p) : ∀ᶠ N : ℕ in atTop, 1 / Real.logb 2 N ^ C ≤ p := by growth
  exact ⟨fun h => h.more_noise (Eventually.and (lowNoise_inv_sqrt C) (small (by norm_num))),
    fun h p pos half => DecisionLPN.more_noise h ((small pos).mono fun _ le => ⟨le, half⟩)⟩

/-- Without noise the assumption is false, by Gaussian elimination. -/
theorem noiseless_broken : ¬DecisionLPN Polynomially fun _ => 0 := fun h => by
  have rate : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ^ 1 ≤ 1 / 2 := by growth
  have search := h.search (rate.mono fun _ le => ⟨le_rfl, sub_nonneg.2 le⟩)
  have large : ∀ᶠ N : ℕ in atTop,
      N + 1 ≤ N ^ 6 ∧ 21 * (N + 1) ^ 5 + 2 * N * (N + 1) ≤ N ^ 6 ∧ (1 / (N ^ 6 : ℕ) : ℝ) < 1 / 2 := by growth
  obtain ⟨N, hard, few, small, rare⟩ := (Eventually.and (search 6) large).exists
  have found := lpn_without_noise ((hard _ few).mono small le_rfl) N.le_succ
  linarith [show (2 : ℝ) ^ N / 2 ^ (N + 1) = 1 / 2 by rw [pow_succ]; field_simp]

/-- The quasi-polynomial level lies between the other two. -/
theorem quasipolynomially_between {P : ℕ → ℕ → ℝ → Prop} (hP : Monotonic P) :
    (Subexponentially P → Quasipolynomially P) ∧ (Quasipolynomially P → Polynomially P) := by
  refine ⟨fun ⟨δ, pos, h⟩ c => h.of_le hP ?_, fun h => h.polynomially hP⟩
  have small : ∀ᶠ N : ℕ in atTop, ((Nat.log 2 N ^ c : ℕ) : ℝ) ≤ (N : ℝ) ^ δ := by growth
  exact small.mono fun _ le => ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right Nat.two_pos (Nat.le_floor le)⟩

/-- At that level LPN is hard if the errors are coin tosses, and easy if there are none. -/
theorem quasipolynomial_lpn :
    (DecisionLPN Quasipolynomially fun _ => 1 / 2) ∧ ¬DecisionLPN Quasipolynomially fun _ => 0 :=
  ⟨fun _ => .of_forall fun _ _ _ => Indist.mono lpn_half le_rfl (by positivity),
    fun h => noiseless_broken (Quasipolynomially.polynomially h (monotonic_lpnHard _))⟩

/-- The size in the last part of Theorem 9.19 is above every quasi-polynomial. -/
theorem last_size_above {b : ℕ → ℕ} {L : ∀ N, Wiring (b N)} (h : Explicit L) {c : ℝ} (pos : 0 < c) (e : ℕ) :
    ∀ᶠ N in atTop, Nat.log 2 N ^ e ≤ ⌊(2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (4 * b N)))⌋₊ := by
  have root : Tendsto (fun N : ℕ => Real.sqrt (Real.logb 2 N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)
  have slow : ∀ᶠ x : ℝ in atTop, x ^ (2 * e) ≤ Real.exp (Real.log 2 * c * x) :=
    (isLittleO_pow_exp_pos_mul_atTop (2 * e) (mul_pos (Real.log_pos one_lt_two) pos)).eventuallyLE.mono fun x le =>
      (le_abs_self _).trans (le.trans (abs_of_pos (Real.exp_pos _)).le)
  filter_upwards [root.eventually slow] with N slow
  have block : Real.logb 2 N ≤ Real.logb 2 (4 * b N) := by
    exact_mod_cast Real.logb_natCast_le_logb_natCast (b := 2) one_le_two (h.long N)
  rw [pow_mul, Real.sq_sqrt (Real.logb_natCast_nonneg one_le_two N), mul_assoc, ← Real.rpow_def_of_pos two_pos] at slow
  refine Nat.le_floor ?_
  calc ((Nat.log 2 N ^ e : ℕ) : ℝ) ≤ Real.logb 2 N ^ e := by
        rw [Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Real.natLog_le_logb N 2) e
    _ ≤ _ := slow.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr))

/-- **The theorem in its plainest case.** If it is hard to find the secret of LPN at the rate `1 / √N`, then `n²` rounds make
a strong pseudorandom permutation. -/
theorem from_search_lpn (hard : SearchLPN Polynomially fun N => 1 / Real.sqrt N) :
    ∃ (b : ℕ → ℕ) (L : ∀ N, Wiring (b N)), Explicit L ∧
      Polynomially fun N => StrongPRP (spn toffoli (L N) ((4 * b N) ^ 2)) :=
  let ⟨C₀, b, L, explicit, secure⟩ := main
  ⟨b, L, explicit, secure _ (lowNoise_inv_sqrt C₀) hard.decision _ (enoughRounds_square explicit)⟩

/-! ## The cipher -/

/-- One round, written out. -/
theorem spn_one_round {b : ℕ} (S : Perm (Str 4)) (L : Wiring b) (k : Fin 2 → Block b) (v : Block b) :
    spn S L 1 k v = rewire L (substitute S (v + k 0)) + k 1 := rfl

/-- The recursion of Definition 6.3: one more round acts on the output, and its key is added last. -/
theorem spn_succ {b : ℕ} (S : Perm (Str 4)) (L : Wiring b) : ∀ (R : ℕ) (k : Fin (R + 2) → Block b) (v : Block b),
    spn S L (R + 1) k v = rewire L (substitute S (spn S L R (fun i => k i.castSucc) v)) + k (Fin.last _)
  | 0, _, _ => rfl
  | R + 1, k, v => spn_succ S L R (fun i => k i.succ) (rewire L (substitute S (v + k 0)))

/-- The bit permutation moves bits in the stated direction. -/
theorem rewire_moves {b : ℕ} (L : Wiring b) (v : Block b) (p : Fin b × Fin 4) : rewire L v (L p) = v p := by simp [rewire]

theorem rewire_agrees {b : ℕ} (L : Wiring b) {v w : Block b} {p : Fin b × Fin 4} (h : v p = w p) :
    rewire L v (L p) = rewire L w (L p) := by rwa [rewire_moves, rewire_moves]

/-- Without a bit permutation, the spare wire of a word never meets the others. -/
theorem spare_wire {b : ℕ} (i : Fin b) : ∀ (R : ℕ) (k : Fin (R + 1) → Block b) (v w : Block b),
    v (i, 3) = w (i, 3) → spn toffoli 1 R k v (i, 3) = spn toffoli 1 R k w (i, 3)
  | 0, k, _, _, h => congrArg (· + k 0 (i, 3)) h
  | R + 1, k, _, _, h => spare_wire i R _ _ _ (congrArg (· + k 0 (i, 3)) h)

/-- Under a uniform permutation, two answers differ on a given wire at least half the time. Indeed, where they agree we can
negate the second answer. -/
theorem half_le_pr_differ {W : Type} [Finite W] {x y : W → F2} (ne : x ≠ y) (w : W) :
    1 / 2 ≤ (unif (Perm (W → F2))).pr fun π => π x w + π y w = 1 := by
  have := Classical.decEq (W → F2)
  obtain ⟨negate, eq⟩ : ∃ f : Perm (W → F2) → Perm (W → F2), ∀ π z, f π z = swap (π y) (π y + 1) (π z) :=
    ⟨fun π => swap (π y) (π y + 1) * π, fun _ _ => rfl⟩
  have second (π) : negate π y = π y + 1 := by rw [eq, swap_apply_left]
  have twice : Function.Involutive negate := fun π => Equiv.ext fun z => by
    have : π y + 1 + 1 = π y := funext fun v => CharTwo.add_cancel_right (π y v) 1
    rw [eq, second, this, swap_comm, eq, swap_apply_self]
  have le : ((unif (Perm (W → F2))).pr fun π => ¬π x w + π y w = 1) ≤ (unif _).pr fun π => negate π x w + negate π y w = 1 :=
    Law.pr_mono _ fun π same => by
      rw [second, eq, swap_apply_of_ne_of_ne (π.injective.ne ne)
        fun e => same (by rw [e]; exact (by decide : ∀ a : F2, a + 1 + a = 1) (π y w))]
      exact (by decide : ∀ a b : F2, a + b ≠ 1 → a + (b + 1) = 1) (π x w) (π y w) same
  rw [Law.pr_not, pr_unif_comp (law_bijective twice.bijective) fun π => π x w + π y w = 1] at le
  linarith

/-- If two plaintexts always give the same bit on some wire, then three gates break the cipher. -/
theorem broken_of_agree {K : Type} [Finite K] [Nonempty K] {b : ℕ} {E : K → Perm (Block b)} {x y : Block b} (ne : x ≠ y)
    {w : Fin b × Fin 4} (same : ∀ k, E k x w = E k y w) {ε : ℝ} (h : StrongPRP E 3 ε) : 1 / 2 ≤ ε := by
  let wire : Idx (Block b) := ⟨w, ()⟩
  have ask (z : Block b) : HasOracleCirc (fun (O : _ → Block b) (_ : Unit) => O (true, z) w) 1 :=
    (HasOracleCirc.queryBit (Q := Bool × Block b) wire).comp_proj (IsProj.const (true, z))
  have add : HasCirc (fun p : F2 × F2 => p.1 + p.2) 1 := IsProj.op _ IsProj.id.fst IsProj.id.snd
  have advantage := h (fun O => O (true, x) w + O (true, y) w) (add.hasOracleCirc.comp ((ask x).prodMk (ask y)))
  rw [pr_law, Law.pr_eq_zero, zero_sub, abs_neg, idealPermutation, pr_law] at advantage
  · simp only [bothWays, ite_true] at advantage
    exact (half_le_pr_differ ne w).trans ((le_abs_self _).trans advantage)
  · exact fun k => (by decide : ∀ x y : F2, x = y → x + y ≠ 1) _ _ (same k)

theorem exists_agree {b : ℕ} (i : Fin b) : ∃ y : Block b, 0 ≠ y ∧ (0 : Block b) (i, 3) = y (i, 3) :=
  ⟨fun p => if p.2 = 0 then 1 else 0, fun e => absurd (congrFun e (i, 0)) (by decide : (0 : F2) ≠ 1), rfl⟩

/-- **The wiring matters.** If it is the identity, then three gates break the cipher, however many rounds it has. -/
theorem identity_wiring_broken {b R : ℕ} {ε : ℝ} (h : StrongPRP (spn toffoli (1 : Wiring (b + 1)) R) 3 ε) : 1 / 2 ≤ ε :=
  let ⟨y, ne, agree⟩ := exists_agree (0 : Fin (b + 1))
  broken_of_agree ne (fun k => spare_wire 0 R k 0 y agree) h

/-- Without an S-box, every wire only moves. -/
theorem moving_wire {b : ℕ} (L : Wiring b) : ∀ (R : ℕ) (k : Fin (R + 1) → Block b) (p : Fin b × Fin 4) (v w : Block b),
    v p = w p → spn 1 L R k v ((L ^ R) p) = spn 1 L R k w ((L ^ R) p)
  | 0, k, p, _, _, h => congrArg (· + k 0 p) h
  | R + 1, k, p, v, w, h => by
    rw [pow_succ, Perm.mul_apply]
    exact moving_wire L R _ (L p) _ _ (rewire_agrees L (v := v + k 0) (w := w + k 0) (congrArg (· + k 0 p) h))

/-- **The S-box matters.** If it is the identity, then three gates break the cipher, whatever the wiring is. -/
theorem identity_sbox_broken {b R : ℕ} {L : Wiring (b + 1)} {ε : ℝ} (h : StrongPRP (spn 1 L R) 3 ε) : 1 / 2 ≤ ε :=
  let ⟨y, ne, agree⟩ := exists_agree (0 : Fin (b + 1))
  broken_of_agree ne (fun k => moving_wire L R k (0, 3) 0 y agree) h

/-- After `R` rounds, a bit of the output depends on at most `4 ^ R` bits of the input. -/
theorem exists_cone {b : ℕ} (S : Perm (Str 4)) (L : Wiring b) : ∀ (R : ℕ) (w : Fin b × Fin 4),
    ∃ T : Finset (Fin b × Fin 4), T.card ≤ 4 ^ R ∧
      ∀ k x y, (∀ p ∈ T, x p = y p) → spn S L R k x w = spn S L R k y w
  | 0, w => ⟨{w}, le_rfl, fun k _ _ h => congrArg (· + k 0 w) (h w (Finset.mem_singleton_self w))⟩
  | R + 1, w => by
    obtain ⟨T, small, cone⟩ := exists_cone S L R w
    refine ⟨T.image (fun p => (L.symm p).1) ×ˢ Finset.univ, ?_, fun k x y h => cone _ _ _ fun p hp => ?_⟩
    · rw [Finset.card_product, pow_succ]
      exact Nat.mul_le_mul (Finset.card_image_le.trans small) (by simp)
    · refine congrArg (S · (L.symm p).2) (funext fun j => congrArg (· + k 0 _) (h _ ?_))
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩

/-- **The number of rounds matters.** If `4 ^ R` is below the block length, then three gates break the cipher, whatever
the S-box and the wiring are. -/
theorem few_rounds_broken {b R : ℕ} {S : Perm (Str 4)} {L : Wiring b} (few : 4 ^ R < 4 * b) {ε : ℝ}
    (h : StrongPRP (spn S L R) 3 ε) : 1 / 2 ≤ ε := by
  let w : Fin b × Fin 4 := (⟨0, by have := Nat.pos_of_ne_zero (NeZero.ne (4 ^ R)); omega⟩, 0)
  obtain ⟨T, small, cone⟩ := exists_cone S L R w
  obtain ⟨p, -, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := Finset.univ)
    (small.trans_lt (by simpa [mul_comm] using few))
  refine broken_of_agree (x := 0) (y := Pi.single p 1) (fun e => ?_) (fun k => cone k _ _ fun q hq => ?_) h
  · simpa using congrFun e p
  · simp [ne_of_mem_of_not_mem hq outside]

/-- One can ask for the values at `q` points, and then decide. -/
theorem exists_askAll {X Y : Type} : ∀ (q : ℕ) (x : Fin q → X) (accept : (Fin q → Y) → Bool),
    ∃ D : QueryAlg X Y Bool, D.AtMost q ∧ ∀ O, D.run O = accept fun i => O (x i)
  | 0, _, accept => ⟨.ret (accept nofun), trivial, fun _ => congrArg accept (funext nofun)⟩
  | q + 1, x, accept => by
    choose D short runs using fun y => exists_askAll q (Fin.tail x) fun z => accept (Fin.cons y z)
    exact ⟨.ask (x 0) D, short, fun O => (runs _ O).trans (congrArg accept (funext (Fin.cases rfl fun _ => rfl)))⟩

/-- **The security is computational.** If time is free, then `R + 2` plaintexts, one more than there are round keys,
tell the cipher from a uniform permutation. -/
theorem key_search {b R : ℕ} {S : Perm (Str 4)} {L : Wiring b} (room : R + 2 ≤ 2 ^ (4 * b)) {ε : ℝ}
    (h : QueryIndist (R + 2) ε (law fun k => ⇑(spn S L R k)) (law fun π : Perm (Block b) => ⇑π)) :
    1 - (R + 2) ^ 2 / 2 ^ (4 * b) ≤ ε := by
  classical
  have card : Fintype.card (Block b) = 2 ^ (4 * b) := by simp [mul_comm]
  obtain ⟨x⟩ : Nonempty (Fin (R + 2) ↪ Block b) := Function.Embedding.nonempty_of_card_le (by simpa [card] using room)
  obtain ⟨D, short, runs⟩ := exists_askAll _ x fun y : Fin (R + 2) → Block b => decide (∃ k, y = fun i => spn S L R k (x i))
  have cipher := h D short
  have switch := queryIndist_switching (X := Block b) (R + 2) D short
  simp only [QueryAlg.advantage, runs, decide_eq_true_eq] at cipher switch
  have real : ((law fun k => ⇑(spn S L R k)).pr fun O => ∃ k, (fun i => O (x i)) = fun i => spn S L R k (x i)) = 1 :=
    (pr_law ..).trans (Law.pr_eq_one _ fun k => ⟨k, rfl⟩)
  have ideal : ((randomOracle (Block b) (Block b)).pr fun O => ∃ k, (fun i => O (x i)) = fun i => spn S L R k (x i)) ≤
      1 / 2 ^ (4 * b) := by
    have values : (unif (Block b → Block b)).map (fun O i => O (x i)) = unif _ := by
      rw [unif_fun (Block b), unif_fun (Fin (R + 2))]
      exact Law.pi_map_comp _ x.injective
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / Fintype.card (Fin (R + 2) → Block b)) fun k => ?_).trans_eq ?_
    · exact (congrArg (Law.pr · (· = fun i => spn S L R k (x i))) values).le.trans (pr_unif_eq _).le
    · simp only [Fintype.card_fun, Fintype.card_fin, card]
      push_cast
      field_simp
      ring
  have pairs : (((R + 2).choose 2 : ℕ) : ℝ) + 1 ≤ (R + 2) ^ 2 := by
    rw [Nat.cast_choose_two]; push_cast; nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  rw [real] at cipher
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at switch
  have := div_le_div_of_nonneg_right pairs (show (0 : ℝ) ≤ 2 ^ (4 * b) by positivity)
  rw [add_div] at this
  linarith [(abs_le.1 cipher).2, (abs_le.1 switch).1]

/-! ## The deck -/

/-- A cut has to move the cards, and the shuffles must not commute. (`isCut_oneCut` and `Decks.isCut_cuts` are cuts.) -/
theorem not_isCut : ¬IsCut (fun _ : Unit → F2 => (1 : Shuffle)) ∧
    ∀ (Γ ρ : Type) [CommGroup Γ] [Nontrivial Γ] (τ : (ρ → F2) → Γ), ¬IsCut τ := by
  refine ⟨fun h => cut_ne_one ?_, fun Γ ρ _ _ τ h => ?_⟩
  · have bot : Subgroup.normalClosure (Set.range fun _ : Unit → F2 => (1 : Shuffle)) ≤ ⊥ :=
      Subgroup.normalClosure_le_normal (by rintro _ ⟨_, rfl⟩; exact one_mem _)
    exact Subgroup.mem_bot.1 (bot (h.generates ▸ Subgroup.mem_top cut))
  · have bot : commutator Γ = ⊥ := (commutator_eq_bot_iff_center_eq_top Γ).2 CommGroup.center_eq_top
    exact bot_ne_top (bot.symm.trans h.perfect.commutator_eq_top)

/-- The paper's weak pseudorandom functions are those of the shared library, unless two inputs coincide. -/
theorem weakPRF_of_weaklyPseudorandom {K X Y : Type} [Finite K] [Nonempty K] [Bits X] [Fintype X] [Nonempty X] [Bits Y]
    [Finite Y] [Nonempty Y] {F : K → X → Y} {q S : ℕ} {ε : ℝ} (h : WeaklyPseudorandom F q S ε) :
    WeakPRF F q S (ε + q ^ 2 / Fintype.card X) := by
  have close := Close.of_bad (unif (Fin q → X)) (bad := fun x => ¬Function.Injective x)
    (f := fun x => law fun (y : Fin q → Y) i => (x i, y i)) (g := fun x => law fun (f : X → Y) i => (x i, f (x i)))
    fun x hx => by rw [law, law, unif_fun, unif_fun, Law.iid, ← Law.pi_map_comp (fun _ : X => unif Y) (not_not.1 hx)]; rfl
  let zip : (Fin q → X) × (Fin q → Y) ≃ (Fin q → X × Y) := (arrowProdEquivProdArrow ..).symm
  refine Indist.trans h (Close.indist ?_)
  rw [← law_bijective zip.bijective, law_prod, show (unif (X → Y)).bind (examples q) = _ from Law.bind_comm _ _ _]
  exact close.mono (by simpa using pr_not_injective (ι := Fin q) (α := X))

/-- **One cut is not enough.** A circuit of constant size then recognizes a single deck almost surely. -/
theorem one_cut_broken : ∃ S, ∀ N ε, WeaklyPseudorandom (finalOrder N 1) 1 S ε → 1 - 2 / Nat.card Shuffle ≤ ε := by
  classical
  let test (p : Shuffle × Shuffle) : F2 := if p.2 = cut * p.1 ∨ p.2 = p.1 then 1 else 0
  have passes (p) : test p = 1 ↔ p.2 = cut * p.1 ∨ p.2 = p.1 := by unfold test; split_ifs with h <;> simp only [h] <;> decide
  obtain ⟨S, small⟩ : ∃ S, HasCirc test S := have := Fintype.ofFinite Shuffle; ⟨_, HasCirc.table test⟩
  refine ⟨S, fun N ε h => ?_⟩
  have advantage := h (fun x => test (((x 0).1 0).1, (x 0).2))
    (small.comp_proj (((IsProj.apply 0).comp (IsProj.apply 0).fst).fst.prodMk (IsProj.apply 0).snd))
  have real : (((law (finalOrder N 1)).bind (examples 1)).pr fun x => test (((x 0).1 0).1, (x 0).2) = 1) = 1 := by
    rw [law_bind, Law.pr_bind]
    refine (Law.ex_congr _ fun σ => (pr_law ..).trans (Law.pr_eq_one _ fun x => ?_)).trans (Law.ex_const ..)
    simp only [passes, finalOrder, List.ofFn_succ, List.ofFn_zero, List.reverse_singleton, List.prod_singleton]
    split_ifs
    exacts [.inl rfl, .inr (one_mul _)]
  have ideal : ((unif (Fin 1 → (Fin 1 → Shuffle × Str N) × Shuffle)).pr fun x => test (((x 0).1 0).1, (x 0).2) = 1) ≤
      2 / Nat.card Shuffle := by
    rw [unif_fun, Law.pr_pi_apply (fun _ : Fin 1 => unif ((Fin 1 → Shuffle × Str N) × Shuffle)) 0
      fun y => test ((y.1 0).1, y.2) = 1, pr_unif_prod]
    refine Law.ex_le_const _ fun x => (Law.pr_le_add _ fun a => (passes _).1).trans (le_of_eq ?_)
    exact (congrArg₂ (· + ·) (mass_unif' (cut * (x 0).1)) (mass_unif' (x 0).1)).trans (by ring)
  rw [real] at advantage
  linarith [(abs_le.1 advantage).2]

/-- **The security is computational.** Some circuit recognizes `N + 1` decks, however many cuts there are. -/
theorem many_decks_broken (N m : ℕ) : ∃ S, ∀ ε, WeaklyPseudorandom (finalOrder N m) (N + 1) S ε → 1 / 2 ≤ ε := by
  classical
  let test (p : Fin (N + 1) → (Fin m → Shuffle × Str N) × Shuffle) : F2 :=
    if ∃ σ, (fun i => (p i).2) = fun i => finalOrder N m σ (p i).1 then 1 else 0
  have passes (p) : test p = 1 ↔ ∃ σ, (fun i => (p i).2) = fun i => finalOrder N m σ (p i).1 := by
    unfold test; split_ifs with h <;> simp only [h] <;> decide
  have := Fintype.ofFinite Shuffle
  obtain ⟨S, small⟩ : ∃ S, HasCirc test S := ⟨_, HasCirc.table test⟩
  refine ⟨S, fun ε h => ?_⟩
  have advantage := h test small
  have real : (((law (finalOrder N m)).bind (examples (N + 1))).pr fun p => test p = 1) = 1 := by
    rw [law_bind, Law.pr_bind]
    refine (Law.ex_congr _ fun σ => (pr_law ..).trans (Law.pr_eq_one _ fun x => ?_)).trans (Law.ex_const ..)
    exact (passes _).2 ⟨σ, rfl⟩
  have ideal : ((unif _).pr fun p => test p = 1) ≤ 1 / 2 := by
    rw [← pr_unif_equiv (arrowProdEquivProdArrow ..).symm, pr_unif_prod]
    refine Law.ex_le_const _ fun x => ?_
    simp only [passes]
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / Fintype.card (Fin (N + 1) → Shuffle)) fun σ =>
      (pr_unif_eq fun i => finalOrder N m σ (x i)).le).trans ?_
    have two : (2 : ℝ) ≤ Fintype.card Shuffle := by exact_mod_cast Fintype.one_lt_card_iff_nontrivial.2 ⟨_, _, cut_ne_one⟩
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, mul_one_div,
      div_le_div_iff₀ (by positivity) two_pos]
    push_cast
    rw [← pow_succ, one_mul]
    exact pow_le_pow_left₀ zero_le_two two _
  rw [real] at advantage
  linarith [(abs_le.1 advantage).2]

/-- **Example 3.1.** On five cards, the program of four exchanges undoes any one error in the first three samples. -/
theorem five_cards : ∀ e₁ e₂ e₃ : F2, e₁.val + e₂.val + e₃.val ≤ 1 → ∀ card ∈ [1, 2, 3, 4, 5],
    let exchange (bit : F2) (a b c d : ℕ) (card : ℕ) := if bit = 1 then swap a b (swap c d card) else card
    (card |> exchange e₁ 1 2 3 4 |> exchange e₂ 1 2 3 5 |> exchange e₃ 1 4 2 5
      |> exchange (e₁ + e₃) 1 3 2 4 |> exchange (e₂ + e₃) 1 3 2 5
      |> exchange (e₁ + e₃) 1 4 2 3 |> exchange (e₂ + e₃) 1 5 2 3) = card := by
  decide +kernel

end SpnFromLpn.Sanity
