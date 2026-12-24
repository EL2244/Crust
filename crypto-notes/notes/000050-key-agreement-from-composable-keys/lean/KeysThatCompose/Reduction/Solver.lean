import KeysThatCompose.Reduction.Candidates
import KeysThatCompose.Reduction.EightTournaments
import KeysThatCompose.Reduction.Scores

/-!
# From tournaments to the key (Section 10.4)

The solver divides `160 n` known pairs into eight tuples of plaintexts and their encryptions. Each tuple is a random
encryption of an independent tuple, which nearly always has a tournament. So the plaintexts show eight randomly
relabeled tournaments, and the ciphertexts show their images under the key. The solver tries all hints, and matches the
letters on the two sides.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Complexity Filter Finset

section
variable {n : ℕ} {X : Type} [MulAction (Key n) X] {μ : Law X} {ν : Law (Tuple n X)}

/-! ## Nearly every tuple has a tournament -/

theorem eighty_mul_sq_le_choose (large : 500 ≤ n) : 80 * n ^ 2 ≤ n.choose 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' large
  have two : (m + 500).choose 2 * 2 = (m + 500) * (m + 499) := by
    rw [Nat.choose_succ_right_eq (m + 500) 1, Nat.choose_one_right]
    rfl
  have three : (m + 500).choose 3 * 3 = (m + 500).choose 2 * (m + 498) := Nat.choose_succ_right_eq (m + 500) 2
  have six : (m + 500).choose 3 * 6 = (m + 500) * (m + 499) * (m + 498) := by rw [← two]; linarith
  nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

/-- If nearly all tuples see `n` marks, then 39 in 40 have a tournament. -/
theorem rarely_no_tournament (large : 500 ≤ n) {D : Distinguishers n X ℝ} {D' : Distinguishers n X ℤ}
    (h : IgnoresMasks D) (accurate : ∀ w i y, |D' w i y - D w i y| ≤ 2) (invariant : Invariant (Tuple n (Key n)) ν)
    (sees : (ν.pr fun U => ¬n ≤ #(seen D (2 * (9 * comparisons n + 1)) U)) ≤ 2 / n ^ 3) :
    (ν.pr fun V => ¬HasTournament D' V) ≤ 1 / 40 := by
  set δ : ℝ := 9 * comparisons n + 1
  let z : Fin n := ⟨0, by omega⟩
  have large' : (500 : ℝ) ≤ n := by exact_mod_cast large
  have packing : (ν.pr fun U => ¬NoticesSwap D δ U ∧ n ≤ #(seen D (2 * δ) U)) * (80 * n ^ 2) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast eighty_mul_sq_le_choose large) (ν.pr_nonneg _))
      (rarely_misses_swap (by omega) h invariant)
  have blind : (n : ℝ) ^ 2 * (2 / n ^ 3) ≤ 1 / 80 := by
    rw [show (n : ℝ) ^ 2 * (2 / n ^ 3) = 2 / n by field_simp, div_le_iff₀ (by linarith)]
    linarith
  calc (ν.pr fun V => ¬HasTournament D' V)
      ≤ ν.pr fun V => ∃ p : Fin n × Fin n, ¬NoticesSwap D δ (toFront p.1 p.2 z • V) := ν.pr_mono fun V none =>
        not_forall.1 fun notices => none (hasTournament_of_notices (by omega) h accurate fun x y _ => notices (x, y))
    _ ≤ Fintype.card (Fin n × Fin n) * ν.pr fun U => ¬NoticesSwap D δ U := ν.pr_exists_le_card_mul_const fun p =>
        (congrArg (Law.pr · fun U => ¬NoticesSwap D δ U) (invariant fun _ => toFront p.1 p.2 z)).le
    _ ≤ n ^ 2 * ((ν.pr fun U => ¬NoticesSwap D δ U ∧ n ≤ #(seen D (2 * δ) U)) + 2 / n ^ 3) := by
        rw [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left ((ν.pr_le_add (by tauto)).trans (add_le_add le_rfl sees)) (sq_nonneg _)
    _ ≤ 1 / 40 := by linarith

/-! ## The candidates -/

/-- Eight tuples of `20 n` blocks. -/
def tuples (u : Fin (160 * n) → X) (r : Fin 8) : Tuple n X := fun i => u ⟨8 * i + r, by omega⟩

omit [MulAction (Key n) X] in
theorem iid_map_tuples (μ : Law X) : (μ.iid (Fin (160 * n))).map tuples = (μ.iid (Coordinate n)).iid (Fin 8) := by
  have injective : Function.Injective fun p : Fin 8 × Coordinate n => tuples id p.1 p.2 := fun p q same => by
    simp only [tuples, id, Fin.mk.injEq] at same
    ext <;> omega
  exact congrArg (·.map Function.curry) ((Law.pi_map_comp (fun _ => μ) injective).trans (Law.pi_uncurry _))

/-- A hint for each tuple of plaintexts and of ciphertexts, a letter, and its image under the key. -/
abbrev Guess (n : ℕ) : Type := (Fin 8 → Hint n) × (Fin 8 → Hint n) × Fin n × Fin n

variable (D' : Distinguishers n X ℤ) (ρ : Fin 8 → Key n)

/-- The key to which a guess leads. The solver's coins `ρ` relabel the eight tournaments. -/
def guessKey (plain cipher : Fin 8 → Tuple n X) : Guess n → Key n
  | (hints, hints', v, v') =>
    identify (fun r => games D' ((ρ r)⁻¹ • plain r) (plain r) (hints r))
      (fun r => games D' ((ρ r)⁻¹ • plain r) (cipher r) (hints' r)) v v'

/-- One candidate for each guess. -/
def tournamentCandidates (pairs : Fin (160 * n) → X × X) : List (Key n) :=
  (allOf (Guess n)).map (guessKey D' ρ (tuples fun i => (pairs i).1) (tuples fun i => (pairs i).2))

/-- Whatever the key is, some guess finds it from these plaintexts. -/
def RevealsKey (plain : Fin 8 → Tuple n X) : Prop :=
  ∀ g : Key n, ∃ guess, guessKey D' ρ plain (fun r => g • plain r) guess = g

variable {D' ρ}

theorem revealsKey_of_identifies {V : Fin 8 → Tuple n X} {Γ : Fin 8 → Games n}
    (reads : ∀ r (g : Key n), ∃ hint, games D' (V r) (g • V r) hint = relabel g (Γ r))
    (h : Identifies fun r => relabel (ρ r) (Γ r)) : RevealsKey D' ρ (ρ • V) := fun g => by
  choose hint reads using reads
  obtain ⟨v, finds⟩ := h
  refine ⟨(fun r => hint r (ρ r), fun r => hint r (g * ρ r), v, g v), ?_⟩
  simpa only [guessKey, Pi.smul_apply', ← mul_smul, inv_mul_cancel, one_smul, reads, relabel_relabel] using finds g

/-- Coins that often reveal the key give a short list. -/
theorem isShortlist_tournamentCandidates {size : ℕ} (few : Nat.card (Guess n) ≤ size)
    (often : 7 / 10 ≤ ((μ.iid (Coordinate n)).iid (Fin 8)).pr (RevealsKey D' ρ)) :
    IsShortlist μ size (tournamentCandidates D' ρ) where
  short _ := by rwa [tournamentCandidates, List.length_map, length_allOf]
  works g := by
    rw [← iid_map_tuples, Law.pr_map] at often
    refine often.trans (Law.pr_le_ex _ (fun _ => bestAgreement_nonneg ..) fun u reveals => ?_)
    obtain ⟨guess, right⟩ := reveals g
    exact (μ.pr_eq_one fun _ => rfl).ge.trans (le_bestAgreement μ g (List.mem_map.2 ⟨guess, mem_allOf _, right⟩))

/-! ## Seeing the marks gives the key -/

/-- The threshold of the scan, in units of the estimate. -/
def scanThreshold (n : ℕ) : ℕ := 2 * (9 * comparisons n + 1) + 4

/-- The number of units by which the observer's response has to move. It is polynomial in `n`. -/
def resolution (n : ℕ) : ℕ := 20 * n * scanThreshold n + 5

/-- The observer is masked, and nearly every tuple is full and has its marks seen by her. -/
structure UsuallySees (μ : Law X) (φ : Observer n X ℝ) (ε : ℝ) : Prop where
  masked : IsMasked φ
  sees : ((μ.iid (Coordinate n)).pr fun w => ¬(Full w ∧ SeesMarks φ ε w)) ≤ 2 / n ^ 3

/-- A change of units. A weaker observer only has to be measured more precisely. -/
theorem UsuallySees.scale {φ : Observer n X ℝ} {ε ε' K : ℝ} (h : UsuallySees μ φ ε)
    (nonneg : 0 ≤ K) (enough : ε' ≤ K * ε) : UsuallySees μ (fun w y => K * φ w y) ε' where
  masked := ⟨fun w y i k before => by rw [h.masked.mark w y i k before],
    fun w y i d fixes => by rw [h.masked.key w y i d fixes]⟩
  sees := le_trans (Law.pr_mono _ fun w => mt <| And.imp_right fun sees S subset many => by
    rw [← mul_sub, abs_mul, abs_of_nonneg nonneg]
    exact enough.trans (mul_le_mul_of_nonneg_left (sees S subset many) nonneg)) h.sees

/-- The whole attack, from the estimate of the observer's response and the coins `ρ`. -/
def markSolver (estimate : Observer n X ℤ) (ρ : Fin 8 → Key n) :
    (Fin (161 * n) → X × X) → Key n :=
  solver (tournamentCandidates (found estimate (scanThreshold n) estimate) ρ)

end

/-- Eight tuples that have tournaments reveal the key once they are encrypted at random. -/
theorem often_revealsKey : ∀ᶠ n in atTop, ∀ (X : Type) [MulAction (Key n) X] (D' : Distinguishers n X ℤ)
    (V : Fin 8 → Tuple n X), (∀ r, HasTournament D' (V r)) →
      9 / 10 ≤ ((unif (Key n)).iid (Fin 8)).pr fun ρ => RevealsKey D' ρ (ρ • V) := by
  filter_upwards [eventually_identifies] with n eight X _ D' V h
  choose Γ tournament reads using h
  exact (eight Γ tournament).trans (Law.pr_mono _ fun ρ => revealsKey_of_identifies (ρ := ρ) (V := V) (Γ := Γ) reads)

/-- If most tuples have a tournament, then some coins reveal the key seven times out of ten. -/
theorem exists_good_coins : ∀ᶠ n in atTop, ∀ (X : Type) [MulAction (Key n) X] (ν : Law (Tuple n X))
    (D' : Distinguishers n X ℤ), Invariant (Key n) ν → (ν.pr fun V => ¬HasTournament D' V) ≤ 1 / 40 →
      ∃ ρ, 7 / 10 ≤ (ν.iid (Fin 8)).pr (RevealsKey D' ρ) := by
  classical
  filter_upwards [often_revealsKey] with n often X _ ν D' invariant rare
  have missing : ((ν.iid (Fin 8)).pr fun V => ∃ r, ¬HasTournament D' (V r)) ≤ 1 / 5 :=
    (Law.pr_exists_le_card_mul_const _ fun r =>
      (Law.pr_pi_apply (fun _ => ν) r fun V => ¬HasTournament D' V).trans_le rare).trans (by norm_num)
  refine (invariant.iid.exists_le_pr ((unif (Key n)).iid (Fin 8)) (RevealsKey D')).imp fun _ => le_trans ?_
  calc (7 / 10 : ℝ) ≤ (ν.iid (Fin 8)).ex fun V => if ∃ r, ¬HasTournament D' (V r) then 0 else 9 / 10 := by
        rw [Law.ex_ite]
        linarith
    _ ≤ _ := Law.ex_mono _ fun V => by
        split_ifs with h
        exacts [Law.pr_nonneg _ _, often X D' V (not_exists_not.1 h)]

theorem listed_guess {α : Type} {e : α → Tree} {n : α → ℕ} (hn : PTime e n) : Listed e fun a => Guess (n a) :=
  have hints : Listed e fun a => Fin 8 → Hint (n a) := .piConst _ (by ptime)
  hints.prod (hints.prod (by ptime))

/-- **Whoever sees the marks can find the key.** If a masked observer sees the marks of nearly all tuples, and her
response can be estimated, then the attack finds a working key three times out of five. -/
theorem markSolver_succeeds : ∀ᶠ n in atTop, ∀ (X : Type) [MulAction (Key n) X] (μ : Law X)
    (φ : Observer n X ℝ) (estimate : Observer n X ℤ),
    Invariant (Key n) μ → UsuallySees μ φ (resolution n) → (∀ w y, |estimate w y - φ w y| ≤ 2) →
      ∃ ρ, 3 / 5 ≤ recoveryRate μ (markSolver estimate ρ) := by
  obtain ⟨c, few⟩ := PBound.exists_le_pow (n := fun n : {n : ℕ // 2 ≤ n} => n.1)
    (listed_guess (n := fun n : {n : ℕ // 2 ≤ n} => n.1) PTree.self).pbound_card Subtype.property
  filter_upwards [exists_good_coins, shortlist_suffices c, eventually_ge_atTop 500]
    with n good_coins suffices' large X _ μ φ estimate invariant ⟨masked, sees⟩ accurate
  have scan (w) (h : Full w ∧ SeesMarks φ (resolution n) w) :
      n ≤ #(seen (found estimate (scanThreshold n) φ) (2 * (9 * comparisons n + 1)) w) := by
    simpa [scanThreshold] using le_card_seen (scanThreshold n) (accurate w) h.1 (by simpa [resolution] using h.2)
  have tournaments := rarely_no_tournament (D' := found estimate (scanThreshold n) estimate) large
    (ignoresMasks_found estimate (scanThreshold n) masked) (fun _ _ _ => accurate ..) invariant.iid
    ((Law.pr_mono _ fun w => mt (scan w)).trans sees)
  obtain ⟨ρ, often⟩ := good_coins X _ _ (fun g => invariant.iid (ι := Coordinate n) fun _ => g) tournaments
  exact ⟨ρ, suffices' X μ _ (isShortlist_tournamentCandidates (few ⟨n, by omega⟩) often)⟩

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ} {X : α → Type} [∀ a, Coded (X a)] [∀ a, MulAction (Key (n a)) (X a)]

@[ptime] theorem ptime_scanThreshold (hn : PTime e n) : PTime e fun a => scanThreshold (n a) := by
  unfold scanThreshold
  ptime

@[ptime] theorem ptime_resolution (hn : PTime e n) : PTime e fun a => resolution (n a) := by
  unfold resolution
  ptime

variable {D' : ∀ a, Distinguishers (n a) (X a) ℤ} {ρ : ∀ a, Fin 8 → Key (n a)}

theorem ptime_guessKey {plain cipher : ∀ a, Fin 8 → Tuple (n a) (X a)} {guess : ∀ a, Guess (n a)}
    (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (h : PDistinguishers e D') (hρ : PTime e ρ)
    (hplain : PTime e plain) (hcipher : PTime e cipher) (hguess : PTime e guess) :
    PTime e fun a => guessKey (D' a) (ρ a) (plain a) (cipher a) (guess a) := by
  simp only [guessKey]
  ptime [ptime_games]

theorem ptime_tournamentCandidates (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (h : PDistinguishers e D')
    (hρ : PTime e ρ) :
    PTime (ext e fun a => Fin (160 * n a) → X a × X a) fun p => tournamentCandidates (D' p.1) (ρ p.1) p.2 := by
  have guesses := listed_guess hn
  unfold tournamentCandidates tuples
  ptime [ptime_guessKey]

theorem ptime_markSolver {estimate : ∀ a, Observer (n a) (X a) ℤ} (hX : PAction e (fun a => Key (n a)) X)
    (hn : PTime e n) (hρ : PTime e ρ)
    (h : PTime (ext e fun a => Tuple (n a) (X a) × Shown (n a) (X a)) fun p => estimate p.1 p.2.1 p.2.2) :
    PTime (ext e fun a => Fin (161 * n a) → X a × X a) fun p => markSolver (estimate p.1) (ρ p.1) p.2 := by
  let D' (a : α) := found (estimate a) (scanThreshold (n a)) (estimate a)
  have scan : PDistinguishers e D' := pdistinguishers_found hX hn (ptime_scanThreshold hn) h
  unfold markSolver
  exact ptime_solver (candidates := fun a => tournamentCandidates (D' a) (ρ a)) hX hn
    (ptime_tournamentCandidates hX hn scan hρ)

end KeysThatCompose.Reduction
