import OneWayActions.Towers.Printed.Gaps
import OneWayActions.Actions.Transporter
import OneWayActions.OneOracle.Games
import OneWayActions.OneOracle.Eavesdropper
import OneWayActions.LinearGroups.Sizes

/-!
# A tower of Definition 6.2 gives an oracle

A printed tower of height `J` gives one of our towers, of height `2 ^ (J + 3)`: the level with `j` bits is the printed level of
about `log j - 1`. So Theorem 6.3 holds for printed towers, with the hardness `Σ ^ (1 / 7)` in place of `Σ`.
-/

noncomputable section
namespace OneWayActions.Printed
open Classical Complexity Cryptography Filter Shared

section OneTower
variable {Ω D : Type} (classes : D → Setoid Ω)

/-- The hash of a position is a chosen member of its class. A descriptor that is never drawn hides nothing. -/
@[reducible] def hashOf (μ : Law D) : RandomHash Ω :=
  ⟨D, Ω, μ, fun ω z => if ω ∈ μ.support then (Quotient.mk (classes ω) z).out else z⟩

variable {classes} {μ μ' : Law D} {given : D → Law D} {ω : D} {z z' : Ω}

theorem hash_eq_iff (mem : ω ∈ μ.support) : (hashOf classes μ).hash ω z = (hashOf classes μ).hash ω z' ↔ classes ω z z' := by
  simp only [ite_eq_left mem, Quotient.out_inj, Quotient.eq]

theorem hash_eq_iff_of_notMem (new : ω ∉ μ.support) :
    (hashOf classes μ).hash ω z = (hashOf classes μ).hash ω z' ↔ z = z' := by
  simp only [ite_eq_right new]

theorem classes_hash (mem : ω ∈ μ.support) (z : Ω) : classes ω z ((hashOf classes μ).hash ω z) := by
  simp only [ite_eq_left mem]
  exact (classes ω).symm (Quotient.mk_out z)

theorem Coupled.mem_support (coupled : Coupled classes μ μ' given) {ω' : D} (fine : ω' ∈ μ'.support)
    (coarse : ω ∈ (given ω').support) : ω ∈ μ.support :=
  coupled.marginal ▸ Law.mem_support_bind.2 ⟨ω', fine, coarse⟩

theorem Coupled.refines_hashOf (coupled : Coupled classes μ μ' given) :
    (hashOf classes μ).Refines (hashOf classes μ') given := fun ω' ω mem z z' same => by
  by_cases fine : ω' ∈ μ'.support
  · exact (hash_eq_iff (coupled.mem_support fine mem)).2 (coupled.refines ω' fine ω mem ((hash_eq_iff fine).1 same))
  · rw [(hash_eq_iff_of_notMem fine).1 same]

/-- A small maximal correlation makes the sample fair. -/
theorem CorrelationLe.isFair {ε : ℝ} (correlation : CorrelationLe μ μ' given ε) (nonneg : 0 ≤ ε) :
    IsFair μ μ' given (4 * ε) := fun f bounded => by
  have mean (ν : Law D) : (ν.cex fun ω => ((f ω - μ.ex f : ℝ) : ℂ)) = (ν.ex f - μ.ex f : ℝ) := by
    rw [Law.cex_ofReal, Law.ex_sub, Law.ex_const]
  have bound := correlation _ ((mean μ).trans (by simp))
  simp only [mean, Complex.norm_real, Real.norm_eq_abs, sq_abs] at bound
  have variance : (μ.ex fun ω => (f ω - μ.ex f) ^ 2) ≤ 4 := μ.ex_le_const fun ω => by
    have := abs_le.1 (bounded ω)
    have := abs_le.1 (μ.abs_ex_le_const bounded)
    nlinarith
  linarith [mul_le_mul_of_nonneg_left variance nonneg]

theorem ShortList.hasShortLists {θ L ε : ℝ} (lists : ShortList classes μ' given θ L ε) (coupled : Coupled classes μ μ' given) :
    (hashOf classes μ).HasShortLists (hashOf classes μ') given θ L ε := fun Φ => by
  obtain ⟨Λ, short, unlisted⟩ := lists Φ
  refine ⟨Λ, short, le_trans (Law.pr_mono_support _ ?_) unlisted⟩
  rintro ω' fine ⟨u, wins, new⟩
  refine ⟨u, wins.trans (Law.ex_mono_support _ fun ω coarse => Law.pr_mono _ fun _ vote => ⟨_, vote, ?_⟩),
    fun z mem same => new ⟨z, mem, (hash_eq_iff fine).2 same⟩⟩
  exact classes_hash (coupled.mem_support fine coarse) u

/-- A player who sees the fine classes can work out the coarse ones, so the value of a game can only grow with the level. -/
theorem Coupled.valueAtMost {E : Type} {g : Game Ω E} {v : ℝ} (coupled : Coupled classes μ μ' given)
    (value : g.ValueAtMost μ' (hashOf classes μ').hash v) : g.ValueAtMost μ (hashOf classes μ).hash v := fun encode A => by
  choose best mem le using fun ω' => (given ω').exists_mem_ex_le fun ω =>
    g.success (fun z => encode ω ((hashOf classes μ).hash ω z)) (A ω)
  refine le_trans ?_ (value (fun ω' y => encode (best ω') ((hashOf classes μ).hash (best ω') y)) fun ω' => A (best ω'))
  conv_lhs => rw [← show (μ'.bind given).ex = μ.ex from congrArg Law.ex coupled.marginal]
  refine Law.ex_mono_support _ fun ω' fine => (le ω').trans_eq (congrArg (g.success · _) (funext fun z => ?_))
  exact congrArg _ ((hash_eq_iff (coupled.mem_support fine (mem ω'))).2
    (coupled.refines ω' fine _ (mem ω') (classes_hash fine z)))

/-! ## The levels -/

/-- The printed level that serves for `j` bits. -/
def levelFor (J j : ℕ) : ℕ := min J (max 1 (Nat.clog 2 j - 1))

variable {J j j' : ℕ}

theorem le_two_mul_pow (low : levelFor J j < J) : j ≤ 2 * 2 ^ levelFor J j :=
  (Nat.le_pow_clog one_lt_two j).trans
    ((Nat.pow_le_pow_right two_pos (by unfold levelFor at *; omega)).trans_eq (pow_succ' 2 _))

theorem le_eight_mul_pow (low : j ≤ 2 ^ (J + 3)) : j ≤ 8 * 2 ^ levelFor J j := by
  rcases (show levelFor J j ≤ J from min_le_left _ _).eq_or_lt with top | below
  · rw [top]
    rw [pow_add] at low
    omega
  · have := le_two_mul_pow below
    omega

theorem levelFor_lt (height : 2 ≤ J) (apart : 8 * (j + 1) ≤ j') (low : j' ≤ 2 ^ (J + 3)) : levelFor J j < levelFor J j' := by
  rw [pow_add] at low
  have below : Nat.clog 2 j ≤ J := (Nat.clog_le_iff_le_pow one_lt_two).2 (by omega)
  have power := apart.trans (Nat.le_pow_clog one_lt_two j')
  obtain ⟨a, eq⟩ : ∃ a, Nat.clog 2 j' = a + 3 := Nat.exists_eq_add_of_le' <| by
    by_contra! few
    have := Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ few)
    omega
  rw [eq, pow_add] at power
  have : Nat.clog 2 j ≤ a := (Nat.clog_le_iff_le_pow one_lt_two).2 (by omega)
  unfold levelFor
  omega

theorem errorAt_le {c i k : ℕ} (large : 100 ≤ c) (le : k ≤ 8 * 2 ^ i) : errorAt c i ≤ 1 / 2 ^ k :=
  one_div_le_one_div_of_le (by positivity) <| pow_le_pow_right₀ one_le_two <|
    le.trans (Nat.mul_le_mul_right _ (by omega))

variable {c₀ : ℝ} {c : ℕ} {L : Type} [Group L] [MulAction Lᵐᵒᵖ Ω] {Cl : Set (Subgroup L)} {level : ℕ → Law D}
  {given : ℕ → ℕ → D → Law D}

theorem IsTower.levelFor_mem (tower : IsTower c₀ c Cl J classes level given) (j : ℕ) : 1 ≤ levelFor J j ∧ levelFor J j ≤ J := by
  have := tower.height
  unfold levelFor
  omega

/-- **A tower of Definition 6.2 gives one of ours.** -/
@[reducible] def IsTower.toTower (tower : IsTower c₀ c Cl J classes level given) (large : 100 ≤ c) : Tower Ω where
  level j := hashOf classes (level (levelFor J j))
  height := 2 ^ (J + 3)
  loss := ⌈c₀ * Real.logb 2 (Nat.card Ω)⌉₊ + 384
  separates j low z z' ne := by
    obtain ⟨one, top⟩ := tower.levelFor_mem j
    refine le_trans (Law.pr_mono_support _ fun ω mem same => ?_)
      ((tower.universality _ one top ⊥ tower.bot_mem 1 z z').trans (errorAt_le large (le_eight_mul_pow low)))
    exact ⟨1, one_mem _, by simpa using (hash_eq_iff mem).1 same, by simpa using ne⟩
  nested j j' g gap apart low := by
    obtain ⟨one, -⟩ := tower.levelFor_mem j
    obtain ⟨-, top⟩ := tower.levelFor_mem j'
    have lt := levelFor_lt tower.height apart low
    have coupled := tower.coupled _ _ one lt top
    have tiny : errorAt c (levelFor J j') ≤ 1 / 2 ^ (3 * g) := errorAt_le large (le_trans (by omega) (le_eight_mul_pow low))
    have fair := (tower.correlation _ _ one lt top).isFair errorAt_pos.le
    have ceiling := Nat.le_ceil (c₀ * Real.logb 2 (Nat.card Ω))
    generalize ⌈c₀ * Real.logb 2 (Nat.card Ω)⌉₊ = N at ceiling ⊢
    have nonneg : (0 : ℝ) ≤ N := N.cast_nonneg
    refine ⟨_, coupled.refines_hashOf, fair.mono ?_, fun θ pos share => ?_⟩
    · rw [div_eq_mul_one_div]
      push_cast
      exact mul_le_mul (by linarith) tiny errorAt_pos.le (by linarith)
    have covered : 1 / 2 ^ (2 ^ levelFor J j + 1) ≤ θ := by
      refine (pow_le_pow_iff_left₀ (by positivity) pos.le two_ne_zero).1 ?_
      have power : (2 : ℝ) ^ j ≤ (2 ^ (2 ^ levelFor J j + 1)) ^ 2 := by
        have := le_two_mul_pow (lt.trans_le top)
        rw [← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by omega)
      rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left power (sq_nonneg θ)]
    refine (((tower.shortList _ _ one lt top θ covered).hasShortLists coupled).noFalseWinner coupled.refines_hashOf fair
      pos).mono (by positivity) fun le_one => ?_
    have root : errorAt c (levelFor J j') ^ (1 / 3 : ℝ) ≤ 1 / 2 ^ g := by
      refine (Real.rpow_le_rpow errorAt_pos.le tiny (by norm_num)).trans_eq ?_
      rw [pow_mul', ← one_div_pow, one_div (3 : ℝ)]
      exact Real.pow_rpow_inv_natCast (n := 3) (by positivity) three_ne_zero
    have once : errorAt c (levelFor J j') ≤ 1 / 2 ^ g :=
      tiny.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
    have cube : 1 / θ ^ 3 ≤ 1 / θ ^ 4 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one pos.le le_one (by norm_num))
    calc _ ≤ N / θ ^ 4 * (1 / 2 ^ g) + 384 * (1 / θ ^ 4 * (1 / 2 ^ g)) := by
          refine add_le_add (mul_le_mul (by gcongr) root (Real.rpow_nonneg errorAt_pos.le _) (by positivity)) ?_
          rw [show 24 / θ * (4 * errorAt c (levelFor J j')) / (θ / 2) ^ 2 =
            384 * (1 / θ ^ 3 * errorAt c (levelFor J j')) by field_simp; ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul cube once errorAt_pos.le (by positivity)) (by norm_num)
      _ = _ := by push_cast; field_simp

variable (tower : IsTower c₀ c Cl J classes level given) (large : 100 ≤ c)

/-- The action from the right, as an action of the opposite group from the left, passes to the quotients. -/
theorem IsTower.invariant_toTower : (tower.toTower large).Invariant Lᵐᵒᵖ := fun j ω m z z' same => by
  by_cases mem : ω ∈ (level (levelFor J j)).support
  · exact (hash_eq_iff mem).2 (tower.invariant ω z z' m.unop ((hash_eq_iff mem).1 same))
  · rw [(hash_eq_iff_of_notMem mem).1 same]

/-- (Universality) is more than a vote needs to invert the action. -/
theorem IsTower.misses_toTower {H : Subgroup Lᵐᵒᵖ} (easy : H.unop ∈ Cl) : (tower.toTower large).Misses H := fun j _ _ z z' => by
  obtain ⟨one, top⟩ := tower.levelFor_mem j
  have quarter : errorAt c (levelFor J j) ≤ 1 / 2 ^ 2 :=
    errorAt_le large (by have := Nat.one_le_two_pow (n := levelFor J j); omega)
  refine le_trans (Law.pr_mono_support _ ?_) ((tower.universality _ one top _ easy 1 z z').trans (quarter.trans (by norm_num)))
  rintro ω mem ⟨h, inside, same, ne⟩
  exact ⟨h.unop, inside, by simpa using (hash_eq_iff mem).1 same, by simpa using ne⟩

/-- The value at the top level bounds the value at every level. -/
theorem IsTower.valueAtMost_toTower {E : Type} {g : Game Ω E} {v : ℝ}
    (value : g.ValueAtMost (level J) (hashOf classes (level J)).hash v) (j : ℕ) :
    g.ValueAtMost ((tower.toTower large).level j).keys ((tower.toTower large).level j).hash v := by
  obtain ⟨one, top⟩ := tower.levelFor_mem j
  change g.ValueAtMost (level (levelFor J j)) (hashOf classes (level (levelFor J j))).hash v
  rcases top.eq_or_lt with eq | lt
  · rwa [eq]
  · exact (tower.coupled _ _ one lt le_rfl).valueAtMost value

end OneTower

/-- A single position has a tower of any height. This serves for the parameters outside the paper's set `𝒩`. -/
theorem isTower_unit (c₀ : ℝ) (c : ℕ) {J : ℕ} (height : 2 ≤ J) :
    IsTower c₀ c ({⊥} : Set (Subgroup Unit)) J (fun _ : Unit => (⊤ : Setoid Unit)) (fun _ => .pure ()) fun _ _ _ => .pure () where
  height := height
  bot_mem := rfl
  invariant _ _ _ _ _ := trivial
  coupled _ _ _ _ _ := ⟨rfl, fun _ _ _ _ => le_rfl⟩
  universality _ _ _ _ _ _ _ _ := (Law.pr_eq_zero _ fun _ ⟨_, _, _, ne⟩ => ne rfl).trans_le errorAt_pos.le
  conditional _ _ _ _ _ _ _ _ _ apart := absurd trivial apart
  correlation _ _ _ _ _ f zero := by
    simp only [Law.ex_pure, zero, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg errorAt_pos.le (sq_nonneg _)
  shortList j _ _ _ _ θ low Φ := by
    have pos : 0 < θ := lt_of_lt_of_le (by positivity) low
    rcases le_or_gt θ 1 with small | big
    · refine ⟨{()}, ?_, (Law.pr_eq_zero _ fun _ ⟨_, _, new⟩ => new () (Finset.mem_singleton_self _) trivial).trans_le (by simp)⟩
      rw [Finset.card_singleton, Nat.cast_one, le_div_iff₀ pos]
      linarith
    · exact ⟨∅, by simpa using by positivity, (Law.pr_eq_zero _ fun _ ⟨_, heavy, _⟩ =>
        big.not_ge (heavy.trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _))).trans_le (by simp)⟩

/-! ## A tower for every parameter -/

variable {c₀ : ℝ} {c b : ℕ} {L Ω D : ℕ → Type} [∀ n, Group (L n)] [∀ n, MulAction (L n)ᵐᵒᵖ (Ω n)] [∀ n, Finite (Ω n)]
  {Cl : ∀ n, Set (Subgroup (L n))} {J : ℕ → ℕ} {classes : ∀ n, D n → Setoid (Ω n)} {level : ∀ n, ℕ → Law (D n)}
  {given : ∀ n, ℕ → ℕ → D n → Law (D n)} (tower : ∀ n, IsTower c₀ c (Cl n) (J n) (classes n) (level n) (given n))
  (large : 100 ≤ c) (short : ∀ n, Nat.card (Ω n) ≤ 2 ^ (n ^ b + b))

/-- The towers of a family with positions of polynomial length. -/
@[reducible] def towers : Towers Ω :=
  LinearGroups.towersOf (fun n => (tower n).toTower large) (fun n => n ^ b + b) short <|
    (show PolyBounded fun n => n ^ b + b + (⌈c₀⌉₊ * (n ^ b + b) + 384) by fun_prop).mono fun n => by
      refine Nat.add_le_add_left (Nat.add_le_add_right (Nat.ceil_le.2 ?_) _) _
      rcases Nat.eq_zero_or_pos (Nat.card (Ω n)) with empty | pos
      · rw [empty, Nat.cast_zero, Real.logb_zero, mul_zero]
        exact Nat.cast_nonneg _
      have lower : 0 ≤ Real.logb 2 (Nat.card (Ω n)) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 pos)
      have upper : Real.logb 2 (Nat.card (Ω n)) ≤ (n ^ b + b : ℕ) := by
        rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 pos), Real.rpow_natCast]
        exact_mod_cast short n
      rw [Nat.cast_mul]
      exact mul_le_mul (Nat.le_ceil _) upper lower (Nat.cast_nonneg _)

variable {S : ℕ → ℝ}

/-- Printed towers of height `⌈log log Σ⌉ + 1` are high enough for the hardness `Σ ^ (1 / 7)`. -/
theorem resists (superpolynomial : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ S n)
    (height : ∀ᶠ n in atTop, J n = ⌈Real.logb 2 (Real.logb 2 (S n))⌉₊ + 1) :
    (towers tower large short).Resists fun n => S n ^ (1 / 7 : ℝ) where
  superpolynomial k := (superpolynomial (k * 7)).mono fun n le => by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) le (by norm_num))
    rw [pow_mul, one_div (7 : ℝ)]
    exact (Real.pow_rpow_inv_natCast (n := 7) (by positivity) (by norm_num)).symm
  high := by
    filter_upwards [height, superpolynomial 1, eventually_ge_atTop 2] with n height le two
    have big : 2 ≤ S n := le_trans (by simpa using two) le
    have log : 0 < Real.logb 2 (S n) := Real.logb_pos one_lt_two (by linarith)
    have bits : Real.logb 2 (S n) ≤ 2 ^ ⌈Real.logb 2 (Real.logb 2 (S n))⌉₊ := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow one_lt_two log).1 (Nat.le_ceil _)
    change (S n ^ (1 / 7 : ℝ)) ^ 101 ≤ 2 ^ 2 ^ (J n + 3)
    rw [← Real.rpow_logb two_pos (by norm_num) (show 0 < S n by linarith), ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [height]
    push_cast
    rw [pow_add, pow_add]
    linarith

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)]

/-- The actions that are induced from those of the groups `L n` on the encodings. -/
@[reducible] def blueprints (nth : ∀ n, Blueprint (L n)ᵐᵒᵖ (G n) (Ω n)) (elements : HasShortElements G) :
    Blueprints (towers tower large short) (fun n => (L n)ᵐᵒᵖ) G :=
  ⟨nth, fun n => (tower n).invariant_toTower large, elements⟩

/-- **Theorem 6.3 for printed towers, with the hardness `Σ ^ (1 / 7)`.** Let `v n` bound the values of some games at the top level.
Then some oracle computes a given function, injective encodings and the induced actions, breaks every protocol, inverts the
actions within every subgroup whose conjugates meet `L n` in members of `Cl n`, and lets no small circuit exceed the value of a
game by much. The positions may be written in any way. -/
theorem exists_oracle [∀ n, Coded (Ω n)] (superpolynomial : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ S n)
    (height : ∀ᶠ n in atTop, J n = ⌈Real.logb 2 (Real.logb 2 (S n))⌉₊ + 1)
    (nth : ∀ n, Blueprint (L n)ᵐᵒᵖ (G n) (Ω n)) (elements : HasShortElements G) {ι : ℕ → Type} [∀ n, Finite (ι n)]
    (game : ∀ n, ι n → Game (Ω n) (Str ((towers tower large short).length n))) {size : ℕ → ℕ} (poly : PolyBounded size)
    (few : ∀ n, Nat.card (ι n) ≤ 2 ^ size n) (fits : ∀ n i, (game n i).Fits (size n)) {v : ℕ → ℝ}
    (value : ∀ᶠ n in atTop, ∀ i, (game n i).ValueAtMost (level n (J n)) (hashOf (classes n) (level n (J n))).hash (v n))
    (function : Oracle) :
    ∃ w : (towers tower large short).hashing.World,
      let A := (blueprints tower large short nth elements).action w
      w.oracle.Computes function ∧
      (w.oracle.Efficient ((towers tower large short).encode w) ∧ ∀ n, ((towers tower large short).encode w n).Injective) ∧
      Action.IsEfficient w.oracle A ∧ w.oracle.BreaksEveryProtocol ∧
      (Action.InvertsWithin w.oracle A fun n H =>
        ∀ t, (H.comap ((MulAut.conj t).toMonoidHom.comp (nth n).embed)).unop ∈ Cl n) ∧
      ∀ᶠ n in atTop, ∀ i C, w.oracle.HasCircuit (S n ^ (1 / 7 : ℝ)) C →
        (game n i).success ((towers tower large short).encode w n) C ≤ v n + 1 / (4 * S n ^ (1 / 7 : ℝ)) := by
  have inverts := (blueprints tower large short nth elements).eventually_invertsWithin
    (C := fun n H => ∀ t, (H.comap ((MulAut.conj t).toMonoidHom.comp (nth n).embed)).unop ∈ Cl n)
    fun n H easy t K sub j pos low z z' => le_trans (Law.pr_mono _ fun _ ⟨h, mem, rest⟩ => ⟨h, sub h mem, rest⟩)
      ((tower n).misses_toTower large (easy t) j pos low z z')
  have hard := (resists tower large short superpolynomial height).eventually_hard game poly few fits
    (value.mono fun n top i j _ => (tower n).valueAtMost_toTower large (top i) j)
  have encodes := (towers tower large short).eventually_encodes (α := Σ n, Ω n) PTime.self.sigmaFst
    (bounded_str ((towers tower large short).ptime_length PTime.self.sigmaFst)) Sigma.snd fun _ y => y
  exact ((Hashing.eventually_computes_fixed function (.const Bool)).and <|
    (encodes.mono fun w computes => ⟨computes, (towers tower large short).encode_injective w⟩).and <|
    (blueprints tower large short nth elements).eventually_efficient.and <|
    (Hashing.eventually_breaks (towers tower large short).predictable).and <| inverts.and hard).exists

end OneWayActions.Printed
