import SemiHonest.Decomposable.Perfect
import SemiHonest.Deterministic.Asymptotics
import SemiHonest.NoOracle.NeverHurts

/-!
# On small tables, privacy becomes perfect (Section 8.9)

A protocol with the oracle leads to a way of cutting up the table at random, which separates any two adjacent cells with a
probability below every inverse polynomial. So on polynomially many cells, some outcome of the coins separates none of them. If
these cells are the whole table, it is decomposable. This recovers the theorem of Mahmoody, Maji and Prabhakaran.
-/

namespace SemiHonest
open Classical Cryptography Shared Filter Deterministic

/-- The union bound, on the part of the table that has the rows `a x` and the columns `b y`. -/
theorem Deterministic.CutsUp.exists_perfect {X Y O A B : Type} [Finite A] [Finite B] {f : X → Y → O} {bits : ℕ} {δ : ℝ} {μ}
    (cuts : CutsUp .univ f bits δ μ) (a : A → X) (b : B → Y) (nonneg : 0 ≤ δ) (small : Nat.card (A × B) ^ 2 * δ < 1) :
    ∃ Q : Protocol A B O O, Q.Perfect (fun x y => f (a x) (b y)) ∧ Q.messages ≤ 2 * bits + 1 := by
  have := Fintype.ofFinite (A × B)
  obtain ⟨T, mem, none⟩ := μ.exists_not_of_pr_lt_one ((μ.pr_exists_le_card_mul_const
    fun p : (A × B) × A × B => cuts.pr_leaks_le nonneg (p.1.map a b, p.2.map a b)).trans_lt
      (by rwa [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← sq, Nat.cast_pow]))
  have together (i x y x' y') (adjacent : Adjacent .univ f i (a x, b y) (a x', b y')) :
      (T.comap a b).transcript x y = (T.comap a b).transcript x' y' := by
    simpa using not_not.1 fun split => none ⟨((x, y), x', y'), ⟨i, adjacent⟩, split⟩
  have safe : CutsSafely (fun x y => f (a x) (b y)) .univ .univ (T.comap a b) :=
    ⟨fun x _ y _ => by simpa using cuts.computes T mem (a x, b y) trivial,
      fun _ _ _ _ _ _ equal => together true _ _ _ _ ⟨trivial, trivial, rfl, equal⟩,
      fun _ _ _ _ _ _ equal => together false _ _ _ _ ⟨trivial, trivial, rfl, equal⟩⟩
  have few := (T.cost_comap a b).trans_le (cuts.cost T mem)
  exact safe.exists_perfect.imp fun Q h => ⟨h.1, by omega⟩

variable {X Y O : ℕ → Type} {f : ∀ κ, X κ → Y κ → O κ}

/-- Every part of the table that has polynomially many cells has a perfectly private protocol, and one polynomial `R` bounds the
number of messages for all of them. -/
theorem ComputesPrivately.perfect_on_small {P} (h : ComputesPrivately P (fun _ => .univ) f f) (hX : Long X) (hY : Long Y) :
    ∃ R, PolyBounded R ∧ ∀ N, PolyBounded N → ∀ᶠ κ in atTop,
      ∀ (A B : Type) [Finite A] [Finite B] (a : A → X κ) (b : B → Y κ), Nat.card (A × B) ≤ N κ →
        ∃ Q : Protocol A B (O κ) (O κ), Q.Perfect (fun x y => f κ (a x) (b y)) ∧ Q.messages ≤ R κ := by
  obtain ⟨n, hn, fits⟩ := exists_fits hX hY
  obtain ⟨C, cut⟩ := exists_public_coin
  let R κ := (P κ).messages
  have hR : PolyBounded R := h.cost.1
  refine ⟨fun κ => 2 * (30000 * (n κ * R κ ^ 2)) + 1, by fun_prop, fun N hN => ?_⟩
  have hK : PolyBounded fun κ => (2 * n κ * R κ * (N κ ^ 2 + 2)) ^ C := by fun_prop
  filter_upwards [h.eventually hK] with κ ⟨k, computes⟩ A B _ _ a b few
  have few : (Nat.card (A × B) : ℝ) ^ 2 ≤ N κ ^ 2 := by exact_mod_cast Nat.pow_le_pow_left few 2
  obtain ⟨μ, cuts⟩ := cut (δ := 1 / (N κ ^ 2 + 2)) (fits κ) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith [sq_nonneg (N κ : ℝ)]))
    (by push_cast; rw [div_div_eq_mul_div, div_one]; exact le_add_of_nonneg_right zero_le_one) computes
  exact cuts.exists_perfect a b (by positivity) (by rw [mul_one_div, div_lt_one (by positivity)]; linarith)

theorem Short.long (h : Short X) : Long X := ⟨h.1, h.2.log 2⟩

theorem decomposable_of_possible (hX : Short X) (hY : Short Y) (h : PossibleWithOracle fun κ => evaluation (f κ) (f κ)) :
    ∀ᶠ κ in atTop, Decomposable (f κ) := by
  obtain ⟨P, performs⟩ := h
  obtain ⟨R, -, perfect⟩ := (ComputesPrivately.of_performs performs).perfect_on_small hX.long hY.long
  filter_upwards [perfect _ (hX.2.mul hY.2)] with κ perfect
  obtain ⟨_, _⟩ := hX.1 κ
  obtain ⟨_, _⟩ := hY.1 κ
  obtain ⟨Q, perfect, -⟩ := perfect _ _ id id (Nat.card_prod _ _).le
  exact perfect.decomposableOn _ _

/-- For the finitely many tables that are not decomposable, any protocol will do. -/
theorem possible_of_decomposable (hX : Short X) (hY : Short Y) (h : ∀ᶠ κ in atTop, Decomposable (f κ)) :
    PossibleWithoutOracle fun κ => evaluation (f κ) (f κ) := by
  have each (κ) : ∃ Q : Protocol (X κ) (Y κ) (O κ) (O κ), Q.messages ≤ 2 * (Nat.card (X κ) + Nat.card (Y κ)) + 1 ∧
      Q.NoOracle ∧ Q.Secure (evaluation (f κ) (f κ)) 0 (if Decomposable (f κ) then 0 else 1) := by
    obtain ⟨_, ⟨x⟩⟩ := hX.1 κ
    obtain ⟨_, ⟨y⟩⟩ := hY.1 κ
    split_ifs with decomposable
    · exact decomposable.exists_perfect.imp fun _ => And.symm
    · obtain ⟨Q, ⟨no, simA, simB, -⟩, few⟩ :=
        Decomposable.exists_perfect (f := fun (_ : X κ) (_ : Y κ) => f κ x y) (.constant _ fun _ _ _ _ => rfl)
      exact ⟨Q, few, no, simA, simB, fun _ _ => ⟨.one, .one⟩⟩
  choose Q few secure using each
  exact ⟨Q, _, ((PolyBounded.const 2).mul (hX.2.add hY.2)).succ.mono few,
    Negligible.zero.of_le (h.mono fun κ h => by simp [h]), secure⟩

theorem short_iff_decomposable : ShortIffDecomposable := fun _ _ _ _ hX hY =>
  ⟨decomposable_of_possible hX hY, fun h => oracle_never_hurts _ _ _ _ _ (possible_of_decomposable hX hY h)⟩

/-! ## Different outputs -/

section
variable {X Y OA OB OA' OB' : Type} [Nonempty X] [Nonempty Y] {fA : X → Y → OA} {fB : X → Y → OB} {gA : X → Y → OA'}
  {gB : X → Y → OB'}

theorem Interchangeable.exists_perfect (h : Interchangeable fA fB gA gB) {P : Protocol X Y OA OB} (no : P.NoOracle)
    (secure : P.Secure (evaluation fA fB) 0 0) :
    ∃ Q : Protocol X Y OA' OB', Q.messages = P.messages ∧ Q.NoOracle ∧ Q.Secure (evaluation gA gB) 0 0 := by
  obtain ⟨Q, good⟩ := h.exists_protocol P
  have privacy : P.Private .univ fA fB 0 0 := by simpa using secure.toPrivate (dom := .univ)
  exact ⟨Q, good.messages, good.noOracle no, by simpa using (good.privacy privacy).toSecure (good.correct secure.toCorrect)⟩

/-- Two functions with a perfect protocol have one with at most two messages for each row and column. -/
theorem Protocol.NoOracle.exists_short_perfect [Finite X] [Finite Y] {P : Protocol X Y OA OB} (no : P.NoOracle)
    (secure : P.Secure (evaluation fA fB) 0 0) : ∃ Q : Protocol X Y OA OB,
      Q.messages ≤ 2 * (Nat.card X + Nat.card Y) + 1 ∧ Q.NoOracle ∧ Q.Secure (evaluation fA fB) 0 0 := by
  have fixed := no.secure_fix secure (1 ^ 2 * (2 * P.messages) ^ 39)
  have same := (noCore_of_protocol (P.fix no.oracle) (ε := 0) le_rfl le_rfl (by norm_num) ((P.noOracle_fix _).queriesAtMost 1)
    fixed.toCorrect (by simpa using fixed.toPrivate (dom := .univ))).interchangeable
  obtain ⟨P', -, perfect⟩ := same.exists_perfect no secure
  obtain ⟨Q', perfect, few⟩ := Decomposable.exists_perfect (Protocol.Perfect.decomposableOn perfect _ _)
  obtain ⟨Q, messages, h⟩ := same.symm.exists_perfect perfect.1 perfect.2
  exact ⟨Q, messages ▸ few, h⟩

end

theorem short_iff_perfect : ShortIffPerfect := fun X Y OA OB fA fB hX hY => by
  obtain ⟨n, hn, fits⟩ := exists_fits hX.long hY.long
  refine ⟨fun ⟨P, performs⟩ => ?_, fun h => oracle_never_hurts _ _ _ _ _ ?_⟩
  · -- The two functions are as good as their kernel, and a fine enough cut of its table separates no adjacent cells.
    obtain ⟨C, cut⟩ := exists_public_coin
    let R κ := (P κ).messages
    let N κ := Nat.card (X κ) * Nat.card (Y κ)
    have hR : PolyBounded R := performs.1.1
    have hN : PolyBounded N := hX.2.mul hY.2
    have hK : PolyBounded fun κ => (2 * n κ * R κ * (N κ ^ 2 + 2)) ^ C + (2 * R κ) ^ 39 + 100 := by fun_prop
    filter_upwards [(ComputesPrivately.of_performs performs).eventually hK] with κ ⟨k, h⟩
    obtain ⟨_, _⟩ := hX.1 κ
    obtain ⟨_, _⟩ := hY.1 κ
    have same := (noCore_of_protocol (P κ) h.one_le (Nat.le_floor (by norm_cast; gcongr; simp only [R]; omega))
      (by gcongr; norm_cast; omega) h.few h.correct h.privacy).interchangeable
    obtain ⟨P', there⟩ := same.exists_protocol (P κ)
    obtain ⟨μ, cuts⟩ := cut (P := P') (δ := 1 / (N κ ^ 2 + 2)) (fits κ) (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith [sq_nonneg (N κ : ℝ)]))
      (by rw [there.messages, div_div_eq_mul_div, div_one]; norm_cast; simp only [R]; omega)
      ⟨h.one_le, there.queries h.few, there.correct h.correct, there.privacy h.privacy⟩
    obtain ⟨Q', perfect, -⟩ := cuts.exists_perfect id id (by positivity)
      (by rw [Nat.card_prod, mul_one_div, div_lt_one (by positivity)]; exact lt_add_of_pos_right _ two_pos)
    exact (same.symm.exists_perfect perfect.1 perfect.2).imp fun _ => And.right
  · -- For the finitely many `κ` that are left, any protocol will do.
    let Good κ := ∃ P : Protocol (X κ) (Y κ) (OA κ) (OB κ), P.NoOracle ∧ P.Secure (evaluation (fA κ) (fB κ)) 0 0
    have each (κ) : ∃ Q : Protocol (X κ) (Y κ) (OA κ) (OB κ), Q.messages ≤ 2 * (Nat.card (X κ) + Nat.card (Y κ)) + 1 ∧
        Q.NoOracle ∧ Q.Secure (evaluation (fA κ) (fB κ)) 0 (if Good κ then 0 else 1) := by
      obtain ⟨_, ⟨x⟩⟩ := hX.1 κ
      obtain ⟨_, ⟨y⟩⟩ := hY.1 κ
      have : Nonempty (X κ) := ⟨x⟩
      have : Nonempty (Y κ) := ⟨y⟩
      split_ifs with good
      · exact good.elim fun _ h => h.1.exists_short_perfect h.2
      · obtain ⟨Q', perfect, few⟩ :=
          Decomposable.exists_perfect (f := fun (_ : X κ) (_ : Y κ) => ()) (.constant _ fun _ _ _ _ => rfl)
        obtain ⟨Q, messages, no, simA, simB, -⟩ := Interchangeable.exists_perfect
          (gA := fun _ _ => fA κ x y) (gB := fun _ _ => fB κ x y) ⟨by simp, by simp⟩ perfect.1 perfect.2
        exact ⟨Q, messages ▸ few, no, simA, simB, fun _ _ => ⟨.one, .one⟩⟩
    choose Q few secure using each
    exact ⟨Q, _, ((PolyBounded.const 2).mul (hX.2.add hY.2)).succ.mono few,
      Negligible.zero.of_le (h.mono fun κ h => by simp [show Good κ from h]), secure⟩

end SemiHonest
