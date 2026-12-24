import PlainMinRank.Attackers.Budget
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Limits

/-! # The three levels of hardness ignore polynomial losses -/

noncomputable section
namespace PlainMinRank
open Filter Cryptography

theorem eventually_pow_le_two_pow_log_sq (c : ℕ) : ∀ᶠ n : ℕ in atTop, c < Nat.log 2 n ∧ n ^ c ≤ 2 ^ Nat.log 2 n ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 ^ (c + 1))] with n hn
  have large := Nat.le_log_of_pow_le one_lt_two hn
  refine ⟨large, (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le c).trans ?_⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by rw [Nat.succ_mul]; nlinarith)

instance Growth.isStandard : ∀ level : Growth, level.holds.IsStandard
  | .polynomial => inferInstanceAs (Level.IsStandard Polynomially)
  | .subexponential => inferInstanceAs (Level.IsStandard Subexponentially)
  | .quasiPolynomial =>
    { of_reduces := fun h ⟨c, hc⟩ j => by
        filter_upwards [h (j + 2), hc, eventually_pow_le_two_pow_log_sq c] with n h hc ⟨large, poly⟩
        have pos : 0 < Nat.log 2 n := by omega
        refine hc _ _ (Nat.two_pow_pos _) ?_ h
        rcases le_total (2 ^ Nat.log 2 n ^ j) n with le | le
        · rw [max_eq_right le]
          exact poly.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right pos (by omega)))
        · rw [max_eq_left le, ← pow_mul, pow_add]
          exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by nlinarith))
      and := fun h h' _ _ j => Eventually.and (h j) (h' j)
      comp := fun {_ k c} h hP large j => by
        filter_upwards [(tendsto_of_le_pow large).eventually (Eventually.and (h (2 * j)) (eventually_pow_le_two_pow_log_sq c)),
          large] with n ⟨h, _, poly⟩ large
        refine hP.of_le h (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left ((Nat.log_mono_right (large.trans poly)).trans (Nat.log_pow one_lt_two _).le) j
      of_exponential := fun h hP j => by
        filter_upwards [h, eventually_exists_log j 0] with n h ⟨l, _, above, below⟩
        refine hP.of_le h (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos (le_trans ?_ below))
        exact Nat.pow_le_pow_left ((Nat.log_mono_right above).trans (Nat.log_pow one_lt_two _).le) j
      polynomially := fun h hP c => by
        filter_upwards [h 2, eventually_pow_le_two_pow_log_sq c, eventually_gt_atTop 0] with n h poly pos
        exact hP.of_le h (Nat.pow_pos pos) poly.2 }

/-- The claim `P` holds for this budget and for all that are less demanding. -/
def UpTo (P : Budget → Prop) (t S : ℕ) (ε : ℝ) : Prop := ∀ S' ε', 0 < S' → S' ≤ S → ε ≤ ε' → P ⟨t, S', ε'⟩

theorem monotonic_upTo (P : Budget → Prop) : Monotonic (UpTo P) :=
  fun _ _ _ _ _ h hS hε S' ε' pos hS' hε' => h S' ε' pos (hS'.trans hS) (hε.trans hε')

namespace Growth
variable {level : Growth} {P : ℕ → ℕ → ℝ → Prop}

/-- The budgets of a level of hardness. -/
def budgets (level : Growth) : Filter Budget where
  sets := {P | level.holds (UpTo (· ∈ P))}
  univ_sets := Level.of_exponential (L := level.holds) (.of_forall fun _ _ _ _ _ _ => trivial) (monotonic_upTo _)
  sets_of_superset h sub := Level.imp (L := level.holds) h (monotonic_upTo _)
    (.of_forall fun _ _ _ h S ε pos hS hε => sub (h S ε pos hS hε))
  inter_sets h h' := Level.imp (L := level.holds) (Level.and (L := level.holds) h h' (monotonic_upTo _) (monotonic_upTo _))
    ((monotonic_upTo _).and (monotonic_upTo _)) (.of_forall fun _ _ _ h S ε pos hS hε => ⟨h.1 S ε pos hS hε, h.2 S ε pos hS hε⟩)

theorem eventually_budgets {P : Budget → Prop} : (∀ᶠ x in level.budgets, P x) ↔ level.holds (UpTo P) := Iff.rfl

theorem holds_of_eventually (h : ∀ᶠ x in level.budgets, P x.t x.S x.ε) : level.holds P :=
  Level.of_reduces (eventually_budgets.1 h) ⟨1, .of_forall fun t S T pos le h =>
    have le : S ≤ T := (le_max_left S t).trans (by simpa using le)
    h S _ pos le (one_div_natCast_le pos le)⟩

theorem eventually_of_holds (h : level.holds P) (mono : Monotonic P) : ∀ᶠ x in level.budgets, P x.t x.S x.ε :=
  eventually_budgets.2 (Level.imp h mono (.of_forall fun _ _ _ h _ _ _ hS hε => mono h hS hε))

instance (level : Growth) : Lossy level.budgets :=
  have square {t S T : ℕ} (le : max S t ^ 2 ≤ T) : t * S ≤ T :=
    (Nat.mul_le_mul (le_max_right S t) (le_max_left S t)).trans (pow_two (max S t) ▸ le)
  { large := fun n => eventually_budgets.2 <|
      Level.of_exponential ((eventually_ge_atTop n).mono fun _ h _ _ _ _ _ => h) (monotonic_upTo _)
    pos := eventually_budgets.2 <|
      Level.of_exponential (.of_forall fun _ _ _ pos _ hε => ⟨pos, lt_of_lt_of_le (by positivity) hε⟩) (monotonic_upTo _)
    enlarge_one := fun h => eventually_budgets.2 <| Level.of_reduces (eventually_budgets.1 h)
      ⟨2, (eventually_gt_atTop 0).mono fun t ht S T pos le h S' ε' pos' hS hε =>
        h _ _ (Nat.mul_pos ht pos') ((Nat.mul_le_mul_left t hS).trans (square le))
          ((one_div_natCast_le pos ((Nat.le_mul_of_pos_left S ht).trans (square le))).trans hε)⟩
    absorb_le := fun {P} loss positive small h => eventually_budgets.2 <| Level.of_reduces (eventually_budgets.1 h)
      ⟨2, (eventually_gt_atTop 0).mono fun t ht S T pos le h S' ε' pos' hS hε => by
        have positive' : (0 : ℝ) < loss t := Nat.cast_pos.2 (positive t)
        have : P ⟨t, S', loss t * (ε' / loss t)⟩ := h S' _ pos' (hS.trans ((Nat.le_mul_of_pos_left S ht).trans (square le))) <|
          calc (1 / T : ℝ) ≤ 1 / (loss t * S : ℕ) :=
                one_div_natCast_le (Nat.mul_pos (positive t) pos) ((Nat.mul_le_mul_right S (small t ht)).trans (square le))
            _ = 1 / S / loss t := by rw [Nat.cast_mul, div_div, mul_comm]
            _ ≤ ε' / loss t := by gcongr
        rwa [mul_div_cancel₀ _ positive'.ne'] at this⟩ }

/-- A hard problem is hard at all sizes from `t ^ (1 / (c + 1))` on, with the budget of the size `t`. -/
theorem at_all_sizes (h : level.holds P) (mono : Monotonic P) (c : ℕ) :
    ∀ᶠ x in level.budgets, ∀ n, x.t ≤ n ^ (c + 1) → P n x.S x.ε := by
  have (t : ℕ) : Nonempty {n // t ≤ n ^ (c + 1)} := ⟨t, Nat.le_self_pow c.succ_ne_zero t⟩
  have all := Level.forall_of_seq (L := level.holds) (I := fun t => {n // t ≤ n ^ (c + 1)}) (P := fun _ n => P n.1)
    (fun n => Level.comp h mono (.of_forall fun t => (n t).2)) fun _ => mono.comp _
  exact (eventually_of_holds all fun _ _ _ _ _ h hS hε n => mono (h n) hS hε).mono fun _ h n hn => h ⟨n, hn⟩

/-- The same, from the unit of size on. -/
theorem from_unit (h : level.holds P) (mono : Monotonic P) {B : ℕ} (hB : 0 < B) :
    ∀ᶠ x in level.budgets, ∀ n, unit B x.t ≤ n → P n x.S x.ε := by
  filter_upwards [at_all_sizes h mono B, Lossy.le_unit_pow level.budgets hB] with x h le n hn
  exact h n (le.trans (Nat.pow_le_pow_left hn _))

theorem small (level : Growth) {B : ℕ} (hB : 0 < B) : ∀ᶠ x in level.budgets, 1 / 2 ^ unit B x.t ≤ x.ε :=
  (from_unit (level := level) (Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)) (monotonic_le _) hB).mono
    fun _ h => h _ le_rfl

theorem isRegime (level : Growth) (𝒞 : Circuits) {B : ℕ} (hB : 0 < B) : Regime (𝒞.regime B level.budgets) :=
  𝒞.isRegime hB (level.small hB)

end Growth

open Complexity in
/-- A hard problem whose instances have polynomial length is hard in each regime of its level, at every size `q ^ n`. -/
theorem Hard.in_regime {𝒞 : Circuits} {level : Growth} {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Bits (X n)]
    [∀ n, LinearBits (X n)] [∀ n, Finite (X n)] {μ : ∀ n, Law (X n)} (hard : Hard 𝒞 level μ) (c : ℕ)
    (short : ∀ᶠ n in atTop, len (X n) ≤ n ^ c) {B n : ℕ} (hB : 0 < B) (hn : 0 < n) :
    ∀ᶠ s in 𝒞.regime B level.budgets, s.tests.Near s.ε (μ (s.q ^ n)) (unif _) := by
  obtain ⟨n₀, short⟩ := eventually_atTop.1 short
  refine Circuits.eventually_regime.2 ?_
  filter_upwards [Lossy.enlarge (n * c + 1) (Growth.from_unit hard (fun _ _ _ _ _ => Circuits.Indist.mono) hB),
    Lossy.large_unit level.budgets hB n₀, Lossy.large (f := level.budgets) 28, Lossy.pos (f := level.budgets)]
    with x hard large ht pos
  have ge : unit B x.t ≤ unit B x.t ^ n := Nat.le_self_pow hn.ne' _
  have size : len (X (unit B x.t ^ n)) ≤ x.t ^ (n * c) :=
    (short _ (large.trans ge)).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_left (unit_le B (by omega)) _)
  have one : 0 < x.t ^ (n * c) := Nat.pow_pos (by omega)
  exact Circuits.Indist.near (hard _ ge) pos.2.le (Nat.mul_le_mul_right _ (by rw [pow_succ]; nlinarith))

theorem Hard.atPowersOfTwo {𝒞 : Circuits} {level : Growth} {X : ℕ → Type} [∀ n, Complexity.Bits (X n)] [∀ n, Finite (X n)]
    [∀ n, Nonempty (X n)] {μ : ∀ n, Law (X n)} (hard : Hard 𝒞 level μ) : HardAtPowersOfTwo 𝒞 level μ :=
  Growth.holds_of_eventually <| (Growth.from_unit hard (fun _ _ _ _ _ h => Circuits.Indist.mono h) one_pos).mono fun _ h =>
    h _ (by rw [unit, Nat.div_one])

open Complexity in
/-- The unit of size is a power of two, so a regime sees no other sizes. -/
theorem HardAtPowersOfTwo.in_regime {𝒞 : Circuits} {level : Growth} {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Bits (X n)]
    [∀ n, LinearBits (X n)] [∀ n, Finite (X n)] {μ : ∀ n, Law (X n)} (hard : HardAtPowersOfTwo 𝒞 level μ) (c : ℕ)
    (short : ∀ᶠ n in atTop, len (X n) ≤ n ^ c) {B n : ℕ} (hB : 0 < B) (hn : 0 < n) :
    ∀ᶠ s in 𝒞.regime B level.budgets, s.tests.Near s.ε (μ (s.q ^ n)) (unif _) := by
  have rounded : Tendsto (fun n => 2 ^ Nat.log 2 n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (Nat.tendsto_log_atTop one_lt_two)
  have short : ∀ᶠ n in atTop, len (X (2 ^ Nat.log 2 n)) ≤ n ^ c := by
    filter_upwards [rounded.eventually short, eventually_gt_atTop 0] with n short pos
    exact short.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos.ne') c)
  filter_upwards [Hard.in_regime hard c short hB hn, (level.isRegime 𝒞 hB).power_of_two] with s near ⟨N, hN⟩
  have same : 2 ^ Nat.log 2 (s.q ^ n) = s.q ^ n := by rw [hN, ← pow_mul, Nat.log_pow one_lt_two]
  exact (congrArg (fun m => s.tests.Near s.ε (μ m) (unif _)) same).mp near

end PlainMinRank
