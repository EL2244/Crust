import PlainMinRank.Attackers.Circuits
import PlainMinRank.Rules.Regime
import Shared.Cryptography.Levels

/-!
# Claims up to a polynomial loss

A filter on budgets says for which size parameters, circuit sizes and advantages a claim is to hold. Each level of hardness gives
one, and so does each hypothesis "with a polynomial loss". Any such filter, with any small power of `t` as the unit `q`, is a
regime. That is how the results on regimes come back to circuits.
-/

noncomputable section
namespace PlainMinRank
open Filter Cryptography

/-- The size parameter, the size of the attacker, and the advantage that is allowed. -/
structure Budget where
  (t S : ℕ)
  ε : ℝ

/-- A filter on budgets that ignores polynomial factors, both in the size and in the advantage. -/
class Lossy (f : Filter Budget) : Prop where
  large (n : ℕ) : ∀ᶠ x in f, n ≤ x.t
  pos : ∀ᶠ x in f, 0 < x.S ∧ 0 < x.ε
  enlarge_one {P : Budget → Prop} : (∀ᶠ x in f, P x) → ∀ᶠ x in f, P ⟨x.t, x.t * x.S, x.ε⟩
  absorb_le {P : Budget → Prop} (loss : ℕ → ℕ) : (∀ t, 0 < loss t) → (∀ t, 0 < t → loss t ≤ t) →
    (∀ᶠ x in f, P ⟨x.t, x.S, loss x.t * x.ε⟩) → ∀ᶠ x in f, P x

namespace Lossy
variable {f : Filter Budget} [Lossy f] {P : Budget → Prop}

/-- A claim that holds may be used against polynomially larger circuits. -/
theorem enlarge (c : ℕ) (h : ∀ᶠ x in f, P x) : ∀ᶠ x in f, P ⟨x.t, x.t ^ c * x.S, x.ε⟩ := by
  induction c with
  | zero => simpa using h
  | succ c ih => simpa only [pow_succ, mul_assoc] using enlarge_one ih

/-- It suffices to prove a claim with a polynomially larger advantage. -/
theorem absorb (c : ℕ) (h : ∀ᶠ x in f, P ⟨x.t, x.S, (x.t ^ c : ℕ) * x.ε⟩) : ∀ᶠ x in f, P x := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    refine ih (absorb_le (max · 1) (by omega) (by omega) ?_)
    filter_upwards [h, large (f := f) 1] with x h one
    simpa only [max_eq_left one, pow_succ, Nat.cast_mul, mul_assoc] using h

theorem tendsto (f : Filter Budget) [Lossy f] : Tendsto Budget.t f atTop := tendsto_atTop.2 large

theorem large_log (f : Filter Budget) [Lossy f] (n : ℕ) : ∀ᶠ x in f, n ≤ Nat.log 2 x.t :=
  (large (2 ^ n)).mono fun _ => Nat.le_log_of_pow_le one_lt_two

end Lossy

/-- An implication that holds in every such filter holds with a polynomial loss. -/
theorem exists_polynomial_loss {H P : ℕ → ℕ → ℝ → Prop} (mono : Monotonic H)
    (h : ∀ (f : Filter Budget) [Lossy f], (∀ᶠ x in f, H x.t x.S x.ε) → ∀ᶠ x in f, P x.t x.S x.ε) :
    ∃ C₀ : ℕ, ∀ᶠ t : ℕ in atTop, ∀ S ε, 0 < S → 0 < ε → H t (t ^ C₀ * S) ε → P t S (t ^ C₀ * ε) := by
  let holds (Q : Budget → Prop) := ∀ᶠ c : ℕ in atTop, ∀ᶠ t : ℕ in atTop, ∀ S ε, 0 < S → 0 < ε → H t (t ^ c * S) ε →
    Q ⟨t, S, t ^ c * ε⟩
  have large {Q : Budget → Prop} (n : ℕ) (h : ∀ c t S ε, n < t → 0 < S → 0 < ε → H t (t ^ c * S) ε → Q ⟨t, S, t ^ c * ε⟩) :
      holds Q := .of_forall fun c => (eventually_gt_atTop n).mono fun t ht S ε => h c t S ε ht
  let f : Filter Budget :=
    { sets := {Q | holds (· ∈ Q)}
      univ_sets := large 0 fun _ _ _ _ _ _ _ _ => trivial
      sets_of_superset := fun h sub => Eventually.mono h fun _ h => h.mono fun _ h S ε hS hε hH => sub (h S ε hS hε hH)
      inter_sets := fun h h' => (Eventually.and h h').mono fun _ h => (h.1.and h.2).mono fun _ h S ε hS hε hH =>
        ⟨h.1 S ε hS hε hH, h.2 S ε hS hε hH⟩ }
  have succ {Q : ℕ → Prop} (h : ∀ᶠ c in atTop, Q (c + 1)) : ∀ᶠ c in atTop, Q c := by
    rwa [← map_add_atTop_eq_nat 1]
  have : Lossy f :=
    { large := fun n => large (Q := fun x => n ≤ x.t) n fun _ _ _ _ h _ _ _ => h.le
      pos := large (Q := fun x => 0 < x.S ∧ 0 < x.ε) 0 fun _ _ _ _ _ hS _ _ => ⟨hS, by dsimp only; positivity⟩
      enlarge_one := fun {Q} (h : holds Q) => succ <| h.mono fun c h => by
        filter_upwards [h, eventually_gt_atTop 0] with t h ht S ε hS hε hH
        have := h (t * S) (t * ε) (by positivity) (by positivity)
          (mono hH (by rw [pow_succ, mul_assoc]) (le_mul_of_one_le_left hε.le (by exact_mod_cast ht)))
        rwa [← mul_assoc, ← pow_succ] at this
      absorb_le := fun {Q} loss pos le (h : holds fun x => Q ⟨x.t, x.S, loss x.t * x.ε⟩) => succ <| h.mono fun c h => by
        filter_upwards [h, eventually_gt_atTop 0] with t h ht S ε hS hε hH
        have pos : (0 : ℝ) < loss t := Nat.cast_pos.2 (pos t)
        have : Q ⟨t, S, loss t * (t ^ c * (t / loss t * ε))⟩ := h S _ hS (by positivity)
          (mono hH (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht c.le_succ))
            (le_mul_of_one_le_left hε.le ((one_le_div pos).2 (Nat.cast_le.2 (le t ht)))))
        rwa [show loss t * (t ^ c * (t / loss t * ε)) = t ^ (c + 1) * ε by field_simp; ring] at this }
  have conclusion : holds fun x => P x.t x.S x.ε := h f <| large (Q := fun x => H x.t x.S x.ε) 0 fun c t S ε ht _ hε hH =>
    mono hH (Nat.le_mul_of_pos_left _ (Nat.pow_pos ht)) (le_mul_of_one_le_left hε.le (one_le_pow₀ (by exact_mod_cast ht)))
  exact conclusion.exists

/-! ## The unit of size -/

/-- The `B`-th root of `t`, rounded down to a power of two. -/
def unit (B t : ℕ) : ℕ := 2 ^ (Nat.log 2 t / B)

theorem unit_pos (B t : ℕ) : 0 < unit B t := Nat.two_pow_pos _

theorem unit_pow_le (B : ℕ) {t : ℕ} (ht : 0 < t) : unit B t ^ B ≤ t := by
  rw [unit, ← pow_mul]
  exact (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ _)).trans (Nat.pow_log_le_self 2 ht.ne')

theorem unit_le (B : ℕ) {t : ℕ} (ht : 0 < t) : unit B t ≤ t :=
  (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 ht.ne')

theorem Lossy.le_unit_pow (f : Filter Budget) [Lossy f] {B : ℕ} (hB : 0 < B) : ∀ᶠ x in f, x.t ≤ unit B x.t ^ (B + 1) := by
  filter_upwards [Lossy.large_log f (B * B)] with x large
  rw [unit, ← pow_mul]
  refine (Nat.lt_pow_succ_log_self one_lt_two x.t).le.trans (Nat.pow_le_pow_right two_pos ?_)
  have := (Nat.le_div_iff_mul_le hB).2 large
  have := Nat.lt_div_mul_add (a := Nat.log 2 x.t) hB
  rw [Nat.mul_succ]
  omega

theorem Lossy.large_unit (f : Filter Budget) [Lossy f] {B : ℕ} (hB : 0 < B) (n : ℕ) : ∀ᶠ x in f, n ≤ unit B x.t :=
  (Lossy.large_log f (n * B)).mono fun _ h => ((Nat.le_div_iff_mul_le hB).2 h).trans Nat.lt_two_pow_self.le

/-- The scales of the budgets in `f`, with `q` about `t ^ (1 / B)`. -/
def Circuits.regime (𝒞 : Circuits) (B : ℕ) (f : Filter Budget) : Filter Scale :=
  f.map fun x => ⟨𝒞.tests x.S, unit B x.t, x.ε⟩

theorem Circuits.eventually_regime {𝒞 : Circuits} {B : ℕ} {f : Filter Budget} {P : Scale → Prop} :
    (∀ᶠ s in 𝒞.regime B f, P s) ↔ ∀ᶠ x in f, P ⟨𝒞.tests x.S, unit B x.t, x.ε⟩ := Iff.rfl

theorem Circuits.isRegime (𝒞 : Circuits) {B : ℕ} {f : Filter Budget} [Lossy f] (hB : 0 < B)
    (small : ∀ᶠ x in f, 1 / 2 ^ unit B x.t ≤ x.ε) : Regime (𝒞.regime B f) where
  large := Lossy.large_unit f hB
  power_of_two := eventually_regime.2 (.of_forall fun _ => ⟨_, rfl⟩)
  small := small
  absorb_one {P} h := Lossy.absorb_le (P := fun x => P ⟨𝒞.tests x.S, unit B x.t, x.ε⟩) (unit B) (unit_pos B) (fun _ => unit_le B) h

end PlainMinRank
