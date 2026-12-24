import WalkingOut.ComputationalWalks
import Shared.Cryptography.OneWay.Transcripts
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Checks on computational walks

Theorem 10.3 gives oracles with a computational walk and with key agreement. Here is a set of gates with neither: if
every function is a gate, Eve computes the best guess at the key from the transcript. And with any gates, a walk of few
steps falls to luck.
-/

namespace WalkingOut.Sanity
open Complexity Cryptography Filter

/-- Every function is a gate, and costs its number of input wires. -/
def allGates : GateSet := fun surcharge _ _ => surcharge = 0

/-- One such gate computes any bit. -/
theorem one_gate_suffices {V : Type} [Bits V] [Faithful V] (E : V → Bool) : HasCircWith allGates E (len V) := by
  classical
  let wire : Fin (len V) ≃ Idx V := (Finite.equivFin (Idx V)).symm
  let written (v : V) : Str (len V) := fun i => bit (wire i) v + (0 : Str (len V)) i
  have injective : written.Injective := fun v w same => Faithful.inj <| funext fun j => by
    simpa [written, bits] using congrFun same (wire.symm j)
  refine ⟨_, le_of_eq (by simp), _, .extra 0 (len V) (Function.extend written (fun v => F2.ofBool (E v)) 0)
    (fun i => bit (wire i)) 0 .start rfl fun i => bit_mem_inputs _, fun _ => .inl (funext fun v => ?_)⟩
  exact (injective.extend_apply (fun v => F2.ofBool (E v)) 0 v).symm

/-- With these gates there is no key agreement, in any number of messages. -/
theorem no_agreement_with_all_gates (k : ℕ → ℕ) : ¬AgreementIn allGates k := by
  rintro ⟨n, P, polynomial, sizes, secure⟩
  obtain ⟨C, efficient⟩ : PolyBounded fun ℓ => n ℓ * n ℓ := by fun_prop
  have room : ∀ᶠ ℓ : ℕ in atTop, ℓ ^ C + C ≤ ℓ ^ (C + 1) ∧ 2 * (1 / (ℓ : ℝ) ^ (C + 1)) < 1 / 2 := by growth
  obtain ⟨ℓ, ⟨⟨size, -⟩, correct, secure⟩, allowed, negligible⟩ := ((sizes.and (secure (C + 1))).and room).exists
  obtain ⟨guess, succeeds⟩ := (P ℓ).exists_guess_key
  have short : len (Fin (P ℓ).messages → Str (n ℓ)) ≤ ℓ ^ (C + 1) :=
    calc _ = (P ℓ).messages * n ℓ := by simp
      _ ≤ n ℓ * n ℓ := Nat.mul_le_mul_right _ size.messages.2
      _ ≤ _ := (efficient ℓ).trans allowed
  have fails := secure _ ((one_gate_suffices fun view => F2.toBool (guess view)).mono short)
  have same : ∀ x y : F2, x = y ↔ F2.toBool x = F2.toBool y := by decide
  replace succeeds := succeeds.trans (((P ℓ).session.pr_congr fun _ => same _ _).trans_le fails)
  rw [Nat.cast_pow] at correct succeeds
  linarith

/-- So there is no computational walk either. -/
theorem no_walk_with_all_gates {R P a s c : ℕ → ℕ} (W : ∀ ℓ, WalkMaps (a ℓ) (s ℓ) (c ℓ)) :
    ¬IsComputationalWalk allGates R P W := fun walk =>
  no_agreement_with_all_gates _ (computational_walks_give_agreement _ _ _ _ _ _ W walk)

/-! ## A walk has many steps -/

section
variable {a s c R P T Z S : ℕ} {W : WalkMaps a s c} {O : GateSet} {δ ε : ℝ}

/-- The probability that End accepts after `t` random steps that lead to the last clock `T`. -/
noncomputable def luck (W : WalkMaps a s c) (T : ℕ) : ℕ → Str s → ℝ
  | 0, y => if W.atBottom y = 1 then 1 else 0
  | t + 1, y => (unif (Str c)).ex fun r => luck W T t (W.step (T - (t + 1)) (y, r))

theorem luck_nonneg (t : ℕ) (y : Str s) : 0 ≤ luck W T t y := by
  induction t generalizing y with
  | zero => unfold luck; positivity
  | succ t ih => exact Law.ex_nonneg _ _ fun _ => ih _

/-- This is a test of size `(t + 1) Z`. -/
theorem luck_is_a_test (sized : W.Sized O R P T Z) {t : ℕ} (early : t < T) {μ ν : Law (Str s)}
    (close : μ ≈[O; (t + 1) * Z, ε] ν) : |μ.ex (luck W T t) - ν.ex (luck W T t)| ≤ ε := by
  induction t generalizing μ ν with
  | zero =>
    have gap := close _ (sized.atBottom.mono (by omega))
    rwa [Law.pr_eq, Law.pr_eq] at gap
  | succ t ih =>
    have coins (π : Law (Str s)) : π.ex (luck W T (t + 1)) = _ := π.ex_comm _ _
    rw [coins, coins]
    exact Law.abs_ex_sub_le_const _ fun r => ih (by omega) <| close.map_with
      ((sized.step _ (by omega) (by omega)).comp_proj (IsProj.id.prodMk (.const r))) (le_of_eq (by ring))

/-- Random steps from the top reach the bottom with probability `p^R`. By (Step) and (Top) they also end at a string
that looks like the top, so `p^R` is as small as the errors. -/
theorem luck_is_rare (sized : W.Sized O R P T Z) (ends : W.Ends R T δ) (hides : W.Hides O R T S ε) (pos : 0 < P)
    (late : R < T) (room : R * Z ≤ S) : (1 / P : ℝ) ^ R ≤ 2 * δ + 3 * R * ε := by
  let fresh (height t : ℕ) : ℝ := (unif (Str c)).ex fun r => luck W T t (W.fresh (T - t) height r)
  let moved (height t : ℕ) : ℝ :=
    (unif (Str a)).ex fun m => (unif (Str c)).ex fun r => luck W T t (W.moved (T - t) height m r)
  have test {μ ν : Law (Str s)} {t : ℕ} (few : t < R) (close : μ ≈[O; S, ε] ν) :=
    luck_is_a_test sized (few.trans late) (close.mono ((Nat.mul_le_mul_right Z few).trans room) le_rfl)
  have step {height t : ℕ} (few : t < R) (above : 1 ≤ height) (below : height ≤ R) :
      |fresh height (t + 1) - moved height t| ≤ ε := by
    have close := test few ((hides.step (T - (t + 1)) height (by omega) (by omega) above below).map_proj IsProj.id.snd)
    rw [show T - (t + 1) + 1 = T - t by omega] at close
    simp only [Law.ex_map, ex_unif_pair, Law.ex_const] at close
    exact close
  have top {t : ℕ} (few : t < R) : |moved R t - fresh R t| ≤ ε := by
    simpa only [Law.ex_map, ex_unif_pair, Law.ex_const] using test few (hides.top (T - t) (by omega) (by omega))
  have lucky {t : ℕ} (few : t < R) : 1 / P * fresh t t ≤ moved (t + 1) t := by
    have nonneg : 0 ≤ fresh t t := Law.ex_nonneg _ _ fun _ => luck_nonneg _ _
    refine (mul_le_mul_of_nonneg_right (sized.succeeds (t + 1) (by omega) few) nonneg).trans ?_
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun m => ?_
    split_ifs with correct
    · simp [fresh, WalkMaps.moved, correct]
    · simpa using Law.ex_nonneg _ _ fun _ => luck_nonneg _ _
  have small : (1 / P : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast pos) (by positivity)
  have δ_nonneg : 0 ≤ δ := (Law.pr_nonneg _ _).trans ends.1
  have down (t : ℕ) (few : t ≤ R) : (1 / P : ℝ) ^ t - δ - t * ε ≤ fresh t t := by
    induction t with
    | zero =>
      have := ends.1
      simp only [ne_eq, Law.pr_not] at this
      have same : fresh 0 0 = (unif (Str c)).pr fun r => W.atBottom (W.fresh T 0 r) = 1 := (Law.pr_eq _ _).symm
      simp only [same, pow_zero, Nat.cast_zero, zero_mul]
      linarith
    | succ t ih =>
      have ε_nonneg : 0 ≤ ε := (abs_nonneg _).trans (top few)
      have before := mul_le_mul_of_nonneg_left (ih (by omega)) (show (0 : ℝ) ≤ 1 / P by positivity)
      have loss := mul_le_of_le_one_left (show 0 ≤ δ + t * ε by positivity) small
      have := (abs_le.1 (step few t.succ_pos few)).1
      have := lucky few
      push_cast
      rw [pow_succ']
      linarith
  have level (t : ℕ) (few : t ≤ R) : fresh R t ≤ δ + 2 * t * ε := by
    induction t with
    | zero =>
      have same : fresh R 0 = (unif (Str c)).pr fun r => W.atBottom (W.fresh T R r) = 1 := (Law.pr_eq _ _).symm
      simpa [same] using ends.2
    | succ t ih =>
      have := (abs_le.1 (step few (by omega) le_rfl)).2
      have := (abs_le.1 (top few)).2
      have := ih (by omega)
      push_cast
      linarith
  linarith [down R le_rfl, level R le_rfl]

end

/-- So `p^R` is negligible in every walk, whatever the gates are. No walk has a constant number of steps, and the
condition on `α (R - 1)` in Theorem 10.3 is needed. -/
theorem walks_are_long {O : GateSet} {R P a s c : ℕ → ℕ} {W : ∀ ℓ, WalkMaps (a ℓ) (s ℓ) (c ℓ)}
    (walk : IsComputationalWalk O R P W) : Shared.Superpolynomial fun ℓ => P ℓ ^ R ℓ := fun C => by
  obtain ⟨Z, _, sized⟩ := walk.sized
  have : PolyBounded R := walk.poly.1
  obtain ⟨e, bound⟩ := Shared.PolyBounded.exists_le_pow (f := fun ℓ => R ℓ * Z ℓ + (2 + 3 * R ℓ) * ℓ ^ C) (by fun_prop)
  filter_upwards [eventually_ge_atTop 2, walk.ends e, walk.hides e] with ℓ two ends hides
  replace bound := bound ℓ two
  obtain ⟨steps, moves⟩ := walk.pos ℓ
  have rare := luck_is_rare (sized ℓ) ends hides moves (by nlinarith) (le_trans (by omega) bound)
  rw [one_div_pow, ← add_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at rare
  have scaled : (2 + 3 * R ℓ) * ℓ ^ C ≤ (2 + 3 * R ℓ) * P ℓ ^ R ℓ := (le_trans (by omega) bound).trans (mod_cast rare)
  exact Nat.le_of_mul_le_mul_left scaled (by omega)

end WalkingOut.Sanity
