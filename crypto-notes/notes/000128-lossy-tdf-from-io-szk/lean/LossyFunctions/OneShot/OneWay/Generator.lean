import LossyFunctions.OneShot.OneWay.GoldreichLevin
import LossyFunctions.OneShot.OneWay.Staircase
import Shared.Cryptography.OneWay.Generator
import Shared.Complexity.Bits.Strings

/-!
# A generator from a one-way function, against quantum circuits

The construction and its parameters are those of `Shared.Cryptography.OneWay.Construction`.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Shared Shared.Quantum Hill

namespace QuantumModel
variable {M : QuantumModel}

theorem monotonic_indist {X : ℕ → Type} [∀ n, Bits (X n)] (μ ν : ∀ n, Law (X n)) :
    Monotonic fun n => M.Indist (μ n) (ν n) :=
  fun _ _ _ _ _ h le le' => QIndist.mono h le le'

/-- The size of the inverter that results from a distinguisher of size `S`. -/
def inverterSize (n m S : ℕ) : ℕ :=
  decoderSize (m + n) (3 * n + 1)
    (S + 9 * (0 + columns n * (yield n * (2 * height n)) + yield n * height n) + 4 * len (Output n m)) (accuracy n S) +
    9 * ((3 * n + 1) * (m + n)) + 4 * (3 * n + 1)

/-- At one length, a function that is hard enough to invert gives a generator. -/
theorem indist_generator {n m S : ℕ} {f : Str n → Str m} {ε : ℝ} (h : M.OneWay f (inverterSize n m S) ε) (hS : 0 < S)
    (slight : loss n m S * ε ≤ 1) : M.Indist (law (generator f)) (unif _) S (1 / S) := by
  intro D hD
  obtain ⟨k, lower, upper⟩ : ∃ k, margin n m S ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * (margin n m S + 1) :=
    ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le,
      (pow_succ' 2 _).trans_le (Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 _))⟩
  have guess : 1 / 2 ^ n ≤ ε :=
    le_trans (by simp [mass_unif]) (((unif (Str n)).mass_le_pr (a := 0) (E := fun x => f 0 = f x) rfl).trans
      (h (fun _ => .pure 0) ((((IsProj.const 0).hasCirc (s := 0)).hasQCirc M.universal).mono
        (by simp only [inverterSize, len_fun (ι := Fin n), len_F2, Fintype.card_fin]; omega))))
  have hε : ε ≤ 1 / (2 ^ k) ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left upper 2)
      (le_trans (by positivity) guess)).trans slight
  have hk : k ≤ n := by
    have le := le_of_one_div_le_one_div (by positivity) (guess.trans hε)
    rw [← pow_mul, pow_le_pow_iff_right₀ one_lt_two] at le
    omega
  have tall : 0 < height n := by unfold height copies; positivity
  have wide : 0 < columns n := Nat.succ_pos _
  have pos : 0 < accuracy n S := by unfold accuracy; positivity
  refine (Fools.staircase (s := 0) (C := columns n) (ℓ := yield n) (r := copies n) (good := fun i w => Fresh f k i w.2)
    (fools_stream hD pos fun A hA => (h A hA).trans hε) (pr_few_fresh_le f hk) (fun z => z) IsProj.id.hasCirc).trans ?_
  calc _ = 1 / (2 * S) + margin n m S / 2 ^ k * (1 / (2 * S) : ℝ) := by
        rw [← Nat.cast_mul, ← height]
        simp only [glError, margin, accuracy]
        push_cast
        field_simp
        ring
    _ ≤ 1 / (2 * S) + 1 * (1 / (2 * S)) := by
        gcongr
        exact div_le_one_of_le₀ (by exact_mod_cast lower) (by positivity)
    _ = 1 / S := by ring

/-- A one-way function gives a generator that gains one bit, on a seed of some polynomial length. -/
theorem exists_stretch (h : M.OneWayFunctionExists) : ∃ (a : ℕ → ℕ) (G : ∀ n, Str (a n) → Str (a n) × F2),
    PTime enc a ∧ Efficient G ∧ Subexponentially fun n => M.Indist (law (G n)) (unif _) := by
  obtain ⟨m, f, hf, hard⟩ := h
  have hm : PTime enc m := hf.length (x := fun _ _ => 0) (by ptime)
  have hr := ptime_copies
  have hℓ := ptime_yield
  have hC := ptime_columns
  have secure : Subexponentially fun n => M.Indist (law (generator (f n))) (unif _) := by
    refine hard.of_reduces (.of_size_and_loss (fun _ _ _ _ _ h le le' A hA => (h A (HasQCirc.mono hA le)).trans le')
      (fun n => inverterSize n (m n)) (fun n => loss n (m n))
      (.of_forall fun n S hS ε _ slight h => indist_generator h hS slight) fun n S hn hS => ?_)
    have hm : PolyBounded m := polyBounded_of_pbound hm.pbound
    have copies : PolyBounded fun i => copies (n i) := by unfold copies; fun_prop
    have height : PolyBounded fun i => height (n i) := by unfold height; fun_prop
    simp only [inverterSize, len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    simp only [decoderSize, loss, margin, glSize, accuracy, columns, yield]
    fun_prop
  obtain ⟨a, φ, ha, length, -, read, -⟩ := exists_flattening (fun n => Seed n (m n)) (by ptime)
  obtain ⟨b, ψ, hb, -, write, -, wires⟩ := exists_flattening (fun n => Output n (m n)) (by ptime)
  obtain rfl : b = fun n => a n + 1 := funext fun n => by rw [ha, hb, len_output]
  obtain ⟨H, hH, same⟩ : ∃ H : ∀ n, Str (a n) → Str (a n + 1),
      Efficient H ∧ ∀ n, law (H n) = (law (generator (f n))).map (ψ n) :=
    ⟨fun n z => ψ n (generator (f n) ((φ n).symm z)), efficient_iff.2 (write.call PTime.self.weaken
      ((efficient_staircase hm hf hC hr hℓ).call PTime.self.weaken (efficient_iff.1 read))),
      fun n => law_equiv (φ n).symm fun ω => ψ n (generator (f n) ω)⟩
  have short := polyBounded_of_pbound length.pbound
  refine ⟨a, fun n z => (Fin.tail (H n z), H n z 0), length, by unfold Fin.tail; efficient [hH.call],
    secure.of_reduces (.linear (a := fun _ => 1) (t := fun n => 4 * (a n + 1)) (m := fun _ => 1) (monotonic_indist _ _)
      (monotonic_indist _ _) (by fun_prop) (by fun_prop) (by fun_prop) (.of_forall fun n S ε _ h => ?_))⟩
  have := QIndist.map M.universal h (s' := S) (t := 0) (f := fun y => ((Fin.tail (ψ n y) : Str (a n)), ψ n y 0))
    ((wires n).1.tail.prodMk ((IsProj.apply (δ := fun _ => F2) 0).comp (wires n).1)).hasCirc (by simp)
  rw [unif_map, show (law fun y => ((Fin.tail (ψ n y) : Str (a n)), ψ n y 0)) = unif _ from
    law_bijective ((ψ n).trans ((Fin.consEquiv fun _ => F2).symm.trans (Equiv.prodComm _ _))).bijective] at this
  rwa [Nat.cast_one, one_mul, ← law_map (H n) fun v => ((Fin.tail v : Str (a n)), v 0), same]

/-- **Håstad, Impagliazzo, Levin and Luby's theorem holds against quantum circuits,** with either kind of advice. -/
theorem OneWayFunctionExists.generatorExists (h : M.OneWayFunctionExists) : M.GeneratorExists := by
  obtain ⟨a, G, ha, hG, secure⟩ := exists_stretch h
  obtain ⟨k, e, hk, between⟩ := exists_smaller_parameter ha.pbound
  obtain ⟨c, hc, circ⟩ := (hG.polySize (by ptime) (by ptime)).exists_ptime
  have gates : PolyBounded c := polyBounded_of_pbound hc.pbound
  have shorter : PolyBounded k := polyBounded_of_pbound hk.pbound
  let long (n) (x : Str n) : Str (n + n) := Cryptography.stream (G (k n)) (n + n) (fit (a (k n)) x)
  have hlong : Efficient long := by
    have : PTime enc fun n => a (k n) := ha.pull k hk
    unfold long Cryptography.stream fit
    efficient [hG.call]
  refine ⟨fun n x => (left (long n x), right (long n x)), by clear_value long; efficient [hlong.call],
    Subexponentially.of_reduces (Level.comp secure (monotonic_indist _ _) (between.mono fun _ h => h.2))
      (.linear (a := fun _ => 1) (t := fun n => 9 * ((n + n) * c (k n)) + 4 * (n + n)) (m := fun n => n + n)
        (monotonic_indist _ _) (monotonic_indist _ _) (by fun_prop) (by fun_prop) (by fun_prop)
        (between.mono fun n fits S ε _ h D hD => ?_))⟩
  have halves : (law fun v : Str (n + n) => (left v, right v)) = unif _ :=
    law_bijective (Fin.appendEquiv n n).symm.bijective
  have := (fools (s := (n + n) * c (k n)) (QIndist.mono h (by simp; omega) le_rfl) hD).stream (circ (k n)) (s' := 0)
    (m := n + n) (by omega) (fun v => (left v, right v)) (isProj_left.prodMk isProj_right).hasCirc
  rw [← law_comp (law_fit fits.1)] at this
  rwa [← halves]

end QuantumModel

end LossyFunctions
