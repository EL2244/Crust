import MaxCutOneWay.Background.Broken
import MaxCutOneWay.Background.Strings

/-!
# Functions side by side

Cut a string into blocks, and apply a different function to each. An attacker on the whole is an attacker on any one of
these functions, since we can fill the other blocks with values of our own.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter
open Complexity (orZero)

section
variable {n L h : ℕ}

/-- The block number `h` of a string that is cut into blocks of `L` bits. -/
def getBlock (L h : ℕ) (z : Str n) : Str L := fun j => orZero z (L * h + j.val)

/-- Replace the block number `h` by `x`. -/
def setBlock (h : ℕ) (x : Str L) (z : Str n) : Str n := fun i => if i.val / L = h then orZero x (i.val % L) else z i

/-- Apply `G h` to the block number `h`, for every `h`. -/
def sideBySide (G : ℕ → Str L → Str L) (z : Str n) : Str n :=
  fun i => orZero (G (i.val / L) (getBlock L (i.val / L) z)) (i.val % L)

/-- Put the value `y` among the values of the other functions at random points, and keep the block `h` of the answer. -/
def attackBlock (G : ℕ → Str L → Str L) (h : ℕ) (A : Str n → Law (Str n)) (y : Str L) : Law (Str L) :=
  (unif (Str n)).bind fun z => (A (setBlock h y (sideBySide G z))).map (getBlock L h)

theorem place_in_block (h : ℕ) (j : Fin L) : (L * h + j.val) / L = h ∧ (L * h + j.val) % L = j.val :=
  ⟨by rw [Nat.mul_add_div j.pos, Nat.div_eq_of_lt j.2, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]⟩

variable (fits : L * h + L ≤ n)
include fits

theorem getBlock_setBlock (h' : ℕ) (x : Str L) (z : Str n) :
    getBlock L h' (setBlock h x z) = if h' = h then x else getBlock L h' z := by
  funext j
  split_ifs with same
  · rw [same, getBlock, orZero_of_lt _ (by omega)]
    simp only [setBlock, place_in_block, ite_true, orZero_fin]
  · simp only [getBlock, setBlock, orZero, place_in_block, same, ite_false]

theorem getBlock_sideBySide (G : ℕ → Str L → Str L) (z : Str n) :
    getBlock L h (sideBySide G z) = G h (getBlock L h z) := by
  funext j
  rw [getBlock, orZero_of_lt _ (by omega)]
  simp only [sideBySide, place_in_block, orZero_fin]

theorem sideBySide_setBlock (G : ℕ → Str L → Str L) (x : Str L) (z : Str n) :
    sideBySide G (setBlock h x z) = setBlock h (G h x) (sideBySide G z) := by
  funext i
  rw [sideBySide, getBlock_setBlock fits, setBlock]
  split_ifs with same
  exacts [by rw [same], rfl]

/-- To draw a uniform string, one may draw one of its blocks first. -/
theorem ex_setBlock (pos : 0 < L) (φ : Str n → ℝ) :
    (unif (Str n)).ex φ = (unif (Str L)).ex fun x => (unif (Str n)).ex fun z => φ (setBlock h x z) := by
  have twice : Function.Involutive fun p : Str L × Str n => (getBlock L h p.2, setBlock h p.1 p.2) := fun p => by
    refine Prod.ext ((getBlock_setBlock fits ..).trans (ite_eq_left rfl)) (funext fun i => ?_)
    simp only [setBlock]
    split_ifs with same
    · rw [orZero_of_lt _ (Nat.mod_lt _ pos), getBlock, ← same, Nat.div_add_mod, orZero_fin]
    · rfl
  simpa only [ex_unif_pair, Law.ex_const] using (ex_unif_comp (law_bijective twice.bijective) fun p => φ p.2).symm

/-- A preimage of the whole contains a preimage of each block. -/
theorem inversion_sideBySide (pos : 0 < L) (G : ℕ → Str L → Str L) (A : Str n → Law (Str n)) :
    inversion (sideBySide G) A ≤ inversion (G h) (attackBlock G h A) := by
  rw [inversion, ex_setBlock fits pos]
  simp only [inversion, attackBlock, Law.pr_bind, Law.pr_map, sideBySide_setBlock fits]
  refine Law.ex_mono _ fun x => Law.ex_mono _ fun z => Law.pr_mono _ fun answer same => ?_
  rw [← getBlock_sideBySide fits G, same, getBlock_setBlock fits, ite_eq_left rfl]

end

variable [Scale] [Model] {n L : ℕ → ℕ} [Param n] [Param L] {G : ∀ N, ℕ → Str (L N) → Str (L N)} {good : Filter ℕ}
  {e x : ℝ}

/-- If the attacker has time to evaluate the whole function, then it breaks each component at no greater cost. -/
theorem Broken.component (broken : Broken (fun N (z : Str (n N)) => sideBySide (G N) z) good e x) (large : good ≤ atTop)
    (length : Grows n e) (evaluate : Fast e fun N (z : Str (n N)) => sideBySide (G N) z) (h : ℕ)
    (fits : ∀ᶠ N in atTop, 0 < L N ∧ L N * h + L N ≤ n N) : Broken (fun N => G N h) good e x := by
  obtain ⟨A, cost, bound, param, grows, pos, succeeds⟩ := broken
  have := length.nonneg
  have : Grows L e := length.of_eventually_le (fits.mono fun _ fits => by omega)
  have others := evaluate.call fun N (p : Str (L N) × Str (n N)) => p.2
  have embedding := others.step (fun _ p values => setBlock h p.1 values) (by unfold setBlock; locality)
  have asking := (cost.comp embedding).step (fun N _ answer => getBlock (L N) h answer) (by unfold getBlock; locality)
  refine ⟨fun N => attackBlock (G N) h (A N), Samples.draw asking, bound, param, grows, pos, ?_⟩
  filter_upwards [succeeds, large fits] with N succeeds fits
  exact succeeds.trans (inversion_sideBySide fits.2 fits.1 (G N) (A N))

end MaxCutOneWay
