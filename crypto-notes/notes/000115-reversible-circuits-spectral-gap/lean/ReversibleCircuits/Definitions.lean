import Mathlib
import Shared.Probability.Definitions
/-!
# Random reversible circuits, their spectral gap, and `t`-wise independence

Wires are numbered from 0. Whatever is not defined here is Mathlib's, except for the finite probability of the shared library:
* `μ : Law α` is a probability distribution on `α`, and `μ.pr E` is the probability of the event `E`.
* `unif α` is uniform, `law X` is the distribution of `X ω` for a uniform `ω`, and `coin p` is `true` with probability `p`.
* `μ.map f` draws `a` from `μ` and returns `f a`, while `μ.bind f` draws `a` and then draws from `f a`. `.pure a` always gives `a`,
  and `μ.cond E` is `μ` conditioned on `E`.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Matrix

variable {n t : ℕ}

/-- The strings of `n` bits. -/
abbrev Str (n : ℕ) := Fin n → ZMod 2

/-- A random permutation of the strings. One random gate is such a thing, and so is a whole random circuit. -/
abbrev RandomPerm (n : ℕ) := Law (Perm (Str n))

/-! ## Gates -/

/-- Three distinct wires `w 0`, `w 1` and `w 2`. (Their order makes no difference to a uniform gate: see `randomGateAt_eq`.) -/
abbrev Triple (n : ℕ) := Fin 3 ↪ Fin n

/-- Read the three bits of `x` on the wires `w`, apply `σ`, and write the result back. The other wires keep their bits. -/
def onWires (w : Triple n) (σ : Str 3 → Str 3) (x : Str n) : Str n := extend w (σ (x ∘ w)) x

theorem onWires_leftInverse (w : Triple n) {σ τ : Str 3 → Str 3} (h : LeftInverse σ τ) :
    LeftInverse (onWires w σ) (onWires w τ) := fun x => funext fun u => by
  by_cases hu : ∃ k, w k = u
  · obtain ⟨k, rfl⟩ := hu
    simp only [onWires, w.injective.extend_apply, extend_comp w.injective, h _, Function.comp_apply]
  · simp only [onWires, extend_apply' _ _ _ hu]

/-- The gate that applies the permutation `σ` to the eight values of the wires `w`. -/
def gate (w : Triple n) (σ : Perm (Str 3)) : Perm (Str n) where
  toFun := onWires w σ
  invFun := onWires w σ.symm
  left_inv := onWires_leftInverse w σ.left_inv
  right_inv := onWires_leftInverse w σ.right_inv

/-- The permutation of three bits that adds to the first a function `g` of the other two. -/
def controlledFlip (g : ZMod 2 → ZMod 2 → ZMod 2) : Perm (Str 3) where
  toFun x := update x 0 (x 0 + g (x 1) (x 2))
  invFun x := update x 0 (x 0 - g (x 1) (x 2))
  left_inv x := by simp
  right_inv x := by simp

/-- The adjacent wires `i`, `i + 1` and `i + 2`. -/
def adjacent (i : Fin (n - 2)) : Triple n where
  toFun k := ⟨i + k, by omega⟩
  inj' k l h := by simpa [Fin.ext_iff] using h

/-- The wire `u` of a circle of `n + 3` wires, followed by its two neighbours. -/
def around (u : Fin (n + 3)) : Triple (n + 3) where
  toFun := ![u, u - 1, u + 1]
  inj' k l := by
    have two : (1 + 1 : Fin (n + 3)) ≠ 0 := by simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
    fin_cases k <;> fin_cases l <;> simp [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_assoc, two]

/-- The permutation `σ` is affine: a linear map followed by a translation (see `isAffine_iff`). -/
def IsAffine (σ : Perm (Str 3)) : Prop := ∃ A : Str 3 ≃ᵃ[ZMod 2] Str 3, A.toEquiv = σ

/-! ## Random gates and circuits -/

open Classical in
/-- Choose `i` uniformly, and then draw from `μ i`. If there is nothing to choose from (which happens below only when there
are fewer than three wires), do nothing. -/
def oneOf {ι : Type} [Finite ι] (μ : ι → RandomPerm n) : RandomPerm n :=
  if _ : Nonempty ι then (unif ι).bind μ else .pure 1

/-- Draw independently from each member of the list, and apply the results in the order of the list. -/
def inSequence : List (RandomPerm n) → RandomPerm n
  | [] => .pure 1
  | μ :: rest => μ.bind fun first => (inSequence rest).map fun later => later * first

/-- A circuit of `r` independent steps. -/
def circuit (step : RandomPerm n) (r : ℕ) : RandomPerm n := inSequence (List.replicate r step)

/-- A uniform permutation of the eight values of the wires `w`. -/
def randomGateAt (w : Triple n) : RandomPerm n := law (gate w)

/-- Gowers's random gate: a random gate at three uniformly chosen wires. -/
def allToAll (n : ℕ) : RandomPerm n := oneOf randomGateAt

/-- The width-2 simple permutation `xᵤ ↦ xᵤ + g (xⱼ, xₗ)`, for uniform distinct `u, j, l` and a uniform function `g`. -/
def widthTwo (n : ℕ) : RandomPerm n := oneOf fun w => law fun g => gate w (controlledFlip g)

/-- A random gate at three adjacent wires of a line, chosen uniformly. -/
def nearestNeighbour (n : ℕ) : RandomPerm n := oneOf fun i => randomGateAt (adjacent i)

/-- A full layer: independent random gates at the wires `i, i + 1, i + 2`, for all `i` with remainder `k` modulo 3. The
paper numbers wires from 1, and calls this layer `k + 1`. -/
def layer (n k : ℕ) : RandomPerm n :=
  inSequence <| ((List.finRange (n - 2)).filter (·.val % 3 = k)).map fun i => randomGateAt (adjacent i)

/-- A brickwork circuit of depth 3. -/
def brickwork (n : ℕ) : RandomPerm n := inSequence [layer n 0, layer n 1, layer n 2]

/-- At three uniformly chosen wires, a uniform gate with probability `p`, and a uniform affine gate otherwise. -/
def mostlyAffine (n : ℕ) (p : ℝ) : RandomPerm n :=
  (coin p).bind fun general =>
    if general then allToAll n else oneOf fun w => ((unif (Perm (Str 3))).cond IsAffine).map (gate w)

/-- Flip the wire `u` of a circle if its two neighbours hold the pair of values `p`. -/
def flipAt (u : Fin (n + 3)) (p : ZMod 2 × ZMod 2) : Perm (Str (n + 3)) :=
  gate (around u) (controlledFlip fun a b => if (a, b) = p then 1 else 0)

/-- The step of Feng and Ippoliti on a circle of `n + 3` wires: a flip at a uniform wire, for a uniform pair of values. -/
def neighbourFlip (n : ℕ) : RandomPerm (n + 3) := law fun c : Fin (n + 3) × ZMod 2 × ZMod 2 => flipAt c.1 c.2

/-! ## The spectral gap -/

/-- A tuple of `t` strings. A permutation `π` takes `x` to `π ∘ x`, and the strings are distinct if `x` is injective. -/
abbrev Tuple (n t : ℕ) := Fin t → Str n

/-- The transition operator of the walk on tuples. Its entry in row `y` and column `x` is the probability of going from `x`
to `y`, so it takes the distribution of the tuple before a step to the distribution after it. -/
def transition (μ : RandomPerm n) (t : ℕ) : Matrix (Tuple n t) (Tuple n t) ℝ :=
  .of fun y x => μ.pr fun π => π ∘ x = y

/-- A bias is a function that is supported on the tuples of distinct strings and sums to zero, like the difference of two
distributions on them. -/
structure IsBias (f : Tuple n t → ℝ) : Prop where
  supported : ∀ x, ¬Injective x → f x = 0
  sum_eq_zero : ∑ x, f x = 0

/-- The paper's `ℋ₀`: the biases, as a subspace of the functions on tuples with their Euclidean length. -/
def biases (n t : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Tuple n t)) where
  carrier := {f | IsBias f.ofLp}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' hf hg := ⟨fun x hx => by simp [hf.1 x hx, hg.1 x hx], by simp [Finset.sum_add_distrib, hf.2, hg.2]⟩
  smul_mem' c f hf := ⟨fun x hx => by simp [hf.1 x hx], by simp [← Finset.mul_sum, hf.2]⟩

/-- The norm of the transition operator on biases: the least `c ≥ 0` such that a step leaves every bias with at most `c` times its
length (see `biasNorm_le_iff`). -/
def biasNorm (μ : RandomPerm n) (t : ℕ) : ℝ := ‖(toEuclideanCLM (𝕜 := ℝ) (transition μ t)).domRestrict (biases n t)‖

/-- The fraction of its length that the most persistent bias loses in one step. -/
def spectralGap (μ : RandomPerm n) (t : ℕ) : ℝ := 1 - biasNorm μ t

/-! ## Independence -/

/-- `μ` is pointwise `ε`-close to `t`-wise independent: it is as likely as a uniform permutation, up to a factor `1 ± ε`, to
send any `t` distinct strings to any `t` distinct strings. -/
def PointwiseClose (μ : RandomPerm n) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Tuple n t, Injective x → Injective y →
    let sends (π : Perm (Str n)) := π ∘ x = y
    |μ.pr sends - (unif _).pr sends| ≤ ε * (unif _).pr sends

end ReversibleCircuits
