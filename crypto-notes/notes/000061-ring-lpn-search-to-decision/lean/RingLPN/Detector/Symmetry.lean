import RingLPN.Noise.Basic

/-! # Error patterns of several samples, and the affine group (Section 5.1) -/

noncomputable section
namespace RingLPN
open Complexity Finset

/-- One error pattern for each of `ℓ` samples. -/
abbrev Errors (n ℓ : ℕ) : Type := Fin ℓ → R n

/-- Independent errors from `P_μ`. -/
abbrev errors (n ℓ : ℕ) [NeZero n] (μ : ℝ) : Law (Errors n ℓ) := (poisson n μ).iid (Fin ℓ)

variable {n ℓ : ℕ} [NeZero n]

/-- A single error, at position `j` of sample `i`. Adding it flips that position. -/
def errorAt (i : Fin ℓ) (j : ZMod n) : Errors n ℓ := Pi.single i (mono j)

/-- Add the errors `y` to the right-hand sides. -/
def addErrors {ι : Type} (S : ι → R n × R n) (y : ι → R n) : ι → R n × R n := fun i => ((S i).1, (S i).2 + y i)

@[simp] theorem addErrors_samplesOf {ι : Type} (a : ι → R n) (s : R n) (x y : ι → R n) :
    addErrors (samplesOf a s x) y = samplesOf a s (x + y) := funext fun _ => Prod.ext rfl (add_assoc ..)

/-- The affine maps `j ↦ α j + β` of the positions. -/
abbrev Affine (n : ℕ) : Type := {α : ZMod n // α ≠ 0} × ZMod n

instance [Fact n.Prime] : Nonempty {α : ZMod n // α ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩

/-- An affine map moves the positions of sample `i`, and its linear part moves those of the other samples. -/
def move (i : Fin ℓ) (π : Affine n) (x : Errors n ℓ) : Errors n ℓ :=
  fun i' => (x i').reindex fun j => π.1.val * j + if i' = i then π.2 else 0

/-- The function `f` does not change when the errors are moved by an affine map. -/
def Invariant (i : Fin ℓ) (f : Errors n ℓ → ℝ) : Prop := ∀ π x, f (move i π x) = f x

/-! ## Independent parts -/

variable {μ ν : ℝ} (i : Fin ℓ)

theorem errors_add (hμ : 0 ≤ μ) (hν : 0 ≤ ν) : errors n ℓ (μ + ν) = errors n ℓ μ ⋆ errors n ℓ ν := by
  rw [errors, poisson_add hμ hν]
  exact pi_conv _ _

/-- `k + 1` parts are one part and `k` more. -/
theorem ex_errors_succ (hμ : 0 ≤ μ) (k : ℕ) (g : Errors n ℓ → ℝ) :
    (errors n ℓ ((k + 1 : ℕ) * μ)).ex g = (errors n ℓ μ).ex fun e => (errors n ℓ (k * μ)).ex fun y => g (e + y) := by
  rw [Nat.cast_succ, add_comm, add_mul, one_mul, errors_add hμ (by positivity), ex_conv]

@[simp] theorem add_errorAt_twice (j : ZMod n) (x : Errors n ℓ) : x + errorAt i j + errorAt i j = x :=
  funext fun _ => CharTwo.add_cancel_right ..

theorem update_add_errorAt (j : ZMod n) (x : Errors n ℓ) (a : R n) :
    Function.update x i a + errorAt i j = Function.update x i (a + mono j) :=
  funext fun i' => by by_cases eq : i' = i <;> simp [errorAt, eq]

/-- Equation (4.3), for sample `i` of several. -/
theorem ex_errorAt_error_le (hμ : 0 ≤ μ) {g : Errors n ℓ → ℝ} (hg : ∀ x, 0 ≤ g x) (j : ZMod n) :
    ((errors n ℓ μ).ex fun e => if (e i).coeff j = 1 then g (e + errorAt i j) else 0) ≤ μ / n * (errors n ℓ μ).ex g := by
  rw [Law.ex_pi_update _ i, Law.ex_pi_update _ i g, ← Law.ex_const_mul]
  simp only [update_add_errorAt, Function.update_self]
  exact Law.ex_mono _ fun x => ex_flip_error_le hμ (g := fun a => g (Function.update x i a)) (fun _ => hg _) j

theorem rate_mul_ex_errorAt_le (hμ : 0 ≤ μ) {g : Errors n ℓ → ℝ} (hg : ∀ x, 0 ≤ g x) (j : ZMod n) :
    (rate n μ * (errors n ℓ μ).ex fun e => g (e + errorAt i j)) ≤ (errors n ℓ μ).ex g := by
  rw [Law.ex_pi_update _ i, Law.ex_pi_update _ i g, ← Law.ex_const_mul]
  simp only [update_add_errorAt]
  exact Law.ex_mono _ fun x => rate_mul_ex_flip_le hμ (g := fun a => g (Function.update x i a)) (fun _ => hg _) j

/-! ## Moving the errors -/

theorem ex_poisson_reindex {σ : ZMod n → ZMod n} (h : Function.Injective σ) (g : R n → ℝ) :
    ((poisson n μ).ex fun x => g (x.reindex σ)) = (poisson n μ).ex g :=
  congrArg (·.ex fun x => g (R.ofTable x)) (Law.pi_map_comp (fun _ => bernoulliBit (rate n μ)) h)

theorem ex_monomials_rotate (t : ℕ) (β : ZMod n) (g : R n → ℝ) :
    ((monomials n t).ex fun x => g (mono β * x)) = (monomials n t).ex g := by
  simp only [monomials, ex_law, mul_sum, R.mono_mul_mono]
  exact ex_unif_equiv (Equiv.addLeft fun _ : Fin t => β) fun j => g (∑ i, mono (j i))

/-- The image of a position. -/
def Affine.apply (π : Affine n) (j : ZMod n) : ZMod n := π.1.val * j + π.2

theorem move_add (π : Affine n) (x y : Errors n ℓ) : move i π (x + y) = move i π x + move i π y :=
  funext fun _ => R.reindex_add ..

variable [Fact n.Prime]

/-- The rotation by `β`. -/
def Affine.shift (β : ZMod n) : Affine n := (⟨1, one_ne_zero⟩, β)

omit [NeZero n] in
@[simp] theorem Affine.apply_shift (β j : ZMod n) : (shift β).apply j = j + β := by simp [apply, shift]

omit [NeZero n] in
/-- Since `n` is prime, the affine maps take `0` and `1` to any two distinct positions. -/
theorem Affine.two_transitive {j j' : ZMod n} (ne : j ≠ j') : ∃ π : Affine n, π.apply 0 = j ∧ π.apply 1 = j' :=
  ⟨(⟨j' - j, sub_ne_zero.2 ne.symm⟩, j), by simp [apply]⟩

theorem move_add_errorAt (π : Affine n) (x : Errors n ℓ) (j : ZMod n) :
    move i π x + errorAt i j = move i π (x + errorAt i (π.apply j)) :=
  funext fun i' => R.ext fun j' => by
    by_cases eq : i' = i <;> simp [move, errorAt, eq, R.coeff_mono, Affine.apply, π.1.2]

theorem move_shift_update (β : ZMod n) (x : Errors n ℓ) (a : R n) :
    move i (.shift β) (Function.update x i a) = Function.update x i (mono (-β) * a) :=
  funext fun i' => R.ext fun j' => by by_cases eq : i' = i <;> simp [move, Affine.shift, eq]

omit [NeZero n] in
theorem Affine.injective (α : {α : ZMod n // α ≠ 0}) (β : ZMod n) : Function.Injective fun j => α.val * j + β :=
  fun _ _ h => mul_left_cancel₀ α.2 (add_right_cancel h)

theorem Affine.ex_apply (π : Affine n) (g : ZMod n → ℝ) :
    ((unif (ZMod n)).ex fun j => g (π.apply j)) = (unif (ZMod n)).ex g :=
  ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 (injective π.1 π.2))) g

/-- The affine maps preserve the law of the errors. -/
theorem ex_errors_move (π : Affine n) (g : Errors n ℓ → ℝ) :
    ((errors n ℓ μ).ex fun x => g (move i π x)) = (errors n ℓ μ).ex g := by
  have same (β : ZMod n) : (poisson n μ).map (R.reindex fun j => π.1.val * j + β) = poisson n μ :=
    Law.ext' (ex_poisson_reindex (Affine.injective π.1 β))
  have := Law.pi_map (fun _ => poisson n μ) fun i' => R.reindex fun j => π.1.val * j + if i' = i then π.2 else 0
  simp only [same] at this
  exact (congrArg (·.ex g) this).symm

/-- Moved samples are samples again, with the secret moved by the linear part. -/
theorem move_mul (π : Affine n) (a : Fin ℓ → R n) (s : R n) (i' : Fin ℓ) :
    move i π (fun i' => a i' * s) i' = move i π a i' * s.reindex (π.1.val * ·) := R.ext fun j => by
  simp only [move, R.coeff_reindex, R.coeff_mul]
  rw [← Equiv.sum_comp (.ofBijective _ (Affine.injective π.1 (if i' = i then π.2 else 0)).bijective_of_finite)]
  simp [mul_sub]

end RingLPN
