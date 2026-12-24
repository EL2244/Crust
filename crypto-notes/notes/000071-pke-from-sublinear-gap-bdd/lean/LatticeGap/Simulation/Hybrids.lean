import LatticeGap.Simulation.Ends
/-!
# The hybrid argument (Section 11.4)

We pass from an encryption of 0 to an encryption of 1 one exchange at a time. Within an exchange, we blur its key step
by step until it is uniform, change the bit, and undo the blurring. A distinguisher must notice one of these steps.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Finset Matrix Real

section Advantage
variable {X : Type} (D : X → Law F2) {μ ν : Law X} {ε : ℝ}

/-- The probability that `D` accepts a sample of `μ`. -/
def acceptance (μ : Law X) : ℝ := (μ.bind D).pr (· = 1)

theorem advantage_le_of_close (h : Close ε μ ν) : advantage D μ ν ≤ ε := h.bind_left D _

theorem advantage_comm (μ ν : Law X) : advantage D μ ν = advantage D ν μ := abs_sub_comm _ _

theorem advantage_triangle (μ ν ρ : Law X) : advantage D μ ρ ≤ advantage D μ ν + advantage D ν ρ := abs_sub_le _ _ _

/-- Replacing both laws changes the advantage by no more than the advantages against the two replacements. -/
theorem advantage_le_of_replace {H H' : F2 → Law X} (h : ∀ σ, advantage D (H σ) (H' σ) ≤ ε) :
    advantage D (H 0) (H 1) ≤ advantage D (H' 0) (H' 1) + 2 * ε := by
  linarith [advantage_triangle D (H 0) (H' 0) (H 1), advantage_triangle D (H' 0) (H' 1) (H 1),
    advantage_comm D (H 1) (H' 1), h 0, h 1]

theorem advantage_chain (H : ℕ → Law X) {m : ℕ} (h : ∀ i < m, advantage D (H i) (H (i + 1)) ≤ ε) :
    advantage D (H 0) (H m) ≤ m * ε :=
  (dist_le_range_sum_of_dist_le (f := fun i => acceptance D (H i)) (d := fun _ => ε) m (h _)).trans_eq (by simp)

end Advantage

variable {n q ℓ : ℕ}

/-! ## One exchange -/

/-- What is public in one exchange: `(A, b)` and `(u, c)`. -/
abbrev Exchange (n q : ℕ) := (Mat n q × Vec n q) × Vec n q × ZMod 256

/-- A key drawn from `key`, with an honest encryption of `μ` under it. -/
def withMessage (key : Law (Mat n q × Vec n q)) (μ : F2) : Law (Exchange n q) :=
  key.bind fun k => (bob k.1 k.2 μ).map fun message => (k, message)

/-- The steps for one exchange. The step `some (μ, h)` is the halving number `h` while the bit is `μ`, and `none` is the
change of the bit. -/
abbrev Step (n : ℕ) := Option (F2 × Fin (2 * n + 1))

/-- The exchange before (`σ = 0`) and after (`σ = 1`) a step. -/
def stepLaw (q : ℕ) [NeZero q] : Step n → F2 → ℝ → Law (Exchange n q)
  | some (μ, h), σ, ν => withMessage (blurredKey n q (h + σ.val) ν) μ
  | none, σ, ν => underUniformKey n q σ ν

theorem advantage_exchange_le (P : PrimeChoice) {X : Type} (D : X → Law F2)
    (finish : ∀ q : Modulus n, Exchange n q.val → Law X) {η : ℝ}
    (h : ∀ s, advantage D ((P.law n).bind fun q => (stepLaw q.val s 0 1).bind (finish q))
      ((P.law n).bind fun q => (stepLaw q.val s 1 1).bind (finish q)) ≤ η) :
    advantage D ((P.law n).bind fun q => (withMessage (blurredKey n q.val 0 1) 0).bind (finish q))
      ((P.law n).bind fun q => (withMessage (blurredKey n q.val 0 1) 1).bind (finish q)) ≤
      (4 * n + 3) * η + 2 * (side n / 2 ^ n) := by
  let blurred (μ : F2) (i : ℕ) := (P.law n).bind fun q => (withMessage (blurredKey n q.val i 1) μ).bind (finish q)
  let uniform (μ : F2) := (P.law n).bind fun q => (stepLaw q.val none μ 1).bind (finish q)
  have halvings (μ : F2) := advantage_chain D (blurred μ) (m := 2 * n + 1) fun i hi => h (some (μ, ⟨i, hi⟩))
  have last (μ : F2) : advantage D (blurred μ (2 * n + 1)) (uniform μ) ≤ side n / 2 ^ n := by
    refine advantage_le_of_close D (.bind _ fun q => .bind_left ?_ _)
    have eq : stepLaw q.val none μ 1 = withMessage ((unif (Mat n q.val)).prod (unif (Vec n q.val))) μ := by
      simp only [stepLaw, underUniformKey, sqrt_one, mul_one]
      rfl
    have small : (q.val / 2 ^ (2 * n + 1) : ℝ) ≤ 1 / 2 ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show 2 * n + 1 = n + 1 + n by ring,
        pow_add _ (n + 1)]
      gcongr
      exact_mod_cast q.upper
    rw [eq, ← mul_one_div]
    exact ((close_blurredKey_unif n _).bind_left _).mono (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  have := advantage_le_of_replace D (H := (blurred · 0)) (H' := uniform) fun μ =>
    (advantage_triangle D _ _ _).trans (add_le_add (halvings μ) (last μ))
  have change : advantage D (uniform 0) (uniform 1) ≤ η := h none
  refine this.trans ?_
  push_cast
  linarith

/-! ## The whole view -/

/-- The vector `b` and the message of an honest exchange with the matrix `A`. -/
def honest (A : Mat n q) (μ : F2) : Law (Vec n q × Vec n q × ZMod 256) :=
  (alice A).bind fun key => (bob A key.1 μ).map fun message => (key.1, message)

/-- The public key and the ciphertext that consist of the given exchanges. -/
def writeView (A : Mat n q) (parts : Fin ℓ → Vec n q × Vec n q × ZMod 256) : View n ℓ :=
  ((⟨q⟩, fun i => write (A i), fun j => write (parts j).1), fun j => (write (parts j).2.1, (parts j).2.2))

/-- The view in which the exchange `j` encrypts `bits j`. -/
def mixedView (P : PrimeChoice) (n : ℕ) (bits : Fin ℓ → F2) : Law (View n ℓ) :=
  (P.law n).bind fun q => (unif (Mat n q.val)).bind fun A => (Law.pi fun j => honest A (bits j)).map (writeView A)

theorem view_eq_mixedView (P : PrimeChoice) (μ : F2) : view P n ℓ μ = mixedView P n fun _ => μ := by
  simp only [view, Encryption.view, scheme, mixedView, Law.bind_bind, Law.map_bind]
  refine Law.bind_congr _ fun q => Law.bind_congr _ fun A => ?_
  simp only [read_write, honest, Law.pi_bind, Law.pi_map]
  rfl

/-- Puts an exchange in the place `j` of a view. The earlier exchanges encrypt 1 and the later ones 0. -/
def embed (ℓ j : ℕ) (x : Exchange n q) : Law (View n ℓ) :=
  (Law.pi fun i : Fin ℓ => honest x.1.1 (if i.val < j then 1 else 0)).map fun parts =>
    writeView x.1.1 fun i => if i.val = j then (x.1.2, x.2) else parts i

theorem mixedView_eq_embed (P : PrimeChoice) (j : Fin ℓ) (μ : F2) :
    (mixedView P n fun i : Fin ℓ => if i.val < j.val + μ.val then 1 else 0) =
      (P.law n).bind fun q => (withMessage (blurredKey n q.val 0 1) μ).bind (embed ℓ j) := by
  simp only [mixedView, blurredKey_zero, withMessage, Law.bind_bind]
  refine Law.bind_congr _ fun q => Law.bind_congr _ fun A => ?_
  have bits : (fun i : Fin ℓ => honest A (if i.val < j.val + μ.val then 1 else 0)) =
      Function.update (fun i : Fin ℓ => honest A (if i.val < j.val then 1 else 0)) j (honest A μ) := funext fun i => by
    have cases : μ = 0 ∧ μ.val = 0 ∨ μ = 1 ∧ μ.val = 1 := by revert μ; decide
    rw [Function.update_apply, ← apply_ite (honest A)]
    congr 1
    generalize μ.val = m at cases
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Fin.ext_iff] <;> split_ifs <;> first | rfl | omega
  rw [bits, Law.pi_update]
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_map, Law.ex_bind]
  rw [Law.ex_comm]
  simp only [funext (Function.update_apply _ j _), Fin.ext_iff]
  rfl

/-- The view before and after the step `s` in the exchange `j`. -/
def hybrid (P : PrimeChoice) (ℓ j : ℕ) (s : Step n) (σ : F2) (ν : ℝ) : Law (View n ℓ) :=
  (P.law n).bind fun q => (stepLaw q.val s σ ν).bind (embed ℓ j)

/-- A distinguisher that notices no step does not notice the bit. -/
theorem advantage_view_le (P : PrimeChoice) (D : View n ℓ → Law F2) {η : ℝ}
    (h : ∀ j < ℓ, ∀ s, advantage D (hybrid P ℓ j s 0 1) (hybrid P ℓ j s 1 1) ≤ η) :
    advantage D (view P n ℓ 0) (view P n ℓ 1) ≤ ℓ * ((4 * n + 3) * η + 2 * (side n / 2 ^ n)) := by
  have := advantage_chain D (fun j => mixedView P n fun i : Fin ℓ => if i.val < j then 1 else 0) (m := ℓ) fun j hj => by
    have := advantage_exchange_le P D (fun _ => embed ℓ j) (h j hj)
    rw [← mixedView_eq_embed P ⟨j, hj⟩, ← mixedView_eq_embed P ⟨j, hj⟩] at this
    exact this
  simpa [view_eq_mixedView] using this

theorem close_hybrid (P : PrimeChoice) (ℓ j : ℕ) (s : Step n) (σ : F2) {ν : ℝ} (hν : 1 ≤ ν) :
    Close ((2 * side n + 1) * (ν - 1)) (hybrid P ℓ j s σ ν) (hybrid P ℓ j s σ 1) := by
  refine .bind _ fun q => .bind_left ?_ _
  obtain _ | ⟨μ, h⟩ := s
  exacts [close_underUniformKey hν σ, (close_blurredKey hν _).bind_left _]

end LatticeGap
