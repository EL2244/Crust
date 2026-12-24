import NoAdvice.Lpn.Assumption
import NoAdvice.Method.Fair
import NoAdvice.Inverter.HardParities

/-! # LPN at the rate 2^-u

A reduction that knows the noise rate can raise it. So it is enough to work at the rate 2^-u, which is drawn exactly
from u fair bits. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif

def rareBit {u : ℕ} (y : V u) : F2 := if y = 0 then 1 else 0

theorem pr_rareBit (u : ℕ) : ((unif (V u)).pr fun y => rareBit y = 1) = 1 / 2 ^ u := by
  have : ∀ y : V u, rareBit y = 1 ↔ y = 0 := fun y => by by_cases h : y = 0 <;> simp [rareBit, h]
  simp [this, pr_unif_eq]

theorem ex_mul_ex {Ω Ω' : Type} (μ : Law Ω) (ν : Law Ω') (f : Ω → ℝ) (g : Ω' → ℝ) :
    (μ.ex fun x => ν.ex fun y => f x * g y) = ν.ex g * μ.ex f :=
  (congrArg μ.ex (funext fun x => (ν.ex_const_mul (f x) g).trans (mul_comm ..))).trans (μ.ex_const_mul ..)

section Resample
variable {I I' K K' N N' M : Type} [Finite I] [Finite I'] [Fintype K] [Fintype K'] [Finite N] [Nonempty N] [Finite N']
  [Nonempty N'] [Finite M] [Nonempty M] (row : I' ↪ I) (col : K' ≃ K)

/-- Keep some of the equations, rename the unknowns, and add the noise t. -/
def resample (row : I' → I) (col : K' → K) (t : I' → F2) (y : (I → K → F2) × (I → F2)) : (I' → K' → F2) × (I' → F2) :=
  (fun i j => y.1 (row i) (col j), fun i => y.2 (row i) + t i)

theorem law_submatrix : (law fun (A : I → K → F2) i j => A (row i) (col j)) = unif _ :=
  (law_comp (law_restrict row.injective) fun (A : I' → K → F2) i j => A i (col j)).trans
    (law_pi_unif (X := fun (_ : I') (a : K → F2) j => a (col j)) fun _ => law_restrict col.injective)

theorem law_resample_unif (ν' : N' → F2) :
    (law fun p : (I' → N') × _ => resample row col (fun i => ν' (p.1 i)) p.2) = unif _ := by
  have each (t : I' → F2) : law (resample row col t) = unif _ :=
    law_pair_unif (Y := fun _ (y : I → F2) i => y (row i) + t i) (law_submatrix row col) fun _ =>
      (law_comp (law_restrict row.injective) (· + t)).trans (law_add_right t)
  exact (law_prod _).trans ((Law.bind_congr _ fun t : I' → N' => each fun i => ν' (t i)).trans (Law.bind_const ..))

/-- Resampling turns LPN samples into LPN samples. -/
theorem law_resample_lpn {ν : N → F2} {ν' : N' → F2} {μ : M → F2}
    (noise : (law fun t : N × N' => ν t.1 + ν' t.2) = law μ) :
    (law fun p : (I' → N') × _ => resample row col (fun i => ν' (p.1 i)) (lpn ν p.2)) = law (lpn μ) := by
  have pairs : (law fun (p : (I → N) × (I' → N')) i => (p.1 (row i), p.2 i)) = unif _ :=
    (law_comp_fst (fun _ : I' → N' => law_restrict (Ω := N) row.injective) fun p i => (p.1 i, p.2 i)).trans
      (law_pi_pair_unif (X := fun (_ : I') (p : N × N') => p) fun _ => law_id)
  have fewer := law_comp (law_pair_unif (law_submatrix row col) fun _ =>
    law_pair_unif (law_restrict (Ω := F2) col.injective) fun _ => pairs) (lpn fun t : N × N' => ν t.1 + ν' t.2)
  have same : law (lpn (I := I') (K := K') fun t : N × N' => ν t.1 + ν' t.2) = law (lpn μ) :=
    law_prod_congr fun A => law_prod_congr fun σ =>
      law_comp_congr (law_pi_congr fun _ : I' => noise) fun y => (A, fun i => ∑ j, A i j * σ j + y i)
  let τ : (I' → N') × (I → K → F2) × (K → F2) × (I → N) ≃ (I → K → F2) × (K → F2) × (I → N) × (I' → N') :=
    ⟨fun ω => (ω.2.1, ω.2.2.1, ω.2.2.2, ω.1), fun ω => (ω.2.2.2, ω.1, ω.2.1, ω.2.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← same, ← fewer, ← law_equiv τ]
  refine law_congr fun ⟨t, A, σ, n⟩ => Prod.ext rfl (funext fun i => ?_)
  show ∑ j, A (row i) j * σ j + ν (n (row i)) + ν' (t i) =
    ∑ j, A (row i) (col j) * σ (col j) + (ν (n (row i)) + ν' (t i))
  rw [add_assoc, col.sum_comp fun j => A (row i) j * σ j]

end Resample

/-- One more die raises the noise rate a/b to exactly 2^-u. -/
theorem law_more_noise {a b u : ℕ} [NeZero b] [NeZero (2 ^ u * (b - 2 * a))] (low : a * 2 ^ u ≤ b) (two : 2 ≤ u) :
    (law fun t : Fin b × Fin (2 ^ u * (b - 2 * a)) => (if t.1.1 < a then 1 else 0) + if t.2.1 <
      b - a * 2 ^ u then (1 : F2) else 0) = law (rareBit (u := u)) := by
  have four : 4 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have quarter := (Nat.mul_le_mul_left a four).trans low
  have pos := NeZero.pos b
  have sign {Ω : Type} [Finite Ω] [Nonempty Ω] (f : Ω → F2) :
      ((unif Ω).ex fun ω => F2.sign (f ω)) = 1 - 2 * (unif Ω).pr fun ω => f ω = 1 := by
    simpa only [add_zero, (by decide : ∀ b : F2, b ≠ 0 ↔ b = 1)] using (unif Ω).ex_sign_add f fun _ => 0
  refine NoisyPredicate.lf_lawF2 (Eq.trans ?_ (pr_rareBit u).symm)
  have add {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (f : A → F2) (g : B → F2) :
      (1 - 2 * (unif B).pr fun t => g t = 1) * (1 - 2 * (unif A).pr fun t => f t = 1) =
        1 - 2 * (unif (A × B)).pr fun t => f t.1 + g t.2 = 1 := by
    rw [← sign, ← sign, ← sign, ← ex_mul_ex, ex_unif_pair]
    simp only [F2.sign_add]
  have product := add (fun t : Fin b => if t.1 < a then 1 else 0)
    fun t : Fin (2 ^ u * (b - 2 * a)) => if t.1 < b - a * 2 ^ u then 1 else 0
  rw [pr_die (le_trans (by omega) (Nat.mul_le_mul_right _ four)), pr_die (show a ≤ b by omega)] at product
  have gap : (0 : ℝ) < (b - 2 * a : ℕ) := Nat.cast_pos.2 (by omega)
  have biases :
      (1 - 2 * ((b - a * 2 ^ u : ℕ) / (2 ^ u * (b - 2 * a) : ℕ))) * (1 - 2 * (a / b)) = 1 - 2 * (1 / 2 ^ u : ℝ) := by
    have : (b : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    rw [Nat.cast_sub low, Nat.cast_sub (show 2 * a ≤ b by omega)]
    push_cast
    ring
  rw [pr_law]
  linarith

/-- Resampling keeps LPN pseudorandom. -/
theorem LooksUniform.resample {α : Type} [HasInput α] {e : α → Unif.Tree} {I I' K K' N N' M : α → Type}
    [∀ a, Coded (I a)]
    [∀ a, Finite (I a)] [∀ a, Coded (I' a)] [∀ a, Finite (I' a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)]
    [∀ a, Coded (K' a)] [∀ a, Fintype (K' a)] [∀ a, Finite (N a)] [∀ a, Nonempty (N a)] [∀ a, Coded (N' a)]
    [∀ a, Finite (N' a)] [∀ a, Nonempty (N' a)] [∀ a, Finite (M a)] [∀ a, Nonempty (M a)] {ν : ∀ a, N a → F2}
    {μ : ∀ a, M a → F2} (h : LooksUniform e fun a => lpn (I := I a) (K := K a) (ν a)) (ν' : ∀ a, N' a → F2)
    (noise : ∀ a, (law fun t : N a × N' a => ν a t.1 + ν' a t.2) = law (μ a)) (hI : Listed e I) (hI' : Listed e I')
    (hK : Listed e K) (hK' : Listed e K') (fewer : ∀ a, Nat.card (I' a) ≤ Nat.card (I a))
    (same : ∀ a, Nat.card (K' a) = Nat.card (K a)) (hN : Coins e N') (hν : PTime (ext e N') fun p => ν' p.1 p.2) :
    LooksUniform e fun a => lpn (I := I' a) (K := K' a) (μ a) := by
  obtain ⟨row, hrow⟩ := hI'.exists_embedding hI fewer
  obtain ⟨col, hcol⟩ := hK'.exists_equiv hK same
  replace hrow := hrow.unlam
  replace hcol := hcol.unlam
  have noisier := Secure.step (X := fun a => lpn (ν a)) (Y := fun a (y : (I a → K a → F2) × (I a → F2)) => y) h
    (fun a (t : I' a → N' a) => NoAdvice.resample (row a) (col a) fun i => ν' a (t i)) (by ptime)
    (by unfold NoAdvice.resample; ptime)
  rwa [funext fun a => law_resample_lpn (row a) (col a) (noise a),
    funext fun a => law_resample_unif (row a) (col a) (ν' a)] at noisier

/-- In dimension 2^(qu) and at the noise rate 2^-u, up to 2^(quC) samples look uniform to algorithms with time T. -/
def LpnSecure (q C : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ ⦃α : Type⦄ [HasInput α] ⦃e : α → Unif.Tree⦄ (u : α → ℕ) (I : α → Type) [∀ a, Coded (I a)] [∀ a, Finite (I a)],
    LogSize e u → WithinBudget T u → Listed e I → (∀ a, 2 ≤ u a ∧ Nat.card (I a) ≤ 2 ^ (q * u a * C)) →
    LooksUniform e fun a => lpn (I := I a) (K := V (q * u a)) (rareBit (u := u a))

/-- **The assumption on LPN gives its working form,** with a noise rate of exactly 2^-u. -/
theorem LpnHard.lpnSecure {a b T : ℕ → ℕ} {q C : ℕ} (low : LowNoise a b) (hT : Regime T)
    (hard : HardAgainst (LpnHard q C a b) T) : LpnSecure q C T := by
  intro α _ e u I _ _ hu budget hI sizes
  obtain ⟨ha, hb⟩ := low.ptime hu.two_pow
  have inhabited (u) : NeZero (b u) := ⟨(low.pos u).ne'⟩
  have inhabited (x) : NeZero (2 ^ u x * (b (u x) - 2 * a (u x))) := ⟨(Nat.mul_pos (Nat.two_pow_pos _) (by
    have :=
      (Nat.mul_le_mul_left (a (u x)) (show 4 ≤ _ from Nat.pow_le_pow_right two_pos (sizes x).1)).trans (low.low (u x))
    have := low.pos (u x)
    omega)).ne'⟩
  have hn := hu.two_pow.powConst q
  have unknowns := (hu.const_mul q).cube
  have := hu.two_pow
  have given := LpnHard.secure low hT hard hu.ptime.pbound budget
  exact LooksUniform.resample given
    (fun x (t : Fin (2 ^ u x * (b (u x) - 2 * a (u x)))) => if t.1 < b (u x) - a (u x) * 2 ^ u x then 1 else 0)
    (fun x => law_more_noise (low.low (u x)) (sizes x).1) (.fin (hn.powConst C)) hI (.fin hn) unknowns
    (fun x => by simpa only [Nat.card_fin, ← pow_mul, mul_comm q] using (sizes x).2) (by simp [← pow_mul, mul_comm q])
    (by ptime) (by ptime)

end NoAdvice
