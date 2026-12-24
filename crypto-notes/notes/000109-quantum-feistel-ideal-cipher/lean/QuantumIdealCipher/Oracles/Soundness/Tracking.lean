import QuantumIdealCipher.Oracles.Soundness.OneQuery
import QuantumIdealCipher.Oracles.Query.Quantum
import QuantumIdealCipher.Background.ActsOn

/-! # Many queries: how the error grows

`Tracks t U T` says that the operator `T` does to the compressed oracle nearly what the computation `U`, with its `t`
queries, does to the embedded state. It holds for one query and for a unitary without queries, and it passes to products
and to direct sums. -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset Matrix Shared.Quantum
open scoped Kronecker
variable {σ : Shape} {s n t t' : ℕ} {R : Type} [Fintype R]

/-- The representation of a joint state of a register and the compressed oracle. -/
def repAll (φ : R → SetState σ n) : Ket (R × Memory σ s n) := fun p => rep (φ p.1) p.2

/-- A bound for the relative error of one query, if the table has `s` cells. -/
def queryError (σ : Shape) (s n : ℕ) : ℝ := 4 * √(3 * s / Fintype.card (σ.Block (Word n)))

theorem queryError_nonneg : 0 ≤ queryError σ s n := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem one_le_growth : 1 ≤ (1 + queryError σ s n) ^ t := one_le_pow₀ (le_add_of_nonneg_right queryError_nonneg)

/-- The state has no set with more than `k` entries. -/
def AtMost (k : ℕ) (φ : R → SetState σ n) : Prop := ∀ r I, k < I.card → φ r I = 0

/-- `φ'` follows `φ` as the embedding of `U ψ` follows that of `ψ`. A query can remove one entry, so what is said about
sets of `m` entries afterwards rests on sets of `m + t` entries before. -/
structure Follows (s t : ℕ) (U : Oracle σ (Word n) → Op R) (φ φ' : R → SetState σ n) : Prop where
  /-- At most `t` entries are added. -/
  size : ∀ k, AtMost k φ → AtMost (k + t) φ'
  /-- At most `t` entries are removed. -/
  length_le : ∀ m, m + t ≤ s → length (·.card ≤ m) φ' ≤ length (·.card ≤ m + t) φ
  /-- The distance from an embedded state hardly grows. -/
  error_le : ∀ m, m + t ≤ s → t * queryError σ s n ≤ 2 → ∀ ψ,
    length (·.card ≤ m) (embedAll (fun O => U O *ᵥ ψ O) - φ') ≤
      (1 + queryError σ s n) ^ t * length (·.card ≤ m + t) (embedAll ψ - φ) +
        ((1 + queryError σ s n) ^ t - 1) * length (·.card ≤ m + t) φ

namespace Follows
variable {U U' : Oracle σ (Word n) → Op R} {φ φ' φ'' : R → SetState σ n}

/-- One query. -/
theorem respond (z : Point σ (Word n)) {U : Oracle σ (Word n) → Op (σ.Block (Word n))}
    (hU : ∀ O ψ, U O *ᵥ ψ = fun y => ψ (y + O.answer z)) (φ : σ.Block (Word n) → SetState σ n) :
    Follows s 1 U φ (respond s z φ) where
  size _ small y _ large := respond_eq_zero small y large
  length_le _ room := length_respond_le φ room
  error_le m room small ψ := by
    rw [Nat.cast_one, one_mul, queryError] at small
    simp only [hU, pow_one, add_sub_cancel_left]
    exact error_respond_le ψ φ (Real.sqrt_nonneg _) (by linarith) (Real.sq_sqrt (by positivity)).ge room

/-- A unitary without queries commutes with the embedding, and may be counted as any number of queries. -/
theorem const [DecidableEq R] {V : Op R} (hV : IsUnitary V) (t : ℕ) (φ : R → SetState σ n) :
    Follows s t (fun _ => V) φ fun r I => (V *ᵥ (φ · I)) r := by
  have keeps (m : ℕ) (χ : R → SetState σ n) :
      length (·.card ≤ m) (fun r I => (V *ᵥ (χ · I)) r) ≤ length (·.card ≤ m + t) χ :=
    (length_congr fun I => hV.normSq_mulVec (χ · I)).trans_le (length_mono (fun _ h => Nat.le_add_right_of_le h) _)
  refine ⟨fun k small r I large => ?_, fun m _ => keeps m φ, fun m _ _ ψ => ?_⟩
  · exact sum_eq_zero fun r' _ => mul_eq_zero_of_right _ (small r' I (by omega))
  have commutes : (embedAll (fun O => V *ᵥ ψ O) - fun r I => (V *ᵥ (φ · I)) r) =
      fun r I => (V *ᵥ ((embedAll ψ - φ) · I)) r := by
    funext r I
    simp only [Pi.sub_apply, embedAll, mulVec, dotProduct, embed_sum, mul_sub, sum_sub_distrib]
  rw [commutes]
  calc _ ≤ length (·.card ≤ m + t) (embedAll ψ - φ) := keeps m _
    _ ≤ _ := le_mul_of_one_le_left (length_nonneg _) one_le_growth
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 one_le_growth) (length_nonneg _))

/-- One computation after another. -/
theorem mul (second : Follows s t' U' φ' φ'') (first : Follows s t U φ φ') :
    Follows s (t' + t) (fun O => U' O * U O) φ φ'' where
  size k small := by
    rw [add_comm t', ← add_assoc]
    exact second.size _ (first.size k small)
  length_le m room := by
    rw [← add_assoc] at room ⊢
    exact (second.length_le m (by omega)).trans (first.length_le _ room)
  error_le m room small ψ := by
    have part {u : ℕ} (le : u ≤ t' + t) : u * queryError σ s n ≤ 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) queryError_nonneg).trans small
    rw [← add_assoc] at room ⊢
    simp only [← mulVec_mulVec]
    calc _ ≤ _ := second.error_le m (by omega) (part (by omega)) fun O => U O *ᵥ ψ O
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (first.error_le _ room (part (by omega)) ψ) (zero_le_one.trans one_le_growth))
          (mul_le_mul_of_nonneg_left (first.length_le _ room) (sub_nonneg.2 one_le_growth))
      _ = _ := by ring

end Follows

/-! ## Direct sums -/

section Sums
variable {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)] (e : (Σ a, B a) ≃ R)

/-- An inequality between lengths that holds in each of several orthogonal blocks holds for their sum. -/
theorem length_le_of_blocks {Z Z' : Finset (Entry σ (Word n)) → Prop} {φ χ ω : R → SetState σ n} {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (blocks : ∀ a, length Z (fun b => φ (e ⟨a, b⟩)) ≤
      α * length Z' (fun b => χ (e ⟨a, b⟩)) + β * length Z' fun b => ω (e ⟨a, b⟩)) :
    length Z φ ≤ α * length Z' χ + β * length Z' ω := by
  let lengths (Z) (χ : R → SetState σ n) : Ket A := fun a => (length Z fun b => χ (e ⟨a, b⟩) : ℝ)
  have pythagoras (Z χ) : length Z χ = ‖lengths Z χ‖₂ := by
    rw [norm₂_eq_sqrt, length, ← e.sum_comp, Fintype.sum_sigma]
    exact congrArg _ (sum_congr rfl fun a _ => by rw [Complex.norm_of_nonneg (length_nonneg _), length_sq])
  calc length Z φ = ‖lengths Z φ‖₂ := pythagoras Z φ
    _ ≤ ‖(α : ℂ) • lengths Z' χ + (β : ℂ) • lengths Z' ω‖₂ := by
        refine norm₂_le_norm₂.2 (normSq_le_of_norm_le fun a => ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lengths, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        rw [Complex.norm_of_nonneg (length_nonneg _), Complex.norm_of_nonneg ((length_nonneg _).trans (blocks a))]
        exact blocks a
    _ ≤ _ := norm₂_add_le _ _
    _ = _ := by simp only [norm₂_smul, Complex.norm_of_nonneg hα, Complex.norm_of_nonneg hβ, pythagoras]

theorem Follows.sum {U : Oracle σ (Word n) → Op R} {V : ∀ a, Oracle σ (Word n) → Op (B a)} {φ φ' : R → SetState σ n}
    (hU : ∀ a O, ActsOn (U O) (fun b => e ⟨a, b⟩) (V a O))
    (h : ∀ a, Follows s t (V a) (fun b => φ (e ⟨a, b⟩)) fun b => φ' (e ⟨a, b⟩)) : Follows s t U φ φ' where
  size k small := e.surjective.forall.2 fun ⟨a, b⟩ => (h a).size k (fun _ => small _) b
  length_le m room := by
    have blocks := length_le_of_blocks e (Z := (·.card ≤ m)) (Z' := (·.card ≤ m + t)) (φ := φ') (χ := φ) (ω := φ)
      zero_le_one le_rfl
    simp only [one_mul, zero_mul, add_zero] at blocks
    exact blocks fun a => (h a).length_le m room
  error_le m room small ψ := by
    refine length_le_of_blocks e (zero_le_one.trans one_le_growth) (sub_nonneg.2 one_le_growth) fun a => ?_
    have block := (h a).error_le m room small fun O b => ψ O (e ⟨a, b⟩)
    simp only [← funext (hU a _ _)] at block
    exact block

end Sums

/-! ## Operators on the memory -/

/-- `T` maps represented states to represented states, which follow one another as `U` demands. -/
def Tracks (t : ℕ) (U : Oracle σ (Word n) → Op R) (T : Op (R × Memory σ s n)) : Prop :=
  ∀ φ, ∃ φ', T *ᵥ repAll φ = repAll φ' ∧ Follows s t U φ φ'

namespace Tracks
variable {U U' : Oracle σ (Word n) → Op R} {T T' : Op (R × Memory σ s n)}

theorem mul (second : Tracks t' U' T') (first : Tracks t U T) : Tracks (t' + t) (fun O => U' O * U O) (T' * T) := by
  intro φ
  obtain ⟨φ', run, follows⟩ := first φ
  obtain ⟨φ'', run', follows'⟩ := second φ'
  exact ⟨φ'', by rw [← mulVec_mulVec, run, run'], follows'.mul follows⟩

theorem const [DecidableEq R] {V : Op R} (hV : IsUnitary V) (t : ℕ) :
    Tracks t (fun _ => V) (V ⊗ₖ (1 : Op (Memory σ s n))) := by
  refine fun φ => ⟨_, funext fun p => ?_, .const hV t φ⟩
  exact (kronecker_one_mulVec ..).trans (rep_sum _ φ _).symm

theorem sum {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)] (e : (Σ a, B a) ≃ R)
    {V : ∀ a, Oracle σ (Word n) → Op (B a)} {S : ∀ a, Op (B a × Memory σ s n)} (h : ∀ a, Tracks t (V a) (S a))
    (hU : ∀ a O, ActsOn (U O) (fun b => e ⟨a, b⟩) (V a O)) (hT : ∀ a, ActsOn T (fun p => (e ⟨a, p.1⟩, p.2)) (S a)) :
    Tracks t U T := by
  intro φ
  choose block run follows using fun a => h a fun b => φ (e ⟨a, b⟩)
  obtain ⟨φ', glued⟩ : ∃ φ' : R → SetState σ n, ∀ p, φ' (e p) = block p.1 p.2 :=
    ⟨(fun p => block p.1 p.2) ∘ e.symm, fun p => by rw [Function.comp_apply, e.symm_apply_apply]⟩
  refine ⟨φ', funext fun ⟨r, m⟩ => ?_, .sum e hU fun a => ?_⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective r
    exact (hT a _ (b, m)).trans ((congrFun (run a) (b, m)).trans (congrArg (rep · m) (glued ⟨a, b⟩).symm))
  · simpa only [glued] using follows a

end Tracks
end QuantumIdealCipher.Compressed
