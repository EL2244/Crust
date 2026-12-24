import CircuitMinimization.Sums.Defs

/-! # Splitting a claim about a polynomial

Let Φ have degree below 2d, and write a point y as the sum of b₀ = w and b₁ = w + y. Every monomial of Φ(b₀ + b₁) has degree below d
in one of the two. So Φ(y) is the sum of two summands of degree below d in y, of which number s is determined by bₛ alone. By
interpolation, a value of a summand is a linear combination of few values of Φ. -/

noncomputable section
namespace CircuitMinimization.Sums.Locks
open Pke Finset
open Pke.Kdm (Str)

section Summands
variable {K σ : Type} [Field K]

/-- Moving the origin does not raise the degree. -/
theorem degLT_translate {Φ : (σ → K) → K} {d : ℕ} (low : DegLT Φ d) (b : σ → K) : DegLT (fun y => Φ (y + b)) d :=
  low.comp (φ := fun y => y + b) fun i => (DegLT.var i).add (DegLT.const (b i))

/-- The points at which summand number s reads Φ. -/
def node (s : F2) (θ : K) (b y : σ → K) : σ → K := if s = 1 then θ • b + (y + b) else θ • (y + b) + b

variable [Fintype K]

/-- Summand number s of Φ, for the interpolation weights ω. -/
def summand (ω : F2 → K → K) (s : F2) (Φ : (σ → K) → K) (b y : σ → K) : K := ∑ θ, ω s θ * Φ (node s θ b y)

variable (K σ) in
/-- Weights that split every polynomial of degree below 2d. -/
structure Splitting (d : ℕ) : Type where
  weight : F2 → K → K
  low : ∀ {Φ : (σ → K) → K}, DegLT Φ (2 * d) → ∀ s b, DegLT (summand weight s Φ b) d
  sum : ∀ {Φ : (σ → K) → K}, DegLT Φ (2 * d) → ∀ w y, Φ y = summand weight 0 Φ w y + summand weight 1 Φ (w + y) y

end Summands

variable {h : ℕ} {K : BinField h} {σ : Type} [Fintype σ] {d : ℕ}

variable (K σ) in
theorem splitting {i : ℕ} (room : i < h) : Nonempty (Splitting K σ (2 ^ i)) := by
  obtain ⟨ω₀, ω₁, split⟩ := exists_weights_split (K := K) (d := 2 ^ i)
    (by rw [K.card, ← pow_succ']; exact Nat.pow_le_pow_right two_pos room)
  refine ⟨⟨fun s => if s = 1 then ω₁ else ω₀, fun {Φ} low s b => ?_, fun {Φ} low w y => ?_⟩⟩
  · rcases F2.eq_zero_or_one s with rfl | rfl
    · exact degLT_translate ((split σ Φ low).1 b).1 b
    · exact degLT_translate ((split σ Φ low).1 b).2 b
  · have := (split σ Φ low).2 w (y + w)
    rw [← add_assoc, LinearBits.add_add_cancel_middle] at this
    simp only [summand, node, zero_ne_one, ite_true, ite_false]
    rw [← add_assoc y w y, LinearBits.add_add_cancel_middle, add_comm w y]
    exact this

/-- **Two claims for one.** To claim that a bit of Φ is e, choose a bit r and claim that the bit of summand s is r + s (e + 1). Let o
be the error in the claim for summand 0. If the original claim is true, then exactly the claim for s = o is true. If it is false, then
both claims are true for o = 0, and both are false for o = 1. -/
theorem Splitting.claim_iff (S : Splitting K σ d) (φ : K →+ F2) {Φ : (σ → K) → K} (low : DegLT Φ (2 * d))
    (z : K × (σ → K)) (w : σ → K) (r e s : F2) :
    r + s * (e + 1) = oracle φ (summand S.weight s Φ (w + when s z.2)) z ↔
      r + oracle φ (summand S.weight 0 Φ w) z = if e = oracle φ Φ z then s else 0 := by
  have sum : oracle φ Φ z = oracle φ (summand S.weight 0 Φ w) z + oracle φ (summand S.weight 1 Φ (w + z.2)) z := by
    simp only [oracle]
    rw [← map_add, ← mul_add, ← S.sum low]
  rw [sum]
  rcases F2.eq_zero_or_one s with rfl | rfl
  all_goals
    simp only [when_zero, when_one, add_zero]
    generalize oracle φ (summand S.weight 0 Φ w) z = u
    generalize oracle φ (summand S.weight 1 Φ (w + z.2)) z = v
    clear sum
    decide +revert

/-- The questions about Φ that answer the question z about a summand. -/
def Splitting.query (S : Splitting K σ d) (s : F2) (θ : K) (b : σ → K) (z : K × (σ → K)) : K × (σ → K) :=
  (z.1 * S.weight s θ, node s θ b z.2)

theorem Splitting.sum_query (S : Splitting K σ d) (φ : K →+ F2) (Φ : (σ → K) → K) (s : F2) (b : σ → K) (z : K × (σ → K)) :
    ∑ θ, oracle φ Φ (S.query s θ b z) = oracle φ (summand S.weight s Φ b) z := by
  simp only [oracle, Splitting.query, summand, mul_sum, map_sum, mul_assoc]

theorem Splitting.isAffine_query (S : Splitting K σ d) (s : F2) (θ : K) {α : Type} [Bits α] {b : α → σ → K}
    {z : α → K × (σ → K)} (hb : IsAffine b) (hz : IsAffine z) : IsAffine fun x => S.query s θ (b x) (z x) := by
  have weigh : IsAffine fun γ : K => γ * S.weight s θ := .of_additive fun _ _ => add_mul ..
  have scale : IsAffine fun y : σ → K => θ • y := .of_additive (smul_add θ)
  refine (weigh.comp hz.fst).prodMk ?_
  unfold node
  split_ifs
  · exact (scale.comp hb).add (hz.snd.add hb)
  · exact (scale.comp (hz.snd.add hb)).add hb

end CircuitMinimization.Sums.Locks
