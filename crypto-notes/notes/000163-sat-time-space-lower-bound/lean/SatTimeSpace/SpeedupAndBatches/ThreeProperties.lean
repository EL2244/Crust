import SatTimeSpace.Slowdown.Hypothesis
/-!
# Three properties

Each says that something is accepted in a certain nondeterministic time, wherever the algorithm `W`
is correct. In `NTime ok P n`, the first argument is that proviso, the second is what is accepted,
and the third is the logarithm of the time. A computation of the paper's class D is given by its
first configuration `start` and its function `step`, and "computing" its result means accepting the
pairs of an input and the correct result.
-/
namespace SatTimeSpace
variable {c : ℚ}

/-- **Speedup(ν).** The result of 2^a steps in small space, on a short input, is verified in
nondeterministic time 2^(ν a). -/
def Speedup (W : Algorithm c) (ν : ℚ) : Prop :=
  ∀ (α σ : Type) [Enc α] [Data α] [Enc σ] [Data σ] (g : α → Tree) (a S : α → ℕ)
    (start : α → σ) (step : α → σ → σ),
    PolyTime g → Small a → Small S → PolyTime start → PolyTime2 step →
    (∀ p, ∀ j ≤ 2 ^ a p, sz ((step p)^[j] (start p)) ≤ S p) →
    NTime (fun z : α × σ => W.Correct (g z.1))
      (fun z => (step z.1)^[2 ^ a z.1] (start z.1) = z.2)
      (fun z => ν * (a z.1 : ℚ))

/-- **Batch(β).** If y ≥ β a, then the results of H ≤ 2^(R + y) such computations are verified in
nondeterministic time 2^(R + c y). For y = β a and H = 2^(R + y), this is 2^((c - 1) β a) for each.
The paper's R is R + y. Here `inst z j` is the input and the claimed result of computation number
`j`. -/
def Batch (W : Algorithm c) (β : ℚ) : Prop :=
  ∀ (α ι σ τ : Type) [Enc α] [Data α] [Enc ι] [Data ι] [Enc σ] [Data σ] [Enc τ]
    (g : α → Tree) (a R y Z H : α → ℕ) (S : α × ι → ℕ) (start : α × ι → σ)
    (step : α × ι → σ → σ) (π : τ → α) (inst : τ → ℕ → ι × σ),
    PolyTime g → Small a → Small R → Small y → Small Z → PolyTime H → Small S → PolyTime start →
    PolyTime2 step → PolyTime π → PolyTime2 inst →
    (∀ p, ∀ j ≤ 2 ^ a p.1, sz ((step p)^[j] (start p)) ≤ S p) →
    (∀ p, H p ≤ 2 ^ (R p + y p)) → ((fun p => β * (a p : ℚ)) ≼ fun p => (y p : ℚ)) →
    NTime (fun z : τ => W.Correct (g (π z)))
      (fun z => ∀ j < H (π z), sz (inst z j) ≤ Z (π z) ∧
        (step (π z, (inst z j).1))^[2 ^ a (π z)] (start (π z, (inst z j).1)) = (inst z j).2)
      (fun z => (R (π z) : ℚ) + c * (y (π z) : ℚ))

/-- **Complement(γ).** Let X have 2^x bits. If the truth value of `Q X i` is computed in
nondeterministic time 2^(γ x), then `∀ i < I, Q X i` is accepted in nondeterministic time
2^(c x). -/
def Complement (W : Algorithm c) (γ : ℚ) : Prop :=
  ∀ (α : Type) [Enc α] [Data α] (g : α → Tree) (x I : α → ℕ) (Q : α → BitArray → ℕ → Prop),
    PolyTime g → Small x → PolyTime I → (∀ p, I p ≤ 2 ^ x p) →
    SingleValued W g Q (fun p => γ * (x p : ℚ)) →
    NTime (fun z : α × BitArray => W.Correct (g z.1))
      (fun z => z.2.logLength = x z.1 ∧ ∀ i < I z.1, Q z.1 z.2 i)
      (fun z => c * (x z.1 : ℚ))

end SatTimeSpace
