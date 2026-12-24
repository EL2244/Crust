import LossyFunctions.Hybrids.Pseudorandom

/-!
# Adding a fixed function to a pseudorandom one
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] [Attackers] {s t : Scale} {K Y : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (Y i)] [∀ i, Data (K i)]
  [∀ i, Data (Y i)] [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)] {m : Index → ℕ}

/-- An observer does not notice if a small function is added to a pseudorandom one. It is added at one input after
another, and each time the value there may as well be uniform. -/
theorem IsPRF.add {f : ∀ i, K i → Str (m i) → Y i} (hf : IsPRF s t f) (hm : Poly s m) {F : ∀ i, (Str (m i) → Y i) → ℝ}
    (hF : Observer t F) {g : ∀ i, Str (m i) → Y i} (hg : Small t g) :
    (fun i => (unif (K i)).ex fun k => F i (f i k)) ~[s]
      fun i => (unif (K i)).ex fun k => F i fun x => f i k x + g i x := by
  let H (i θ) (h : Str (m i) → Y i) := F i fun x => if num x < θ then h x + g i x else h x
  refine (Near.chain (m := fun i => 2 ^ m i) (fun i θ => (unif (K i)).ex fun k => H i θ (f i k)) (by small)
    fun θ hθ => ?_).congr (by simp [H]) (by simp [H, num_lt])
  have fresh (θ' : Index → ℕ) := hf.resample (fun i => H i (θ' i))
    (fun h hh => hF (fun i k x => if num x < θ' i then h i k x + g i x else h i k x) (by small))
    fun i => bin (m i) (θ i)
  refine ((fresh θ).trans (.of_eventuallyEq (hθ.mono fun i hθ => Law.ex_congr _ fun k => ?_))).trans
    (fresh fun i => θ i + 1).symm
  rw [← ex_unif_comp (law_add_right (g i (bin (m i) (θ i))))]
  refine Law.ex_congr _ fun y => congrArg (F i) (funext fun x => ?_)
  by_cases e : x = bin (m i) (θ i)
  · simp [e, num_bin hθ]
  · have ne : num x ≠ θ i := fun h => e (by rw [← h, bin_num])
    simp only [update_of_ne e, show num x < θ i + 1 ↔ num x < θ i by omega]

end LossyFunctions
