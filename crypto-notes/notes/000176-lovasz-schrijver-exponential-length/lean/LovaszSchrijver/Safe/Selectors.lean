import LovaszSchrijver.Safe.PseudoDensity

/-!
# Selectors (Definition 5.2)

Each edge has a block for each element of `K`, and the cell `σ` of a column records the bit that each block encodes. A
selector `κ` says which block of each edge holds the true bit. With the cell `s` of a row, it turns a pseudo-density for
the hidden bits into one for `σ`.
-/

noncomputable section

namespace LSLowerBound
open Finset

variable {E K : Type}

/-- The hidden bits of a row in the cell `s` and a column in the cell `σ`. -/
def decode (κ : E → K) (s : E → Bool) (σ : E × K → Bool) : E → Bool := fun e => s e ^^ σ (e, κ e)

theorem selected_injective (κ : E → K) : Function.Injective fun e => (e, κ e) := fun _ _ h => congrArg Prod.fst h

variable [Fintype E]

/-- The selected coordinates of a uniform function are uniform. -/
theorem law_selected [Fintype K] (A : Type) [Finite A] [Nonempty A] (κ : E → K) :
    (law fun (σ : E × K → A) e => σ (e, κ e)) = unif (E → A) := by
  rw [law, unif_pi, Law.pi_map_comp _ (selected_injective κ), unif_pi]

theorem law_decode [Fintype K] (κ : E → K) (s : E → Bool) : law (decode κ s) = unif (E → Bool) :=
  (law_comp (law_selected Bool κ) fun z e => s e ^^ z e).trans <|
    law_bijective (Function.Involutive.bijective fun z => by simp)

variable [DecidableEq E] [DecidableEq K]

/-- The edges whose selected coordinate lies in `U`. -/
def edgesOf (κ : E → K) (U : Finset (E × K)) : Finset E := {e | (e, κ e) ∈ U}

@[simp] theorem mem_edgesOf {κ : E → K} {U : Finset (E × K)} {e : E} : e ∈ edgesOf κ U ↔ (e, κ e) ∈ U := by
  simp [edgesOf]

theorem card_edgesOf_le (κ : E → K) (U : Finset (E × K)) : #(edgesOf κ U) ≤ #U :=
  card_le_card_of_injOn _ (fun _ he => mem_edgesOf.1 he) (selected_injective κ).injOn

theorem edgesOf_image (κ : E → K) (U : Finset E) : edgesOf κ (U.image fun e => (e, κ e)) = U := by
  ext e
  rw [mem_edgesOf, (selected_injective κ).mem_finset_image]

/-- The pseudo-density on the cube of column cells. -/
def PseudoDensity.select [Fintype K] {D : ℕ} {N : ℝ} (P : PseudoDensity E D N) (κ : E → K) (s : E → Bool) :
    PseudoDensity (E × K) D N where
  ν σ := P.ν (decode κ s σ)
  Safe U σ := P.Safe (edgesOf κ U) (decode κ s σ)
  bounded _ := P.bounded _
  safe_empty _ := P.safe_mono (fun e he => by simp at he) (P.safe_empty _)
  safe_congr same := P.safe_congr fun e he => by rw [decode, decode, same _ (mem_edgesOf.1 he)]
  safe_mono sub := P.safe_mono fun e he => mem_edgesOf.2 (sub (mem_edgesOf.1 he))
  marginal U hU := by
    obtain ⟨c, hc, marginal⟩ := P.marginal (edgesOf κ U) ((card_edgesOf_le κ U).trans hU)
    refine ⟨c, hc, fun σ => ?_⟩
    rw [← marginal, ← ex_unif_comp (law_decode κ s)]
    refine Law.ex_congr _ fun σ' => congrArg P.ν (funext fun e => ?_)
    by_cases he : (e, κ e) ∈ U <;> simp [decode, he]

end LSLowerBound
