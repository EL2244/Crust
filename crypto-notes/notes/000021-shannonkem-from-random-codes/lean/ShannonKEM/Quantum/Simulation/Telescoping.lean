import ShannonKEM.Quantum.Simulation.Freezing
import ShannonKEM.Quantum.Simulation.HashQuery.Prefix
import ShannonKEM.Quantum.Simulation.Tags
import ShannonKEM.Quantum.Chain.Rerouting
/-!
# Chains with given sums

In `withSums`, the chain of a challenge reads `R` only at the link 0. Each share is the sum of two
consecutive values, so the shares telescope. If the given sums are those of an independent random
function, the result is again a random function.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params Chain
variable {P : Params} {S j : ℕ} {seed : Seed} {xs : Fin S → P.Point} {R R' : P.Hash}
  {a b : Bits (Fin 256)} {sums : P.Point → Bits (Fin 256)}

/-! ## Shares -/

theorem isShort_piece (start : ℕ) (block : Block) : IsShort (piece start block) :=
  fun _ h => ite_eq_right (Nat.not_lt.2 h)

theorem IsShort.add (ha : IsShort a) (hb : IsShort b) : IsShort (a + b) :=
  fun i h => by rw [Pi.add_apply, ha i h, hb i h, add_zero]

theorem IsShort.ite (p : Prop) [Decidable p] (ha : IsShort a) : IsShort (if p then a else 0) := by
  split_ifs
  exacts [ha, fun _ _ => rfl]

theorem isShort_chainSum (H : P.Hash) (seed x) : IsShort (chainSum H seed x) := fun i h => by
  rw [chainSum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => isShort_piece _ _ i h

theorem link_add_asShare (block : Block) : piece 0 (block + asShare a) = piece 0 block := by
  funext i
  simp only [piece_apply (Nat.zero_le _), Pi.add_apply, asShare]
  split_ifs <;> first | omega | rfl | exact add_zero _

theorem share_add_asShare (block : Block) (short : IsShort a) :
    piece 208 (block + asShare a) = piece 208 block + a := by
  rw [piece_add le_rfl]
  refine congrArg _ (funext fun i => ?_)
  rw [piece_apply le_rfl]
  split_ifs with low
  · rw [asShare, ite_eq_left (by dsimp only; omega), Nat.add_sub_cancel_left, bitAt_val]
  · exact (short i (by omega)).symm

/-! ## The sums -/

variable (chain : 0 < P.κ ∧ P.κ ≤ 2 ^ 13)
include chain

theorem withSums_step (hj : j < P.κ) (s : Fin S) (l) :
    withSums seed xs sums R (hashInput 6 j seed l (xs s)) =
      R (hashInput 6 j seed (l + if j = 0 then 0 else piece 0 (stepBefore seed R (xs s) j)) (xs s)) +
        asShare (piece 208 (stepBefore seed R (xs s) j) + if j = 0 then sums (xs s) else 0) := by
  have block : blockOf (hashInput 6 j seed l (xs s)) = j := blockOf_hashInput (by decide) (by omega)
  rw [withSums, ite_eq_left ⟨useOf_hashInput, rfl, by rwa [block], s, rfl⟩]
  simp only [block, linkOf_hashInput, pointOf_hashInput]

theorem withSums_on_chain (s : Fin S) (hj : j < P.κ) :
    withSums seed xs sums R (hashInput 6 j seed (link (withSums seed xs sums R) seed (xs s) j) (xs s)) =
      stepBefore seed R (xs s) (j + 1) +
        asShare (piece 208 (stepBefore seed R (xs s) j) + if j = 0 then sums (xs s) else 0) := by
  have next (j) : R (hashInput 6 j seed 0 (xs s)) = stepBefore seed R (xs s) (j + 1) := by
    rw [stepBefore, ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel]
  induction j with
  | zero => rw [withSums_step chain hj, link, ite_eq_left rfl, add_zero, next]
  | succ j ih =>
    rw [withSums_step chain hj, link, ih (by omega), link_add_asShare, ite_eq_right j.succ_ne_zero,
      ZModModule.add_self, next]

/-- **The shares telescope to the given sum.** -/
theorem chainSum_withSums (s : Fin S) (short : IsShort (sums (xs s))) :
    chainSum (withSums seed xs sums R) seed (xs s) = sums (xs s) := by
  let U (j : ℕ) := piece 208 (stepBefore seed R (xs s) j)
  have telescope (n : ℕ) :
      ∑ j ∈ Finset.range (n + 1), (U (j + 1) + (U j + if j = 0 then sums (xs s) else 0)) =
        U (n + 1) + (U 0 + sums (xs s)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ite_eq_right n.succ_ne_zero, add_zero, add_comm, ← add_assoc,
        Chain.add_add_cancel]
  obtain ⟨n, length⟩ : ∃ n, P.κ = n + 1 := ⟨P.κ - 1, by omega⟩
  have closed : U (n + 1) = U 0 := by simp [U, stepBefore, length]
  rw [chainSum, Finset.sum_congr rfl (g := fun j => U (j + 1) + (U j + if j = 0 then sums (xs s) else 0))
      fun j hj => by
        rw [withSums_on_chain chain s (Finset.mem_range.1 hj),
          share_add_asShare _ ((isShort_piece _ _).add (short.ite _))],
    length, telescope, closed, ← add_assoc, ZModModule.add_self, zero_add]

/-! ## The result is a random function -/

/-- Add `δ x` to the first share of each point `x`. -/
def shiftSums (δ : P.Point → Bits (Fin 256)) (H : P.Hash) : P.Hash :=
  fun q => H q + asShare (if blockOf q = 0 then δ (pointOf q) else 0)

theorem chainSum_shiftSums {δ : P.Point → Bits (Fin 256)} (H : P.Hash) {x} (short : IsShort (δ x)) :
    chainSum (shiftSums δ H) seed x = chainSum H seed x + δ x := by
  have links (j) : link (shiftSums δ H) seed x j = link H seed x j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [link, link, ih, shiftSums, link_add_asShare]
  have first : δ x = ∑ j ∈ Finset.range P.κ, if j = 0 then δ x else 0 := by simp [chain.1]
  rw [first, chainSum, chainSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [links, shiftSums, blockOf_hashInput (by decide) (by omega), pointOf_hashInput,
    share_add_asShare _ (short.ite _)]

/-- All that `withSums` forgets about `R` is the value at the end of each chain. -/
theorem eq_of_withSums (same : withSums seed xs sums R = withSums seed xs sums R')
    (ends : ∀ s, piece 208 (stepBefore seed R (xs s) 0) = piece 208 (stepBefore seed R' (xs s) 0)) :
    R = R' := by
  have steps (s j) (hj : j < P.κ) :
      ∀ l, R (hashInput 6 j seed l (xs s)) = R' (hashInput 6 j seed l (xs s)) := by
    induction j with
    | zero =>
      intro l
      have h := congrFun same (hashInput 6 0 seed l (xs s))
      simp only [withSums_step chain hj, ends, ite_true, add_zero] at h
      exact add_right_cancel h
    | succ j ih =>
      intro l
      have before : stepBefore seed R (xs s) (j + 1) = stepBefore seed R' (xs s) (j + 1) := by
        simp only [stepBefore, ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel, ih (by omega)]
      have h := congrFun same
        (hashInput 6 (j + 1) seed (l + piece 0 (stepBefore seed R' (xs s) (j + 1))) (xs s))
      simp only [withSums_step chain hj, before, ite_eq_right j.succ_ne_zero, Chain.add_add_cancel] at h
      exact add_right_cancel h
  funext q
  by_cases step : IsChainStep seed xs q
  · obtain ⟨use, own, level, s, point⟩ := step
    rw [← HashQuery.hashInput_fields q, use, own, ← point, steps s _ level]
  · have h := congrFun same q
    rwa [withSums, withSums, ite_eq_right step, ite_eq_right step] at h

/-- **Giving a random function the chain sums of another leaves it random.** -/
theorem ex_withSums (φ : P.Hash → ℝ) :
    (unif (P.Hash × P.Hash)).ex (fun p => φ (withSums seed xs (chainSum p.1 seed) p.2)) =
      (unif P.Hash).ex φ := by
  -- The other function takes over what is forgotten, as its new sums. Then nothing is lost.
  let δ (A R : P.Hash) (x : P.Point) : Bits (Fin 256) :=
    if ∃ s, xs s = x then chainSum A seed x + piece 208 (stepBefore seed R x 0) else 0
  have kept (A R s) :
      chainSum (shiftSums (δ A R) A) seed (xs s) = piece 208 (stepBefore seed R (xs s) 0) := by
    rw [chainSum_shiftSums chain A (δ := δ A R) (((isShort_chainSum A _ _).add (isShort_piece _ _)).ite _),
      show δ A R (xs s) = _ from ite_eq_left ⟨s, rfl⟩, ← add_assoc, ZModModule.add_self, zero_add]
  refine ex_unif_comp (law_fst_of_bijective (Finite.injective_iff_bijective.1 (?_ :
    Injective fun p : P.Hash × P.Hash =>
      (withSums seed xs (chainSum p.1 seed) p.2, shiftSums (δ p.1 p.2) p.1)))) φ
  rintro ⟨A, R⟩ ⟨A', R'⟩ h
  obtain ⟨first, second⟩ := Prod.mk.inj h
  dsimp only at first second
  have sums (s) : chainSum A seed (xs s) = chainSum A' seed (xs s) := by
    rw [← chainSum_withSums (R := R) chain s (isShort_chainSum A seed _), first,
      chainSum_withSums chain s (isShort_chainSum A' seed _)]
  have ends (s) := (kept A R s).symm.trans (by rw [second, kept] :
    _ = piece 208 (stepBefore seed R' (xs s) 0))
  have shift : δ A R = δ A' R' := funext fun x =>
    ite_congr rfl (fun ⟨s, hs⟩ => by rw [← hs, sums, ends]) fun _ => rfl
  rw [shift] at second
  obtain rfl : A = A' := funext fun q => add_right_cancel (congrFun second q)
  rw [eq_of_withSums chain first ends]

end ShannonKEM.KEM.Simulation
