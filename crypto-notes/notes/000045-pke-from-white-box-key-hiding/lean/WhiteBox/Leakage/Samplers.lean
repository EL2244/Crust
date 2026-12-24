import Shared.Probability.Sampling
import WhiteBox.Leakage.Impostor

/-!
# Two cases in which consistent inputs are easy to sample (Sections 3.1 and 6.1)

With few tables, trial and error finds one. With affine rounds, linear algebra does.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Matrix

/-! ## Trial and error -/

/-- A random value is likely to come up again in `N` more trials, if `N` is much larger than the number of values. -/
theorem ex_never_again {C : Type} [Fintype C] (μ : Law C) {N : ℕ} (pos : 0 < N) :
    (μ.ex fun c => (1 - μ.mass c) ^ N) ≤ Fintype.card C / N := by
  rw [μ.ex_eq_sum_mass, div_eq_mul_one_div, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  have nonneg := μ.mass_nonneg c
  refine (mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_inv nonneg (μ.mass_le_one c) N) nonneg).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

namespace Generator
variable {p : Params} (G : Generator p)

/-- The first of `N` random inputs that is consistent. -/
def trialAndError (N : ℕ) : G.Transcript → Law (Block p) := fun (W, r, c, s, _) =>
  ((law fun v => (v, sent (G.round W) (targetOf r).table s v)).iid (Fin N)).map fun trials =>
    (((List.ofFn trials).find? (·.2 = c)).map (·.1)).getD 0

/-- It differs from a uniform consistent input only if all the trials fail. -/
theorem close_trialAndError (N : ℕ) (W r c s k) :
    Close ((1 - (unif _).pr (sent (G.round W) (targetOf r).table s · = c)) ^ N)
      (G.trialAndError N (W, r, c, s, k)) (G.standIn (W, r, c, s, k)) := by
  refine cast (congrArg (Close _ · _) ?_) ((unif (Block p)).close_iid_find? _ N 0)
  simp only [trialAndError, law, Law.iid, Law.pi_map, Law.map_map]
  refine Law.map_congr _ fun v => ?_
  rw [List.ofFn_comp' v fun v => (v, sent _ _ _ v), List.find?_map]
  simp [Function.comp_def]

theorem trialAndError_succeeds {N : ℕ} (pos : 0 < N) :
    ((law G.execute).ex fun x => statDist (G.trialAndError N (G.transcript x)) (G.standIn (G.transcript x))) ≤
      Fintype.card (Addresses p) / N := by
  rw [ex_law, ex_unif_pair]
  refine Law.ex_le_const _ fun b => le_trans ?_ (ex_never_again (law fun v => G.announced (G.execute (b, v))) pos)
  refine (unif (Block p)).ex_mono fun v => (G.close_trialAndError N _ _ _ _ _).statDist_le.trans_eq ?_
  exact congrArg (fun x => (1 - x) ^ N) ((unif (Block p)).pr_congr fun _ => sent_eq_iff ..)

end Generator

/-! ## Linear algebra -/

section
variable {n : ℕ} {ι : Type}

/-- The matrix of an affine map, found from `n + 1` of its values. -/
def linearPart (f : Str n → ι → F2) : Matrix ι (Fin n) F2 := .of fun i j => f (Pi.single j 1) i - f 0 i

theorem linearPart_eq (f : Str n →ᵃ[F2] ι → F2) : linearPart f = LinearMap.toMatrix' f.linear := by
  ext i j
  simp [linearPart, f.decomp']

variable [Fintype ι] [DecidableEq ι] [Coded ι]

/-- Move `u` to a solution of `f v = c`. -/
def nearestSolution (f : Str n → ι → F2) (c : ι → F2) (u : Str n) : Str n := genInverse (linearPart f) *ᵥ (c - f u) + u

/-- If `f` is affine, then a uniform `u` gives a uniform solution. -/
theorem law_nearestSolution (f : Str n →ᵃ[F2] ι → F2) (v : Str n) :
    law (nearestSolution f (f v)) = (unif (Str n)).cond (f · = f v) := by
  have shift (w u : Str n) : f (w + u) = linearPart f *ᵥ w + f u := by
    rw [linearPart_eq, LinearMap.toMatrix'_mulVec]
    exact f.map_vadd u w
  have difference (x y : Str n) : linearPart f *ᵥ (x - y) = f x - f y := by rw [eq_sub_iff_add_eq, ← shift, sub_add_cancel]
  have solves (u : Str n) : f (nearestSolution f (f v) u) = f v := by
    rw [nearestSolution, shift, mulVec_genInverse _ ⟨_, difference v u⟩, sub_add_cancel]
  have : Nonempty {x // f x = f v} := ⟨⟨v, rfl⟩⟩
  rw [unif_cond_eq_law (f · = f v)]
  refine law_comp (e := fun u => (⟨_, solves u⟩ : {x // f x = f v})) (law_eq_unif_of_symm fun x y => ?_) Subtype.val
  -- Adding `x - y` does not change `f`, and it takes `y` to `x`.
  have same (u : Str n) : f (x.1 - y.1 + u) = f u := by rw [shift, difference, x.2, y.2, sub_self, zero_add]
  refine ⟨Equiv.addLeft (x.1 - y.1), fun u => ?_⟩
  simp only [Subtype.ext_iff, nearestSolution, Equiv.coe_addLeft, same]
  rw [add_left_comm, ← eq_sub_iff_add_eq', sub_sub_cancel]

end

variable {p : Params}

section
variable (xor : p.UsesXor) {P : Rounds p} (affine : ∀ ℓ, ∃ f : Block p →ᵃ[F2] Block p, P ℓ = f) (s : Entries p)
include xor affine

/-- Once the entries are given, every state is an affine function of the input. -/
theorem state_affine (ℓ : Fin (p.L + 1)) : ∃ f : Block p →ᵃ[F2] Block p, ∀ v, state P (constTables s) v ℓ = f v := by
  choose Q same using affine
  induction ℓ using Fin.induction with
  | zero => exact ⟨Q 0, congrFun (same 0)⟩
  | succ ℓ ih =>
    obtain ⟨f, ih⟩ := ih
    exact ⟨(Q ℓ.succ).comp (f + AffineMap.const F2 (Block p) (withWord (p := p) 0 (s ℓ))),
      fun v => by rw [state_succ, lookup_xor xor, ih, same]; rfl⟩

/-- So are the bits of the addresses that Alice sends. -/
theorem sent_affine (n : ℕ) : ∃ f : Block p →ᵃ[F2] Fin p.L × Fin p.a → F2, ∀ v ℓ j, sent P n s v ℓ j = f v (ℓ, j) := by
  have bit (ℓ : Fin p.L) (j : Fin p.a) : ∃ f : Block p →ᵃ[F2] F2, ∀ v, sent P n s v ℓ j = f v := by
    obtain ⟨f, same⟩ := state_affine xor affine s ℓ.castSucc
    simp only [sent, first, accessPattern, addr, same]
    split_ifs
    exacts [⟨(AffineMap.proj (V := fun _ => F2) _).comp f, fun _ => rfl⟩, ⟨0, fun _ => rfl⟩]
  choose f same using bit
  exact ⟨.pi fun i => f i.1 i.2, fun v ℓ j => same ℓ j v⟩

end

namespace Generator
variable (G : Generator p)

/-- Solve for the addresses, bit by bit. -/
def solveForInput : G.Transcript → Law (Block p) := fun (W, r, c, s, _) =>
  law (nearestSolution (fun v (i : Fin p.L × Fin p.a) => sent (G.round W) (targetOf r).table s v i.1 i.2) fun i => c i.1 i.2)

theorem solveForInput_eq (xor : p.UsesXor) (affine : ∀ ρ ℓ, ∃ f : Block p →ᵃ[F2] Block p, G.round (G.pub ρ) ℓ = f)
    (u : G.BobCoins × Block p) : G.solveForInput (G.transcript (G.execute u)) = G.standIn (G.transcript (G.execute u)) := by
  simp only [solveForInput, standIn, consistentInput, transcript, conversation, execute]
  rw [← (sent_eq_iff _ (G.key u.1.1).1 _ _ u.2).2 rfl]
  generalize first _ (entries (G.key u.1.1).1 _) = s
  obtain ⟨f, same⟩ := sent_affine xor (affine u.1.1) s (targetOf u.1.2).table
  simpa only [funext_iff, Prod.forall, same] using law_nearestSolution f u.2

end Generator
end WhiteBox
