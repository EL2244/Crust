import DecodingToLWE.LongLists.Pads.Definition
import DecodingToLWE.Tools.Carries
import DecodingToLWE.Tools.Enlarging
import DecodingToLWE.Tools.UniformMatrix.LinearEquations

/-! # Pads look uniform (Lemma 9.3)

A pad modulo `2 ^ J` has a binary instance for each digit, with its lists multiplied by that power of two. Each of these
looks uniform modulo 2, so by the lemma on carries their sum looks uniform modulo `2 ^ J`. -/

noncomputable section
namespace DecodingToLWE
open Classical
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {J K a b : ℕ} {S I V u k : Type}

namespace Pads

/-! ## A pad is the sum of its digits -/

variable (J S I V u) in
/-- All bits in the lists of the pads. -/
abbrev ListBits := S × (Fin J × I) × V → u → 𝔽

/-- Put the lists `a` in the place of those of digit `p`. -/
def withDigit (p : Fin J) (a : I × V → S × u → 𝔽) (Γ : ListBits J S I V u) : ListBits J S I V u :=
  fun c i => if c.2.1.1 = p then a (c.2.1.2, c.2.2) (c.1, i) else Γ c i

variable [Fintype S] [Fintype I] [Fintype V] [Fintype u] (β : Law 𝔽)

theorem ex_withDigit (p : Fin J) (F : ListBits J S I V u → ℝ) :
    ((unif _).ex fun a => (unif _).ex fun Γ => F (withDigit p a Γ)) = (unif _).ex F := by
  rw [← ex_unif_onto (fun z : _ × ListBits J S I V u => withDigit p z.1 z.2) ?additive ?onto, ex_unif_pair]
  case additive => intro x y; funext c i; simp only [withDigit, Pi.add_apply]; split <;> rfl
  case onto =>
    refine fun Γ => ⟨(fun a t => Γ (t.1, (p, a.1), a.2) t.2, Γ), funext fun c => funext fun i => ?_⟩
    dsimp only [withDigit]
    split
    exacts [by subst p; rfl, rfl]

theorem ex_padNoise (F : (S → u → ZMod (2 ^ J)) → ℝ) : (iid (padNoise J u β) S).ex F =
    (pi fun _ : Fin J => iid β (S × u)).ex fun e => F fun s i => ∑ p : Fin J, 2 ^ p.val * bit _ (e p (s, i)) := by
  rw [padNoise, total, pi_map (fun _ => β) fun (p : Fin J) x => 2 ^ p.val * bit (2 ^ J) x, Functor.map_map, ex_pi_curry,
    ex_pi_swap, pi_map (fun _ : S × u => pi fun _ : Fin J => β) fun _ v => ∑ p : Fin J, 2 ^ p.val * bit (2 ^ J) (v p), ex_map]

theorem padNoise_zero : padNoise J u (pure 0) = pure 0 := by
  simp only [padNoise, total, map_pure, pi_pure, bit, ZMod.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  rfl

variable [Nonempty V]

variable (S I V u) in
/-- A binary subset sum with noise from `β`, against uniform. -/
def binaryPad := noisyKnapsack (G := S × u → 𝔽) do
  let x ← oneFromEach I V
  let e ← iid β _
  pure (x, e)

theorem binaryPad_zero : binaryPad S I V u (pure 0) = subsetSumIn (S × u → 𝔽) I V := by
  rw [subsetSumIn, knapsack_eq_noisyKnapsack, binaryPad, iid, pi_pure]
  exact congrArg noisyKnapsack (ext_ex fun F => rfl)

/-- The pad of digit `p`, summed over the integers, so with its carries. -/
def digitPad (p : Fin J) (Γ : ListBits J S I V u) : Law (S × u → ZMod (2 ^ J)) := do
  let κ ← unif (I → V)
  let e ← iid β (S × u)
  pure fun t => ∑ h, bit _ (Γ (t.1, (p, h), κ h) t.2) + bit _ (e t)

variable {B : Prims} (two : 2 ≤ K) (hJ : J ≤ K) (hS : #S ≤ K) (hI : #I ≤ K) (hV : #V ≤ K) (hu : #u ≤ K)
include two hJ hS hI hV hu

/-- Modulo 2, the pad of one digit is a binary pad. -/
theorem digitPad_reduces (p : Fin J) : Tight B (binaryPad S I V u β).adv
    (given (unif (ListBits J S I V u)) fun Γ => (fun v i => ((v i).val : 𝔽)) <$> digitPad β p Γ).adv (K ^ 20) := by
  refine .of_maps (f := fun z => unif _ >>= fun Γ => pure (withDigit p z.1 Γ, z.2)) (by unfold withDigit; wire; sized)
    (ext_ex fun F => ?real) (ext_ex fun F => ?uniform)
  case real =>
    obtain ⟨low, same⟩ := Carries.low_eq p
    simp only [binaryPad, noisyKnapsack, vsUniform, planted, oneFromEach, given, digitPad, ex_bind, ex_map, ex_pure,
      sum_pick_smul, same, map_add, map_sum, Carries.map_bit]
    rw [← ex_withDigit p]
    refine ex_congr fun a => Eq.symm ((ex_comm _ _ _).trans (ex_congr fun κ => (ex_comm _ _ _).trans (ex_congr fun e => ?_)))
    exact ex_congr fun Γ => congrArg (fun y => F (_, y)) (funext fun t => by simp [withDigit, Finset.sum_apply])
  case uniform =>
    simp only [binaryPad, noisyKnapsack, vsUniform, given, ex_bind, ex_pure, ex_unif_pair]
    rw [← ex_withDigit p]
    exact ex_congr fun a => ex_comm _ _ _

/-- The pads of the digits, times their powers of two, add up to the pad. -/
theorem pad_reduces [Arith B (ZMod (2 ^ J))] :
    Tight B (given (unif (ListBits J S I V u)) fun Γ => total fun p : Fin J => (2 ^ p.val • ·) <$> digitPad β p Γ).adv
      (pad (padLists J S I V u) (unif _) (padNoise J u β)).adv (K ^ 20) := by
  have lift : Fn B (fun x => bit (2 ^ J) x) _ := Fn.tableCell _
  refine .of_maps (f := fun z => pure (fun c i => 2 ^ c.2.1.1.val * bit _ (z.1 c i), fun s i => z.2 (s, i)))
    (by wire [lift]; sized) (ext_ex fun F => ?real) (ext_ex fun F => ?uniform)
  case real =>
    simp only [pad, given, padLists, total, digitPad, map_bind, map_pure, pi_bind, pi_pure, pi_unif, ex_bind, ex_map, ex_pure,
      ex_padNoise]
    refine ex_congr fun Γ => ?_
    rw [← ex_unif_equiv (Equiv.curry (Fin J) I V)]
    refine ex_congr fun κ => ex_congr fun e => congrArg (fun y => F (_, y)) (funext fun s => funext fun i => ?_)
    simp [Finset.sum_apply, Fintype.sum_prod_type, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  case uniform =>
    simp only [pad, given, padLists, ex_bind, ex_map, ex_pure]
    exact ex_congr fun Γ => ex_unif_equiv (Equiv.curry S u (ZMod (2 ^ J))) fun y => F (_, y)

end Pads

/-! ## Hardness -/

open Pads
variable [Fintype S] [Fintype I] [Fintype V] [Nonempty V] [Fintype u] [Fintype k]

/-- The noise of a pad is rarely non-zero. -/
theorem padNoise_rare {τ : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) :
    (padNoise J u (total fun _ : I => sparseEntry 𝔽 τ)).pr (· ≠ 0) ≤ #u * J * (#I * τ) := by
  refine (pr_pi_ne fun _ => pr_total_ne (δ := #I * τ) fun p => ?_).trans_eq (by rw [Fintype.card_fin, mul_assoc])
  rw [pr_map]
  exact (pr_mono fun x ne zero => ne (by simp [zero, bit])).trans (pr_total_ne fun _ => (pr_sparseEntry τ0 τ1).le)

variable [Subroutines]

/-- If binary pads look uniform, then so do pads modulo `2 ^ J`, by the lemma on carries. -/
theorem pad_hard_of_binary {β : Law 𝔽} (two : 2 ≤ K) (hQ : 2 ^ J ≤ K) (hS : #S ≤ K) (hI : #I ≤ K) (hV : #V ≤ K) (hu : #u ≤ K)
    (binary : ProgramHard (binaryPad S I V u β).adv (K ^ b)) (loss : a + 100 ≤ b) :
    ProgramHard (pad (padLists J S I V u) (unif _) (padNoise J u β)).adv (K ^ a) := by
  have hJ : J ≤ K := Nat.lt_two_pow_self.le.trans hQ
  have := Gates.arith (L := K ^ 2) (2 ^ J) (by poly) (by poly)
  have lift : Fn (gates (K ^ 2)) (fun x => bit (2 ^ J) x) _ := Fn.tableCell _
  have digits := carries (gates (K ^ 2)) J _ _ (unif (ListBits J S I V u)) (digitPad β) (K ^ 30) fun p => by
    refine Prog.congr (f := fun Γ : ListBits J S I V u => do
      let κ ← unif (I → V)
      let e ← iid β (S × u)
      let lists ← pure fun (t : S × u) h v => Γ (t.1, (p, h), v) t.2
      pure fun t => ∑ h, bit (2 ^ J) (lists t h (κ h)) + bit _ (e t)) ?_ fun _ => rfl
    wire [lift]; sized
  have each (p : Fin J) := ReducesFrom.of_reduces (B := gates (K ^ 2)) (P := fun _ : Unit => ⟨(binaryPad S I V u β).adv⟩) ()
    (digitPad_reduces β two hJ hS hI hV hu p)
  refine ProgramHard.ofFrom (L := K ^ b) ((digits.sub each).step (pad_reduces β two hJ hS hI hV hu)) (fun _ => binary) (by poly)
    (by poly) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_le_inv (Nat.pow_pos (by omega)) (by poly)

/-- A pad without noise looks uniform if binary subset sum is hard with as many rows. Section 10 uses this. -/
theorem exactPad_hard (two : 2 ≤ K) (hQ : 2 ^ J ≤ K) (hS : #S ≤ K) (hI : #I ≤ K) (hV : #V ≤ K) (hu : #u ≤ K)
    (lists : ProgramHard (subsetSumIn (S × u → 𝔽) I V).adv (K ^ b)) (loss : a + 100 ≤ b) :
    ProgramHard (pad (padLists J S I V u) (unif _) (pure 0)).adv (K ^ a) := by
  rw [← padNoise_zero]
  exact pad_hard_of_binary two hQ hS hI hV hu (by rwa [binaryPad_zero]) loss

variable [Nonempty I] {τ : ℝ} (lpn : ProgramHard (LPN (S × u) k 𝔽 τ).adv (K ^ b))
  (lists : ProgramHard (subsetSumIn (k → 𝔽) I V).adv (K ^ b)) (two : 2 ≤ K) (length : #(S × u) ≤ K) (hI : #I ≤ K) (hV : #V ≤ K)
  (hk : #k ≤ K)
include lpn lists two length hI hV hk

/-- A subset sum with only `#k` rows gives a binary pad of any length, at the price of one LPN error for each summand. This is
Corollary 7.9 with the matrix of LPN. -/
theorem binaryPad_hard (loss : a + 100 ≤ b) :
    ProgramHard (binaryPad S I V u (total fun _ : I => sparseEntry 𝔽 τ)).adv (K ^ a) := by
  have pos (a : ℕ) : 0 < K ^ a := Nat.pow_pos (by omega)
  have none : #Empty ≤ K := by simp
  have uniform := ProgramHard.uniform_matrix (a := a + 20) (lpn.mono (pos _) (by poly))
    (lists.subsetSum_mono (r' := k ⊕ Empty) (I' := I) (J' := V) (by simp) le_rfl le_rfl (pos _) (by poly))
    two two length hk none hI hV
  rw [total_iid] at uniform
  rw [Fintype.card_prod] at length
  -- The corollary has room for rows without errors. Here there are none.
  let drop (z : (I × V → S × u ⊕ Empty → 𝔽) × (S × u ⊕ Empty → 𝔽)) := (fun c t => z.1 c (.inl t), fun t => z.2 (.inl t))
  refine uniform.tight (c := K ^ 10) (.of_maps (f := fun z => pure (drop z)) (by dsimp only [drop]; wire; sized) ?real ?uniform)
    (pos _) (by poly)
  case uniform => exact ext_ex (ex_unif_onto drop (fun _ _ => rfl) fun z => ⟨(fun c => Sum.elim (z.1 c) 0, Sum.elim z.2 0), rfl⟩)
  refine ext_ex fun F => ?_
  simp only [binaryPad, noisyKnapsack, vsUniform, planted, ex_bind, ex_map, ex_pure]
  refine Eq.trans ?_ (ex_unif_onto (fun h => (drop (h, 0)).1) (fun _ _ => rfl) (fun h => ⟨fun c => Sum.elim (h c) 0, rfl⟩) _)
  refine ex_congr fun h => ex_congr fun x => ex_congr fun e => congrArg (fun y => F (_, y)) (funext fun t => ?_)
  simp [drop, Finset.sum_apply]

/-- **Lemma 9.3.** Under LPN and binary subset sum, pads of any polynomial length look uniform modulo `2 ^ J`. -/
theorem pad_hard (hQ : 2 ^ J ≤ K) (hS : #S ≤ K) (hu : #u ≤ K) (loss : a + 200 ≤ b) :
    ProgramHard (pad (padLists J S I V u) (unif _) (padNoise J u (total fun _ : I => sparseEntry 𝔽 τ))).adv (K ^ a) :=
  pad_hard_of_binary two hQ hS hI hV hu (binaryPad_hard (a := a + 100) lpn lists two length hI hV hk (by omega)) le_rfl

end DecodingToLWE
