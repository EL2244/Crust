import TweakableRounds.Definitions
import Shared.Probability.Basic
import Shared.Algebra.Polynomial.Roots

/-!
# A cheap wide layer

This is a layer in the style of Cogliati and Lee's TBPE, which the paper cites and does not print. The blocks lie in a finite
field. The layer adds to every block one polynomial hash of the state and the tweak, under a key `k`, and a mask `k' * z a`
that differs from block to block.
-/

noncomputable section
namespace TweakableRounds.FieldLayer
open Finset Function

variable {F : Type} [Field F] {w : ℕ}

/-- The polynomial hash x₁ k + x₂ k² + … + x_w kʷ. -/
def digest (k : F) (x : Fin w → F) : F := ∑ b, x b * k ^ (b.val + 1)

/-- The number 1 + k + … + kʷ. Adding the digest of a state to each of its blocks multiplies the digest by this number. -/
def scale (w : ℕ) (k : F) : F := 1 + digest k fun _ : Fin w => 1

/-- The hash keys for which that step can be undone. -/
abbrev HashKey (F : Type) [Field F] (w : ℕ) : Type := {k : F // scale w k ≠ 0}

instance : Nonempty (HashKey F w) := ⟨⟨0, by simp [scale, digest]⟩⟩

theorem digest_add (k : F) (x y : Fin w → F) : (digest k fun b => x b + y b) = digest k x + digest k y := by
  simp only [digest, add_mul, sum_add_distrib]

theorem digest_sub (k : F) (x y : Fin w → F) : (digest k fun b => x b - y b) = digest k x - digest k y := by
  simp only [digest, sub_mul, sum_sub_distrib]

theorem digest_mul (k c : F) (x : Fin w → F) : (digest k fun b => c * x b) = c * digest k x := by
  simp only [digest, mul_sum, mul_assoc]

theorem digest_const (k c : F) : (digest k fun _ : Fin w => c) = c * (scale w k - 1) := by simp [scale, digest, mul_sum]

/-- The layer under the key `(k, k')`. -/
def keyed (z : Fin w → F) (k : HashKey F w) (k' : F) : Layer F F w := fun t =>
  { toFun x a := x a + digest k.1 (fun b => x b + t) + k' * z a
    invFun y a := y a - k' * z a - digest k.1 (fun b => y b - k' * z b + t) / scale w k.1
    left_inv x := funext fun a => by
      have := k.2
      simp only [digest_add, digest_sub, digest_mul, digest_const]
      field_simp
      ring
    right_inv y := funext fun a => by
      have := k.2
      simp only [digest_add, digest_sub, digest_mul, digest_const]
      field_simp
      ring }

variable {z : Fin w → F}

theorem keyed_apply (k : HashKey F w) (k' t : F) (x : Fin w → F) (a : Fin w) :
    keyed z k k' t x a = x a + digest k.1 (fun b => x b + t) + k' * z a := rfl

/-- Once the denominator is cleared, the inverse is a polynomial in `k` and `k'`, too. -/
theorem scale_mul_keyed_symm (k : HashKey F w) (k' t : F) (y : Fin w → F) (a : Fin w) :
    scale w k.1 * (keyed z k k' t).symm y a =
      y a + digest k.1 (fun b => y a - y b - t) - k' * (z a + digest k.1 fun b => z a - z b) := by
  have := k.2
  show _ * (y a - k' * z a - digest k.1 (fun b => y b - k' * z b + t) / scale w k.1) = _
  simp only [digest_add, digest_sub, digest_mul, digest_const]
  field_simp
  ring

/-- The layer under a uniform key. -/
def layer [Finite F] (z : Fin w → F) : Law (Layer F F w) := law fun key : HashKey F w × F => keyed z key.1 key.2

/-! ## Counting roots -/

variable [Fintype F]

open Polynomial in
theorem card_roots_le [DecidableEq F] {c : F} {x : Fin w → F} (nonzero : ¬(c = 0 ∧ ∀ b, x b = 0)) :
    #{k | c + digest k x = 0} ≤ w := by
  have ne : ofFn (w + 1) (Fin.cons c x) ≠ 0 := by
    simpa [map_eq_zero_iff _ (injective_ofFn _), funext_iff, Fin.forall_fin_succ] using nonzero
  refine (card_le_natDegree_of_eval_eq_zero ne fun k hk => ?_).trans (Nat.le_of_lt_succ (ofFn_natDegree_lt w.succ_pos _))
  simpa [ofFn_eq_sum_monomial, Fin.sum_univ_succ, eval_finsetSum, digest] using (mem_filter.1 hk).2

theorem pr_root_le (room : w < Fintype.card F) {c : F} {x : Fin w → F} (nonzero : ¬(c = 0 ∧ ∀ b, x b = 0)) :
    ((unif (HashKey F w)).pr fun k => c + digest k.1 x = 0) ≤ w / (Fintype.card F - w) := by
  classical
  have keys : Fintype.card F ≤ Fintype.card (HashKey F w) + w := by
    have bad : #{k : F | scale w k = 0} ≤ w := card_roots_le fun h => one_ne_zero h.1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype]
    omega
  have roots : #{k : HashKey F w | c + digest k.1 x = 0} ≤ w :=
    (card_le_card_of_injOn Subtype.val (fun k hk => by simpa using hk) Subtype.val_injective.injOn).trans (card_roots_le nonzero)
  rw [pr_unif]
  exact div_le_div₀ w.cast_nonneg (Nat.cast_le.2 roots) (sub_pos.2 (Nat.cast_lt.2 room))
    (sub_le_iff_le_add.2 (by exact_mod_cast keys))

/-- An event is unlikely if it holds for at most one `k'`, unless `k` is a root of the nonzero polynomial `c + digest k x`. -/
theorem pr_layer_le (room : w < Fintype.card F) {E : Layer F F w → Prop} (c : F) (x : Fin w → F)
    (nonzero : ¬(c = 0 ∧ ∀ b, x b = 0))
    (once : ∀ k k' k'', E (keyed z k k') → E (keyed z k k'') → (c + digest k.1 x) * (k' - k'') = 0) :
    (layer z).pr E ≤ (w + 1) / (Fintype.card F - w) := by
  have pos : (0 : ℝ) < Fintype.card F - w := sub_pos.2 (Nat.cast_lt.2 room)
  rw [layer, pr_law, pr_unif_prod, add_div, add_comm]
  refine (Law.ex_le_add_pr _ (one_div_pos.2 pos).le (fun _ => Law.pr_le_one _ _) fun k notRoot => ?_).trans
    (add_le_add le_rfl (pr_root_le room nonzero))
  by_cases possible : ∃ k', E (keyed z k k')
  · obtain ⟨k'', holds⟩ := possible
    refine ((unif F).pr_mono fun k' e => sub_eq_zero.1 ((mul_eq_zero.1 (once k k' k'' e holds)).resolve_left notRoot)).trans ?_
    exact (pr_unif_eq k'').trans_le (one_div_le_one_div_of_le pos (sub_le_self _ w.cast_nonneg))
  · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le (one_div_pos.2 pos).le

/-! ## Universality -/

theorem universal (room : w < Fintype.card F) (distinct : Injective z) (nonzero : ∀ a, z a ≠ 0) :
    Universal ((w + 1) / (Fintype.card F - w)) (layer z) where
  constant t x a c := pr_layer_le room (z a) (fun _ => 0) (fun h => nonzero a h.1) fun k k' k'' e e' => by
    simp only [keyed_apply, digest_const] at e e' ⊢
    linear_combination e - e'
  collision t x a t' x' a' ne := by
    by_cases position : a = a'
    · subst position
      refine pr_layer_le room (x a - x' a) (fun b => x b + t - (x' b + t')) (fun ⟨block, rest⟩ => ne ?_) fun k k' k'' e _ => ?_
      · obtain rfl : t = t' := by linear_combination rest a - block
        rw [show x = x' from funext fun b => by linear_combination rest b]
      · simp only [keyed_apply, digest_sub] at e ⊢
        linear_combination (k' - k'') * e
    · refine pr_layer_le room (z a - z a') (fun _ => 0) (fun h => position (distinct (sub_eq_zero.1 h.1)))
        fun k k' k'' e e' => ?_
      simp only [keyed_apply, digest_const] at e e' ⊢
      linear_combination e - e'

theorem universal_symm (room : w < Fintype.card F) (distinct : Injective z) (nonzero : ∀ a, z a ≠ 0) :
    Universal ((w + 1) / (Fintype.card F - w)) ((layer z).map fun T t => (T t).symm) where
  constant t y a c := pr_layer_le room (z a) (fun b => z a - z b) (fun h => nonzero a h.1) fun k k' k'' e e' => by
    have same := congrArg (scale w k.1 * ·) (e.trans e'.symm)
    simp only [scale_mul_keyed_symm] at same
    linear_combination -same
  collision t y a t' y' a' ne := by
    by_cases position : a = a'
    · subst position
      refine pr_layer_le room (y a - y' a) (fun b => y a - y b - t - (y' a - y' b - t')) (fun ⟨block, rest⟩ => ne ?_)
        fun k k' k'' e _ => ?_
      · obtain rfl : t = t' := by linear_combination -rest a
        rw [show y = y' from funext fun b => by linear_combination block - rest b]
      · replace e := congrArg (scale w k.1 * ·) e
        simp only [scale_mul_keyed_symm, digest_sub] at e ⊢
        linear_combination (k' - k'') * e
    · refine pr_layer_le room (z a - z a') (fun _ => z a - z a') (fun h => position (distinct (sub_eq_zero.1 h.1)))
        fun k k' k'' e e' => ?_
      replace e := congrArg (scale w k.1 * ·) e
      replace e' := congrArg (scale w k.1 * ·) e'
      simp only [scale_mul_keyed_symm, digest_sub] at e e' ⊢
      linear_combination e' - e

end TweakableRounds.FieldLayer
