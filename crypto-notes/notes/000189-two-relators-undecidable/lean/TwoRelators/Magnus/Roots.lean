import Shared.Complexity.PolyTime.Calculus.MoreNumbers
import TwoRelators.Groups.Amalgams
import TwoRelators.Magnus.Rewriting

/-!
# Making the exponents of a letter sum to zero

Let the exponents of `a` in the relator sum to `k`, and those of `z` to `m ≠ 0`. After the substitution `a ↦ aᵐ`,
`z ↦ z a⁻ᵏ`, the exponents of `a` sum to zero. The substitution merely adjoins an `m`-th root of `a`, so the old group embeds
in the new one, and we can do our rewriting there.
-/

namespace TwoRelators.Magnus

open Complexity Function
open FreeGroup hiding map_mul map_inv map_one

/-- An element of infinite order has an `m`-th root in some larger group. -/
theorem exists_root {G : Type} [Group G] {x : G} (hx : ¬IsOfFinOrder x) {m : ℤ} (hm : m ≠ 0) :
    ∃ (H : Type) (_ : Group H) (ι : G →* H) (y : H), Injective ι ∧ y ^ m = ι x :=
  have ⟨H, _, ι, ψ, hι, glued⟩ := exists_amalgam_cyclic hx (not_isOfFinOrder_ofAdd hm)
  ⟨H, _, ι, ψ (.ofAdd 1), hι, by rw [glued, ← map_zpow, ← Int.ofAdd_mul, one_mul]⟩

variable {X : Type} [DecidableEq X] {a z : X} {r u : FreeGroup X}

/-- The substitution `a ↦ aᵐ`, `z ↦ z a⁻ᵏ`, where `k` and `m` are the sums of the exponents of `a` and `z` in `r`. -/
def balance (a z : X) (r : FreeGroup X) : FreeGroup X →* FreeGroup X :=
  lift fun x => if x = a then of a ^ height z r else of x * of a ^ (if x = z then -height a r else 0)

theorem mark_balance_of (x : X) : mark a (balance a z r (of x)) = mark a (of x) := by
  by_cases hx : x = a <;> simp [balance, hx, -pow_ite]

theorem height_balance (ne : a ≠ z) (g : FreeGroup X) :
    height a (balance a z r g) = height a g * height z r - height z g * height a r ∧
      height z (balance a z r g) = height z g := by
  refine span_induction (mem_span_univ g) (by simp) (fun x _ => ?_) (fun g h hg hh => ?_) fun g hg => ?_
  · by_cases hx : x = a
    · simp [balance, hx, ne]
    · by_cases hz : x = z <;> simp [balance, hx, hz, ne, ne.symm]
  · simp only [map_mul, height_mul, hg, hh, and_true]; ring
  · simp only [map_inv, height_inv, hg, and_true]; ring

theorem height_balance_self (ne : a ≠ z) : height a (balance a z r r) = 0 := by
  rw [(height_balance ne r).1, mul_comm, sub_self]

theorem mem_support_balance (ne : a ≠ z) (hm : height z r ≠ 0) : z ∈ support (balance a z r r) := fun ⟨_, hu, e⟩ =>
  hm <| (height_balance (r := r) ne r).2.symm.trans <| map_eq_one_of_isConj (heightHom z) e <|
    map_eq_of_span (heightHom z) 1 hu fun x hx => (height_of z x).trans (ite_eq_right hx)

/-- The old group embeds in the new one. -/
theorem residue_balance_inj (ne : a ≠ z) (hm : height z r ≠ 0) (g h : FreeGroup X) :
    residue (balance a z r r) (balance a z r g) = residue (balance a z r r) (balance a z r h) ↔
      residue r g = residue r h := by
  refine ⟨fun e => ?_, map_eq_of_residue_eq ((residue _).comp (balance a z r)) (residue_self _)⟩
  have infinite : ¬IsOfFinOrder (residue r (of a)) := fun finite => by
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_zpow_eq_one.1 finite
    have : height a (balance a z r (of a ^ n)) = height a (balance a z r 1) :=
      map_eq_of_residue_eq ((heightHom a).comp (balance a z r)) (height_balance_self ne) ((map_zpow _ _ n).trans e)
    simp [balance, hm, hn] at this
  obtain ⟨H, _, ι, y, hι, hy⟩ := exists_root infinite hm
  let ρ : FreeGroup X →* H :=
    lift fun x => if x = a then y else ι (residue r (of x)) * (y ^ (if x = z then -height a r else 0))⁻¹
  have undo (g : FreeGroup X) : ρ (balance a z r g) = ι (residue r g) :=
    map_eq_of_span (ρ.comp (balance a z r)) (ι.comp (residue r)) (mem_span_univ g) fun x _ => by
      by_cases hx : x = a <;> simp [ρ, balance, hx, hy, -pow_ite]
  exact hι (by simpa only [undo] using map_eq_of_residue_eq ρ (by simp [undo]) e)

/-- On the words without `z`, the substitution multiplies all levels by `m`. So it can be undone. -/
theorem relevel_balance (hm : height z r ≠ 0) (hu : u ∈ span {z}ᶜ) : relevel a (· / height z r) (balance a z r u) = u := by
  have : height a (balance a z r u) = height a u * height z r ∧
      mark a (balance a z r u) = move (· * height z r) (mark a u) :=
    span_induction hu (by simp) (fun x (hz : x ≠ z) => by by_cases hx : x = a <;> simp [balance, hx, hz])
      (fun u v hu hv => by simp [hu, hv, add_mul]) fun u hu => by simp [hu, add_mul]
  simp [relevel, this, Int.mul_ediv_cancel _ hm, unmark_mark]

/-- **It is enough to treat the relator after the substitution.** -/
theorem Rewrites.of_balance [Coded X] (ne : a ≠ z) (hm : height z r ≠ 0) (h : Rewrites (balance a z r r) (span {z}ᶜ)) :
    Rewrites r (span {z}ᶜ) := by
  classical
  obtain ⟨f, hf, sound, complete⟩ := h
  have forth : TuringComputable fun g => balance a z r g := computable_lift (by computable)
  obtain ⟨back, _, undo⟩ : ∃ back : FreeGroup X → FreeGroup X, TuringComputable back ∧
      ∀ u ∈ span {z}ᶜ, back (balance a z r u) = u :=
    ⟨_, computable_relevel a (φ := (· / height z r)) (by computable), fun _ => relevel_balance hm⟩
  refine ⟨fun g => if balance a z r (back (f (balance a z r g))) = f (balance a z r g) then back (f (balance a z r g))
    else g, by computable, fun g => ?_, fun g u hu e => ?_⟩
  · dsimp only
    split_ifs with e
    · rw [← residue_balance_inj ne hm, e, sound]
    · rfl
  · have : balance a z r u ∈ span {z}ᶜ := map_mem_of_span _ hu fun x (hz : x ≠ z) => by
      have power := zpow_mem (of_mem_span (Y := {z}ᶜ) ne)
      rw [balance, lift_apply_of]
      split
      exacts [power _, mul_mem (of_mem_span hz) (power _)]
    simp [complete _ _ this ((residue_balance_inj ne hm g u).2 e), undo u hu]

end TwoRelators.Magnus
