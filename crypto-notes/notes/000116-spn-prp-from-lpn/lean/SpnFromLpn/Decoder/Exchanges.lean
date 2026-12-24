import SpnFromLpn.Decoder.Plan
import SpnFromLpn.Decoder.Programs
import Shared.Complexity.Bits.Affine
import Shared.Probability.Basic

/-!
# From exchanges to a plan (Steps 5, 6 and 8)

Let `u j` be the order of the deck before the `j`th cut, if nothing goes wrong. These orders are independent and uniform. A
change `d j` in that cut exchanges some cards, and so displaces all the later orders. The reduction succeeds if the exchanges
multiply to a target of its choice, and if no information is lost in passing to the displaced orders, which are then uniform
too. Uniform deliberate cuts hide `d` itself.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Matrix

variable {Γ ρ ι Ξ : Type} [Group Γ] {τ : (ρ → F2) → Γ} {m : ℕ}

/-- The exchanges that are caused by the changes `d` in the cuts. -/
def exchanges (τ : (ρ → F2) → Γ) (u : Fin m → Γ) (d : Fin m → ρ → F2) (j : Fin m) : Γ := exchange τ (u j) (d j)

/-- The orders of the deck after those changes. -/
def displaced (τ : (ρ → F2) → Γ) (u : Fin m → Γ) (d : Fin m → ρ → F2) (j : Fin m) : Γ := before (exchanges τ u d) j * u j

/-- The order of the deck before the `j`th cut, for the shuffles `h` and the cuts `z`. -/
def orders (τ : (ρ → F2) → Γ) (z : Fin m × ρ → F2) (h : Fin m → Γ) (j : Fin m) : Γ :=
  before (fun j => h j * τ fun i => z (j, i)) j * h j

theorem orders_injective (z : Fin m × ρ → F2) : Function.Injective (orders τ z) := fun _ _ e =>
  eq_of_before_mul_eq (congrFun e) fun j same => by rw [same j le_rfl]

/-- Equation (3.1): the exchanges can be moved to the front. -/
theorem partialProd_changed (hτ : IsCut τ) (h : Fin m → Γ) (z : Fin m × ρ → F2) (d : Fin m → ρ → F2) (j : Fin (m + 1)) :
    Fin.partialProd (fun j => h j * τ fun i => z (j, i) + d j i) j =
      Fin.partialProd (exchanges τ (orders τ z h) d) j * Fin.partialProd (fun j => h j * τ fun i => z (j, i)) j := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have split : (τ fun i => z (j, i) + d j i) = τ (d j) * τ fun i => z (j, i) := by
      rw [← hτ.map_add, add_comm]
      rfl
    simp only [Fin.partialProd_succ, ih, split, exchanges, exchange, orders, before]
    group

theorem orders_changed (hτ : IsCut τ) (h : Fin m → Γ) (z : Fin m × ρ → F2) (d : Fin m → ρ → F2) :
    orders τ (fun p => z p + d p.1 p.2) h = displaced τ (orders τ z h) d :=
  funext fun j => (congrArg (· * h j) (partialProd_changed hτ h z d j.castSucc)).trans (mul_assoc ..)

theorem order_changed (hτ : IsCut τ) (h : Fin m → Γ) (z : Fin m × ρ → F2) (d : Fin m → ρ → F2) :
    order τ h (fun p => z p + d p.1 p.2) = total (exchanges τ (orders τ z h) d) * order τ h z := by
  simpa only [order, partialProd_last, total] using partialProd_changed hτ h z d (.last m)

/-- The changes `d` depend on the orders `u` and on some coins, of which the first is the target. They do their job whenever
the orders are good. -/
structure Steers (τ : (ρ → F2) → Γ) (good : (Fin m → Γ) → Prop) (d : (Fin m → Γ) → Γ × Ξ → Fin m → ρ → F2) : Prop where
  /-- The exchanges multiply to the target. -/
  reaches : ∀ u c, good u → total (exchanges τ u (d u c)) = c.1
  /-- The orders and the coins can be recovered from the displaced orders and a value `rest`. Since `rest` has the same type
  as the coins, a counting argument then shows that the displaced orders are nearly uniform. -/
  hides : ∃ rest : (Fin m → Γ) → Γ × Ξ → Γ × Ξ, ∀ u u' c c', good u → good u' →
    displaced τ u (d u c) = displaced τ u' (d u' c') → rest u c = rest u' c' → u = u' ∧ c = c'

/-- A map from a finite set to itself that is injective on most of it nearly preserves the uniform law. -/
theorem close_of_injOn {Ω α : Type} [Finite Ω] [Nonempty Ω] {good : Ω → Prop} {X Y : Ω → α} (Φ : Ω → Ω)
    (inj : Set.InjOn Φ {ω | good ω}) (same : ∀ ω, good ω → X ω = Y (Φ ω)) :
    Close ((unif Ω).pr fun ω => ¬good ω) (law X) (law Y) := by
  have := Fintype.ofFinite Ω
  obtain ⟨e, he⟩ :=
    Set.MapsTo.exists_equiv_extend_of_card_eq (t := Finset.univ) Finset.card_univ.symm (fun _ _ => by simp) inj
  rw [← law_equiv (e.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)) Y]
  exact (close_map_map (unif Ω) _ _).mono (Law.pr_mono _ fun ω ne h => ne ((same ω h).trans (congrArg Y (he ω h).symm)))

/-- The reduction can form an affine function of the errors by adding up some samples and a constant. -/
theorem exists_sum_of_isAffine [Fintype ι] {f : (ι → F2) → F2} (h : IsAffine f) :
    ∃ (c : F2) (v : ι → F2), ∀ e, f e = c + v ⬝ᵥ e := by
  obtain ⟨c, v, h⟩ := isAffine_iff.1 h
  let positions : Idx (ι → F2) ≃ ι := Equiv.sigmaPUnit ι
  exact ⟨c, fun i => v (positions.symm i), fun e => (h e).trans (congrArg _ (positions.symm.sum_comp _).symm)⟩

/-- Changes that are sums of errors, and that steer the deck for any `t` errors, make a plan. -/
theorem exists_plan [Finite Γ] [Finite ρ] [Fintype ι] [Finite Ξ] [Nonempty Ξ] (hτ : IsCut τ) {t : ℕ}
    {good : (Fin m → Γ) → Prop} (d : (ι → F2) → (Fin m → Γ) → Γ × Ξ → Fin m → ρ → F2)
    (affine : ∀ u c j i, IsAffine fun e => d e u c j i) (onto : ∀ u c, Function.Surjective fun e => d e u c)
    (likely : ((unif (Fin m → Γ)).pr fun u => ¬good u) ≤ 1 / 2 ^ t)
    (steers : ∀ e, hammingNorm e ≤ t → Steers τ good (d e)) : ∃ plan : Law (Plan Γ ρ ι m), CancelsNoise τ t plan := by
  choose flip sum affine using fun u c j i => exists_sum_of_isAffine (affine u c j i)
  let plan (ω : (Fin m × ρ → F2) × (Fin m → Γ) × Γ × Ξ) : Plan Γ ρ ι m :=
    { shuffles := ω.2.1
      announced := ω.2.2.1 * order τ ω.2.1 ω.1
      flips := fun p => ω.1 p + flip (orders τ ω.1 ω.2.1) ω.2.2 p.1 p.2
      sums := .of fun p => sum (orders τ ω.1 ω.2.1) ω.2.2 p.1 p.2 }
  have cuts (ω e) : (plan ω).flips + (plan ω).sums *ᵥ e = fun p => ω.1 p + d e (orders τ ω.1 ω.2.1) ω.2.2 p.1 p.2 :=
    funext fun p => by rw [affine]; exact add_assoc ..
  refine ⟨law plan, Law.ext' fun φ => ?_, fun p hp y => ?_, fun e few => ?_⟩
  · have shift (h : Fin m → Γ) (a : Γ) : ((unif Γ).ex fun g => φ (h, g * a)) = (unif Γ).ex fun g => φ (h, g) :=
      ex_unif_comp (law_mul_right a) fun g => φ (h, g)
    simp only [law_map, ex_law, ex_unif_pair, plan, Law.ex_const, shift]
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 hp
    obtain ⟨e, he⟩ := onto (orders τ ω.1 ω.2.1) ω.2.2 fun j i => flip (orders τ ω.1 ω.2.1) ω.2.2 j i + y (j, i)
    exact ⟨e, funext fun p => add_left_cancel ((affine ..).symm.trans (congrFun₂ he p.1 p.2))⟩
  · obtain ⟨reaches, rest, hides⟩ := steers e few
    have ideal : (law fun x : (Fin m → Γ) × (Fin m × ρ → F2) => (x, order τ x.1 x.2)) =
        law fun ω : (Fin m × ρ → F2) × (Fin m → Γ) × Γ × Ξ => ((ω.2.1, ω.1), order τ ω.2.1 ω.1) := Law.ext' fun φ => by
      simp only [ex_law, ex_unif_pair, Law.ex_const]
      exact Law.ex_comm ..
    simp only [law_map, cuts, ideal]
    refine (close_of_injOn (good := fun ω => good (orders τ ω.1 ω.2.1)) (fun ω =>
      (fun p => ω.1 p + d e (orders τ ω.1 ω.2.1) ω.2.2 p.1 p.2, ω.2.1, rest (orders τ ω.1 ω.2.1) ω.2.2)) ?_ ?_).mono ?_
    · rintro ⟨z, h, c⟩ fits ⟨z', h', c'⟩ fits' eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨seen, rfl, others⟩ := eq
      obtain ⟨same, rfl⟩ := hides (orders τ z h) (orders τ z' h) c c' fits fits'
        (by rw [← orders_changed hτ, ← orders_changed hτ, seen]) others
      rw [same] at seen
      rw [show z = z' from funext fun p => add_right_cancel (congrFun seen p)]
    · intro ω fits
      simp only [order_changed hτ, reaches _ _ fits, plan]
    · rw [pr_unif_prod]
      refine Law.ex_le_const _ fun z => le_of_eq_of_le ((pr_unif_fst fun h => ¬good (orders τ z h)).trans ?_) likely
      exact pr_unif_comp (law_bijective (Finite.injective_iff_bijective.1 (orders_injective z))) fun u => ¬good u

end SpnFromLpn.Decoder
