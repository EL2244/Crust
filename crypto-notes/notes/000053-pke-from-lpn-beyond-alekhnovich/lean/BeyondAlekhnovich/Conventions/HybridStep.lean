import BeyondAlekhnovich.Conventions.Sizes

/-!
# The hybrid argument with cross terms, at one length
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography

variable {ι A X Y V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Finite V]

namespace Hybrid
variable (shared : Law X) (coins : Law A) (own : A → Y) (out : X → A → V) (cross : (ι → A) → ι → V)

/-- The attacker's view when the samples in `U` are real and the others have been replaced by `u`. -/
def view (U : Finset ι) (π : X) (a : ι → A) (u : ι → V) : (X × (ι → Y)) × (ι → V) :=
  ((π, fun i => own (a i)), fun i => if i ∈ U then out π (a i) + cross a i else u i)

/-- The law of that view. -/
def experiment (U : Finset ι) : Law ((X × (ι → Y)) × (ι → V)) :=
  shared.bind fun π => (coins.iid ι).bind fun a => (unif (ι → V)).map (view own out cross U π a)

/-- The reduction, which puts its challenge `z` in the place of sample `k`. -/
def plug (U : Finset ι) (k : ι) (c : (ι → A) × (ι → V)) (z : (X × Y) × V) : (X × (ι → Y)) × (ι → V) :=
  ((z.1.1, fun i => if i = k then z.1.2 else own (c.1 i)),
    fun i => if i = k then z.2 + cross c.1 k else if i ∈ U then out z.1.1 (c.1 i) + cross c.1 i else c.2 i)

variable {U : Finset ι} {k : ι} (unseen : ∀ i ∈ insert k U, ∀ a b, cross (Function.update a k b) i = cross a i)
include unseen

theorem plug_real : (((coins.iid ι).prod (unif (ι → V))).bind fun c =>
      (shared.bind fun π => coins.map fun a => ((π, own a), out π a)).map (plug own out cross U k c)) =
    experiment shared coins own out cross (insert k U) := Law.ext' fun φ => by
  rw [Law.ex_bind]
  simp only [Law.ex_map]
  rw [Law.ex_comm]
  simp only [experiment, Law.ex_bind, Law.ex_map, Law.ex_prod]
  refine shared.ex_congr fun π => (Law.ex_comm ..).trans (Eq.trans ?_ (Law.ex_pi_update _ k _).symm)
  refine Law.ex_congr _ fun a => Law.ex_congr _ fun b => Law.ex_congr _ fun u => congrArg φ ?_
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · by_cases hi : i = k <;> simp [plug, view, hi]
  · by_cases hi : i = k
    · simp [plug, view, hi, unseen k (by simp)]
    · by_cases hU : i ∈ U
      · simp [plug, view, hi, hU, unseen i (by simp [hU])]
      · simp [plug, view, hi, hU]

theorem plug_ideal (new : k ∉ U) : (((coins.iid ι).prod (unif (ι → V))).bind fun c =>
      ((shared.bind fun π => coins.map fun a => (π, own a)).prod (unif V)).map (plug own out cross U k c)) =
    experiment shared coins own out cross U := Law.ext' fun φ => by
  rw [Law.ex_bind]
  simp only [Law.ex_map]
  rw [Law.ex_comm]
  simp only [experiment, Law.ex_bind, Law.ex_map, Law.ex_prod, unif_fun ι V]
  refine shared.ex_congr fun π => (coins.ex_congr fun _ => Law.ex_comm (unif V) (coins.iid ι) _).trans ?_
  refine (Law.ex_comm ..).trans (Eq.trans ?_ (Law.ex_pi_update _ k _).symm)
  refine Law.ex_congr _ fun a => Law.ex_congr _ fun b => (Law.ex_comm ..).trans (Eq.trans ?_ (Law.ex_pi_update _ k _).symm)
  refine Law.ex_congr _ fun u => Eq.trans ?_ (ex_unif_comp (law_add_right (cross a k)) _)
  refine Law.ex_congr _ fun v => congrArg φ (Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_))
  · by_cases hi : i = k <;> simp [plug, view, hi]
  · by_cases hi : i = k
    · simp [plug, view, hi, new]
    · by_cases hU : i ∈ U
      · simp [plug, view, hi, hU, unseen i (by simp [hU])]
      · simp [plug, view, hi, hU]

omit unseen [Finite V] in
theorem degLE_plug [AddCommGroup X] [Module F2 X] [Bits X] [LinearBits X] [AddCommGroup Y] [Module F2 Y] [Bits Y]
    [LinearBits Y] [Module F2 V] [Bits V] [LinearBits V] {d : ℕ} (degree : ∀ a, DegLE (fun π => out π a) d)
    (c : (ι → A) × (ι → V)) : DegLE (plug own out cross U k c) (d + 1) := by
  have one : 1 ≤ d + 1 := by omega
  refine degLE_pair (degLE_pair ((degLE_of_affine IsAffine.id.fst.fst).mono one) (degLE_pi.2 fun i => ?_))
    (degLE_pi.2 fun i => ?_)
  · split_ifs
    exacts [(degLE_of_affine IsAffine.id.fst.snd).mono one, .const _]
  · split_ifs
    exacts [((degLE_of_affine IsAffine.id.snd).mono one).add (.const _),
      (((degree _).comp_affine IsAffine.id.fst.fst).mono (by omega)).add (.const _), .const _]

end Hybrid

end BeyondAlekhnovich
