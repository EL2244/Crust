import LossyFunctions.Meter.Labels
import LossyFunctions.Meter.Reweighted

/-!
# Sorting a circuit that is not regular

Going through the values in order, we move each to the next label of a random class. At the end only the histogram
remains.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

/-- The reading of the meter, when the value `y` has `N y` preimages and the class `c` has `ν c` labels. With no labels
it is the paper's Ψ(C), and with no values its Ψ(ν). -/
def reading {V : Type} {e r k m : ℕ} (G : (Output V e r → ℝ) → ℝ) (f : Str k → Output V e r → Fin m → Str m)
    (N : V → ℕ) (ν : Class e → ℕ) : ℝ :=
  weighted G (busesOf m) f (profile e r N ν)

variable [Regime] [Attackers] {u ℓ n m : Scale} {γ : Index → ℝ} {Ω V : Index → Type} [∀ i, Bits (Ω i)]
  [∀ i, Coins (Ω i)] [∀ i, Fintype (Ω i)] [∀ i, Bits (V i)] [∀ i, Data (V i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] {e k : Index → ℕ} {G : ∀ i, (Output (V i) (e i) (len (Ω i)) → ℝ) → ℝ}
  {f : ∀ i, Str (k i) → Output (V i) (e i) (len (Ω i)) → Fin (m i) → Str (m i)} {C : ∀ i, Ω i → V i}

/-- With `e` digits one can write any number of buses, and there are still only polynomially many classes. -/
structure FewClasses (n m : Scale) (e : Index → ℕ) : Prop where
  short : Poly n e
  few : Poly m fun i => 2 ^ e i
  enough : ∀* i, m i < 2 ^ e i

namespace IsWeighting
variable (W : IsWeighting u ℓ n m γ G (fun i => busesOf (m i)) f) (he : FewClasses n m e) (hC : Small n C)
include W he hC

/-- After the values in `S`, the value `y` is moved to the next label of a class that is drawn from `κ`. -/
theorem sort_step {S : ∀ i, Finset (V i)} (hS : Small n fun i z => z ∈ S i) {y : ∀ i, V i} (new : ∀* i, y i ∉ S i)
    (ν : ∀ i, Class (e i) → ℕ) (hν : ∀ i c, ν i c ≤ Fintype.card (V i))
    (room : ∀* i, ∀ c, ν i c * roundSize c.1 + preimages (C i) (y i) ≤ 2 ^ len (Ω i))
    (κ : ∀ i, Law (Class (e i))) (suits : ∀* i, IsClassLaw (m i) (preimages (C i) (y i)) (κ i)) :
    (fun i => reading (G i) (f i) (unmoved (C i) (S i)) (ν i)) ~[n] fun i => (κ i).ex fun c =>
      reading (G i) (f i) (unmoved (C i) (insert (y i) (S i))) fun c' => (if c = c' then 1 else 0) + ν i c' := by
  have nm := W.nm
  obtain ⟨a, ha⟩ := Filter.skolem.1 suits
  let classOf (i) (j : ℕ) : Class (e i) := (a i, bin (e i) j)
  have next : ∀* i, ∀ j, (ν i (classOf i j) + 1) * roundSize (classOf i j).1 ≤ 2 ^ len (Ω i) := by
    filter_upwards [room, ha] with i room ha j
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_left ha.1.1 _).trans (room (classOf i j))
  have sampled := samples_profile he.few (fun i (_ : Unit) => C i) (by small) (fun i => insert (y i) (S i))
    (Small.congr (f := fun i z => z = y i ∨ z ∈ S i) (by small) fun _ _ => propext Finset.mem_insert) ν
    (room.mono fun i h c => ⟨hν i c, (Nat.le_add_right _ _).trans (h c)⟩)
  refine .trans (.of_eventuallyEq (new.mono fun i new => congrArg (weighted (G i) _ (f i)) ?before))
    ((W.move sampled (fun i => .inl (y i)) (fun i j => .inr (classOf i j, bin _ (ν i (classOf i j))))
      (R := fun i => len (Ω i) + e i + e i + 1) (by small [he.short])
      (.of_forall fun i => ⟨rfl, by simp [profile, unmoved]⟩) ?labels ?fits (ha.mono fun _ h => h.1)).trans
      (.of_eventuallyEq ?after))
  case before =>
    rw [← profile_update]
    exact congrArg₂ _ (funext fun z => by by_cases same : z = y i <;> simp [unmoved, same, new]) rfl
  case labels =>
    filter_upwards [he.enough, next] with i enough next j le
    exact ⟨by simp [busesOf, classOf, num_bin (le.trans_lt enough), le], (profile_next _ (next j)).1⟩
  case fits =>
    exact room.mono fun i h => ((Nat.le_add_left _ _).trans (h 0)).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  case after =>
    filter_upwards [ha, next] with i ha next
    rw [ha.2, Law.ex_map]
    exact Law.ex_congr _ fun j => congrArg (weighted (G i) _ (f i)) (profile_next _ (next j)).2.symm

/-- **Lemma 9.8.** The reading of a circuit is the mean reading of its histogram. The class of the value `y` is drawn
from `π (φ y)`, independently for each `y`. -/
theorem sort {Θ : Index → Type} (π : ∀ i, V i → Law (Θ i)) (classOf : ∀ i, Θ i → Class (e i))
    (φ : ∀ i, Equiv.Perm (V i))
    (suits : ∀* i, ∀ y, IsClassLaw (m i) (preimages (C i) y) ((π i (φ i y)).map (classOf i))) :
    (fun i => reading (G i) (f i) (preimages (C i)) fun _ => 0) ~[n] fun i => (Law.pi (π i)).ex fun σ =>
      reading (G i) (f i) (fun _ => 0) (histogram .univ fun y => classOf i (σ y)) := by
  let sorted (i) (S : Finset (V i)) (σ : V i → Θ i) := histogram S fun y => classOf i (σ (φ i y))
  refine (Near.one_by_one hC.cod
    (fun i S => (Law.pi (π i)).ex fun σ => reading (G i) (f i) (unmoved (C i) S) (sorted i S σ))
    fun S hS y new => ?step).congr (fun i => ?first) fun i => Law.ex_congr _ fun σ => ?last
  case first => exact (Law.ex_const _ _).symm
  case last =>
    refine congrArg₂ _ (unmoved_univ _).symm (funext fun c => ?_)
    exact (Equiv.sum_comp (φ i) fun y => if classOf i (σ y) = c then 1 else 0).symm
  -- Draw the class of `y` last, and fix the others.
  refine .trans (b := fun i => (Law.pi (π i)).ex fun σ => ((π i (φ i (y i))).map (classOf i)).ex fun c =>
      reading (G i) (f i) (unmoved (C i) (insert (y i) (S i)))
        fun c' => (if c = c' then 1 else 0) + sorted i (S i) σ c')
    (.ex_support _ fun σ hσ => W.sort_step he hC hS new (fun i => sorted i (S i) (σ i))
      (fun _ _ => histogram_le_card ..) ?room _ (suits.mono fun i h => h (y i)))
    (.of_eventuallyEq (new.mono fun i new => .trans ?resample (Law.ex_pi_update _ (φ i (y i)) _).symm))
  case resample =>
    refine Law.ex_congr _ fun σ => (Law.ex_map ..).trans (Law.ex_congr _ fun θ => congrArg _ (funext fun c => ?_))
    simp only [sorted, histogram, Finset.sum_insert new, update_self]
    refine congrArg _ (Finset.sum_congr rfl fun z hz => ?_)
    rw [update_of_ne ((φ i).injective.ne fun e : z = y i => new (e ▸ hz))]
  case room =>
    filter_upwards [suits, new] with i suits new c
    have : sorted i (S i) (σ i) c * roundSize c.1 ≤ ∑ z ∈ S i, preimages (C i) z := histogram_mul_le _
      (fun z => (suits z).roundSize_le (Law.mem_support_map.2 ⟨_, Law.mem_support_pi.1 (hσ i) _, rfl⟩)) c
    have all := sum_preimages_le (C i) (insert (y i) (S i))
    rw [Finset.sum_insert new] at all
    omega

end IsWeighting

end LossyFunctions.Meter
