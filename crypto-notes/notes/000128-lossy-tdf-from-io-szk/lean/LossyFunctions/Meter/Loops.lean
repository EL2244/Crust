import LossyFunctions.Meter.Buses
import LossyFunctions.Hybrids.Tactic

/-!
# Two loops over a list of trials

One finds the first success of a sampler that may fail, and the other the earliest of `j` arrival times. Both have
small circuits.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

section
variable {R P j : ℕ}

/-- The time at which the first of `j` buses comes, if they arrive at the times `ρ`. -/
def wait (j : ℕ) (ρ : Fin R → Str P) : ℕ := Fin.foldl R (fun x b => if b.val < j then min x (num (ρ b)) else x) (2 ^ P)

theorem le_wait_iff {a : ℕ} {ρ : Fin R → Str P} : a ≤ wait j ρ ↔ a ≤ 2 ^ P ∧ ∀ b : Fin R, b.val < j → a ≤ num (ρ b) := by
  unfold wait
  induction R with
  | zero => simp
  | succ R ih => by_cases h : R < j <;> simp [Fin.foldl_succ_last, Fin.forall_fin_succ', h, ih, and_assoc]

theorem wait_le (j : ℕ) (ρ : Fin R → Str P) : wait j ρ ≤ 2 ^ P := (le_wait_iff.1 le_rfl).1

/-- One more bus, which arrives at the time `t`. -/
theorem wait_update (ρ : Fin R → Str P) (b : Fin R) (t : Str P) : wait (b + 1) (update ρ b t) = min (wait b ρ) (num t) := by
  refine eq_of_forall_le_iff fun a => ?_
  rw [le_min_iff, le_wait_iff, le_wait_iff, forall_update_iff ρ fun c t => c.val < b + 1 → a ≤ num t]
  grind

theorem ex_unif_num (P : ℕ) (φ : ℕ → ℝ) : ((unif (Str P)).ex fun x => φ (num x)) = (below (2 ^ P)).ex φ := by
  rw [ex_below (Nat.two_pow_pos P), ex_unif]
  refine congrArg₂ _ ?_ (by simp)
  exact Finset.sum_nbij' num (bin P) (by simp [num_lt]) (by simp) (by simp) (fun x hx => num_bin (by simpa using hx))
    fun _ _ => rfl

theorem ex_wait (le : j ≤ R) (φ : ℕ → ℝ) :
    ((unif (Fin R → Str P)).ex fun ρ => φ (wait j ρ)) = (firstBus (2 ^ P) j).ex φ := by
  induction j generalizing φ with
  | zero =>
    have none (ρ : Fin R → Str P) : wait 0 ρ = 2 ^ P := eq_of_forall_le_iff (by simp [le_wait_iff])
    simp [none, firstBus]
  | succ j ih =>
    rw [ex_firstBus_succ, ← ih (by omega), unif_fun, Law.iid, Law.ex_pi_update _ (⟨j, le⟩ : Fin R)]
    simp only [wait_update _ ⟨j, le⟩]
    exact Law.ex_congr _ fun ρ => ex_unif_num P fun y => φ (min (wait j ρ) y)

end

variable [Regime] {s : Scale} {X A : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (A i)] {R P : Index → ℕ}
  {j : ∀ i, X i → ℕ}

theorem small_foldl (op : ∀ i, X i → A i → Fin (R i) → A i) (a : ∀ i, A i) (hR : Poly s R)
    (hop : Small₂ s fun i (p : X i × A i) => op i p.1 p.2) : Small s fun i x => Fin.foldl (R i) (op i x) (a i) := by
  refine (Small.loop (fun i b x => ((List.finRange (R i)).take b).foldl (op i x) (a i))
    (fun i b p => if h : b < R i then op i p.1 p.2 ⟨b, h⟩ else a i) hR (.const a hop.dom.left.left hop.cod)
    (fun b _ => ?step) fun i b lt x => ?next).congr fun i x => ?last
  case step =>
    refine (Small.tuple hR hop).wires (fun i v => if h : b i < R i then v ⟨b i, h⟩ else a i) (fun i => ?_) hop.cod
    split_ifs
    exacts [.apply _, .const _]
  case next => simp [List.take_add_one, lt]
  case last => simp [Fin.foldl_eq_foldl_finRange, List.take_of_length_le]

@[small_rule] theorem small_findSome [∀ i, Data (A i)] {o : ∀ i, X i → Fin (R i) → Option (A i)} (hR : Poly s R)
    (hA : Short s A) (ho : Small s o) : Small s fun i x => Fin.findSome? (o i x) :=
  (small_foldl (fun i x (found : Option (A i)) b => found.or (o i x b)) (fun _ => none) hR (by small)).congr
    (by simp [Fin.findSome?])

@[small_rule] theorem small_wait {ρ : ∀ i, X i → Fin (R i) → Str (P i)} (hR : Poly s R) (hP : Poly s P)
    (hj : SmallNat s j) (hρ : Small s ρ) : SmallNat s fun i x => wait (j i x) (ρ i x) := by
  refine (SmallNat.num (small_foldl
    (fun i x (a : Str (P i + 1)) (b : Fin (R i)) =>
      if b.val < j i x then bin (P i + 1) (min (num a) (num (ρ i x b))) else a)
    (fun i => bin (P i + 1) (2 ^ P i)) hR (by small))).congr fun i x => ?_
  rw [wait, Fin.foldl_eq_foldl_finRange, Fin.foldl_eq_foldl_finRange]
  refine Eq.trans (by rw [num_bin (Nat.pow_lt_pow_succ Nat.one_lt_two)]) (List.foldl_hom num
    (g₂ := fun a b => if b.val < j i x then min a (num (ρ i x b)) else a) fun a b => ?_)
  rw [apply_ite num, num_bin ((min_le_left _ _).trans_lt (num_lt a))]

end LossyFunctions.Meter
