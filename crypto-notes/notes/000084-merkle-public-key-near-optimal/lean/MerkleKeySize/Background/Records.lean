import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Basic

/-!
# Records of oracle values

A record is the paper's list `L` of queries with their answers, and `L.oracles` is its `U_σ`: the uniform distribution on
the oracles that are consistent with `L`.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography
open scoped Classical

/-- The values of an oracle that someone knows, or pretends to know. -/
abbrev Record (Q R : Type) : Type := Q → Option R

namespace Record
variable {Q R α : Type} {L : Record Q R} {O O' : Q → R} {A : QueryAlg Q R α} {x z : Q} {y : R}

def empty : Record Q R := fun _ => none

/-- The record with the entry `x ↦ y` added. -/
def set (L : Record Q R) (x : Q) (y : R) : Record Q R := Function.update L x (some y)

/-- The oracle `O` is consistent with the record. -/
def Fits (L : Record Q R) (O : Q → R) : Prop := ∀ x y, L x = some y → O x = y

/-- The oracle that follows the record where it has an entry, and `O` elsewhere. -/
def overlay (L : Record Q R) (O : Q → R) : Q → R := fun x => (L x).getD (O x)

/-- The record after `A` has been run on an oracle `O` that fits `L`. -/
def add (L : Record Q R) (A : QueryAlg Q R α) (O : Q → R) : Record Q R :=
  fun x => if L x ≠ none ∨ x ∈ A.asked O then some (O x) else none

/-- The queries of a run that lie outside the record. -/
def newQueries (L : Record Q R) (A : QueryAlg Q R α) (O : Q → R) : Finset Q := (A.asked O).toFinset.filter (L · = none)

@[simp] theorem empty_apply : (empty : Record Q R) x = none := rfl
@[simp] theorem fits_empty : (empty : Record Q R).Fits O := nofun
theorem set_apply : L.set x y z = if z = x then some y else L z := Function.update_apply ..
@[simp] theorem mem_newQueries : x ∈ L.newQueries A O ↔ x ∈ A.asked O ∧ L x = none := by simp [newQueries]

theorem set_eq_none : L.set x y z = none ↔ z ≠ x ∧ L z = none := by grind [set_apply]
theorem add_eq_none : L.add A O x = none ↔ L x = none ∧ x ∉ A.asked O := by grind [add]
theorem fits_set (new : L x = none) : (L.set x y).Fits O ↔ L.Fits O ∧ O x = y :=
  ⟨fun h => ⟨fun z r e => h z r (by grind [set_apply]), h x y (by simp [set_apply])⟩, by grind [Fits, set_apply]⟩
theorem fits_overlay : L.Fits (L.overlay O) := by grind [Fits, overlay]
theorem fits_add_self : (L.add A O).Fits O := by grind [Fits, add]

theorem newQueries_add {β : Type} (B : QueryAlg Q R β) :
    (L.add A O).newQueries B O = (L.newQueries B O).filter (· ∉ A.asked O) := by
  ext
  simp [add_eq_none, and_assoc]

theorem fits_add (h : L.Fits O) : (L.add A O).Fits O' ↔ L.Fits O' ∧ ∀ x ∈ A.asked O, O' x = O x := by
  refine ⟨fun h' => ⟨fun x y e => ?_, fun x hx => h' _ _ (by simp [add, hx])⟩, fun ⟨old, asked⟩ x y e => ?_⟩
  · exact h' x y (by simp [add, e, h x y e])
  · cases known : L x <;> grind [Fits, add]

/-- The new record determines the run. -/
theorem run_eq_of_fits_add (h : (L.add A O).Fits O') : A.run O' = A.run O :=
  QueryAlg.run_congr fun x hx => h x _ (by simp [add, hx])

theorem add_eq_add_iff (h : L.Fits O) : L.Fits O' ∧ L.add A O' = L.add A O ↔ (L.add A O).Fits O' := by
  refine ⟨fun e => e.2 ▸ fits_add_self, fun h' => ⟨((fits_add h).1 h').1, funext fun x => ?_⟩⟩
  have := h' x (O x)
  simp only [add, QueryAlg.asked_congr ((fits_add h).1 h').2] at this ⊢
  grind

/-! ## One query at a time -/

variable {k : R → QueryAlg Q R α}

theorem add_ret (h : L.Fits O) (a : α) : L.add (.ret a) O = L := by
  funext x
  cases e : L x with
  | none => simp [add, e]
  | some y => simp [add, e, h x y e]

theorem add_ask_old (h : L.Fits O) (old : L x = some y) : L.add (.ask x k) O = L.add (k y) O := by
  funext z
  by_cases e : z = x <;> simp [add, e, old, h x y old]

theorem add_ask_new (e : O x = y) : L.add (.ask x k) O = (L.set x y).add (k y) O := by
  funext z
  by_cases hz : z = x <;> simp [add, set_apply, hz, e]

@[simp] theorem newQueries_ret (a : α) : L.newQueries (.ret a) O = ∅ := by simp [newQueries]

theorem newQueries_ask_old (h : L.Fits O) (old : L x = some y) : L.newQueries (.ask x k) O = L.newQueries (k y) O := by
  ext z
  by_cases e : z = x <;> simp [e, old, h x y old]

theorem newQueries_ask_new (new : L x = none) (e : O x = y) :
    L.newQueries (.ask x k) O = insert x ((L.set x y).newQueries (k y) O) := by
  ext z
  by_cases hz : z = x <;> simp [hz, new, e, set_apply]

theorem notMem_newQueries_set : x ∉ (L.set x y).newQueries A O := by simp [set_apply]

theorem card_newQueries_le : (L.newQueries A O).card ≤ (A.asked O).length :=
  (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)

/-- Run `A`, and return the new record. -/
def recording (L : Record Q R) : QueryAlg Q R α → QueryAlg Q R (Record Q R)
  | .ret _ => .ret L
  | .ask x k => .ask x fun y => (L.set x y).recording (k y)

theorem asked_recording : (L.recording A).asked O = A.asked O := by
  induction A generalizing L <;> simp [recording, *]

theorem run_recording (h : L.Fits O) : (L.recording A).run O = L.add A O := by
  induction A generalizing L with
  | ret a => exact (add_ret h a).symm
  | ask x k ih => exact (ih (O x) (by grind [Fits, set_apply])).trans (add_ask_new rfl).symm

/-! ## A random oracle that fits the record -/

variable [Finite Q] [Finite R] [Nonempty R]

/-- The uniform distribution on the oracles that fit the record. -/
def oracles (L : Record Q R) : Law (Q → R) := (randomOracle Q R).cond L.Fits

theorem pr_fits_pos (L : Record Q R) : 0 < (randomOracle Q R).pr L.Fits :=
  pr_unif_pos ⟨L.overlay (Classical.arbitrary _), fits_overlay⟩

@[simp] theorem mem_support_oracles : O ∈ L.oracles.support ↔ L.Fits O := by
  simp [oracles, Law.mem_support_cond L.pr_fits_pos]

@[simp] theorem oracles_empty : (empty : Record Q R).oracles = randomOracle Q R := Law.cond_eq_self fun _ _ => fits_empty

theorem fits_of_mem_support_cond {E : (Q → R) → Prop} (h : O ∈ (L.oracles.cond E).support) : L.Fits O :=
  mem_support_oracles.1 (Law.support_cond_subset _ _ h)

theorem oracles_cond {E : (Q → R) → Prop} {L' : Record Q R} (h : ∀ O, L.Fits O ∧ E O ↔ L'.Fits O) :
    L.oracles.cond E = L'.oracles := by
  have e : (fun O => L.Fits O ∧ E O) = L'.Fits := funext fun O => propext (h O)
  rw [oracles, Law.cond_cond (e ▸ L'.pr_fits_pos), e, oracles]

theorem oracles_cond_apply (new : L x = none) : L.oracles.cond (· x = y) = (L.set x y).oracles :=
  oracles_cond fun _ => (fits_set new).symm

theorem oracles_cond_add (h : L.Fits O) : L.oracles.cond (L.add A · = L.add A O) = (L.add A O).oracles :=
  oracles_cond fun _ => add_eq_add_iff h

/-- The values outside the record are independent and uniform. -/
theorem oracles_eq_pi (L : Record Q R) : L.oracles = Law.pi fun x => (L x).elim (unif R) Law.pure := by
  have pos x : 0 < (unif R).pr fun r => ∀ y, L x = some y → r = y :=
    pr_unif_pos ⟨_, fits_overlay (O := Classical.arbitrary _) x⟩
  rw [oracles, randomOracle, unif_fun]
  refine (Law.pi_cond pos).trans (congrArg Law.pi (funext fun x => ?_))
  have := pos x
  cases e : L x with
  | none => exact Law.cond_eq_self (by simp)
  | some y =>
    rw [e] at this
    exact (Law.map_congr_support _ (f := id) fun r hr => ((Law.mem_support_cond this).1 hr).2 y rfl).trans
      (Law.map_const _ _)

theorem oracles_map_apply (new : L x = none) : L.oracles.map (· x) = unif R := by
  rw [oracles_eq_pi, Law.pi_map_apply, new, Option.elim]

theorem oracles_set (L : Record Q R) (x : Q) (y : R) : (L.set x y).oracles = L.oracles.map (Function.update · x y) := by
  rw [oracles_eq_pi, oracles_eq_pi]
  refine Eq.trans ?_ (Law.pi_update (fun z => (L z).elim (unif R) Law.pure) x (Law.pure y))
  refine congrArg Law.pi (funext fun z => ?_)
  by_cases e : z = x <;> simp [set_apply, Function.update_apply, e]

/-- Lazy sampling: first draw the value at a new point, and then the rest. -/
theorem ex_oracles_new (new : L x = none) (φ : (Q → R) → ℝ) :
    L.oracles.ex φ = (unif R).ex fun y => (L.set x y).oracles.ex φ := by
  simpa only [oracles_map_apply new, oracles_cond_apply new] using (L.oracles.ex_ex_cond (· x) fun _ => φ).symm

/-- After a run, the oracle is uniform among those that fit the new record. -/
theorem ex_oracles_add (L : Record Q R) (A : QueryAlg Q R α) (φ : α → Record Q R → (Q → R) → ℝ) :
    (L.oracles.ex fun O => φ (A.run O) (L.add A O) O) =
      L.oracles.ex fun O => (L.add A O).oracles.ex (φ (A.run O) (L.add A O)) := by
  rw [← L.oracles.ex_ex_cond (L.add A) fun L' O => φ (A.run O) L' O, Law.ex_map]
  refine Law.ex_congr_support _ fun O hO => ?_
  rw [oracles_cond_add (mem_support_oracles.1 hO)]
  exact Law.ex_congr_support _ fun O' hO' => by rw [run_eq_of_fits_add (mem_support_oracles.1 hO')]

end Record
end MerkleKeySize
