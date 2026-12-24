import ShannonKEM.Background.Circuits.BinaryComparison
import ShannonKEM.Quantum.Solver.Circuits
/-!
# The solver's registers

Between two runs the solver holds the instance, the current selection, a flag, two counters and the errors
that it has found. Each bit of its next state is a small formula in these wires.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Sum

section Counters
variable {X : Type} {W : Wires X} {L c : ℕ} {l : X → ℕ} (short : L ≤ 1000) (hl : HasV W (bnum L l))
include short hl

theorem plus_cost (c : ℕ) (i : Fin L) : C1 4000 W fun x => bit ((l x + c).testBit i = true) :=
  C1.le (C1.congr (Cost.out (addc L c l (fun _ => False) W hl (Has.const _))
    fun _ h => .inl ⟨i, h⟩) fun x => by simp [bnum]) (by omega)

theorem less_cost (bound : ∀ x, l x < 2 ^ L) (hc : c < 2 ^ L) : B1 4000 W fun x => l x < c :=
  C1.le (B1.congr (ltv L l (fun _ => c) (fun _ => False) W hl (fun _ => Has.const _)
    (fun x => ⟨bound x, hc⟩) (Has.const _)) fun x => by simp) (by omega)

theorem minus_cost (bound : ∀ x, l x < 2 ^ L) (hc : c < 2 ^ L) (i : Fin L) :
    C1 16003 W fun x => bit ((l x - c).testBit i = true) := by
  refine (select (less_cost short hl bound hc) (Has.const 0).c1
    (plus_cost short hl (2 ^ L - c) i)).congr fun x => ?_
  split_ifs with h
  · simp [Nat.sub_eq_zero_of_le h.le, bit]
  · rw [show l x + (2 ^ L - c) = 2 ^ L + (l x - c) by omega, Nat.testBit_two_pow_add_gt i.2]

end Counters

/-- The state of the solver, whose counters have `L` bits. -/
structure Machine (ρ ν ι : Type) (up L : ℕ) where
  H : ν → Bits ρ
  s : Bits ρ
  selection : ι ↪ ν
  /-- The selection has been dropped, and the solver waits for the next batch. -/
  waiting : Bool
  /-- The level of the walk. -/
  level : ℕ
  /-- The steps that the walk has left, or the acceptances that a count still needs. -/
  left : ℕ
  errors : Bits ν
  fits : level + left * up + left < 2 ^ L
  idle : waiting → left = 0

namespace Machine
variable {ρ ν ι : Type} {up L n : ℕ}

def wires (x : Machine ρ ν ι up L) : Bits (ν × ρ ⊕ ρ ⊕ ι × ν ⊕ Unit ⊕ Fin L ⊕ Fin L ⊕ ν) :=
  (fun p => x.H p.1 p.2) ⧺ x.s ⧺ (fun p => bit (p.2 = x.selection p.1)) ⧺
    (fun _ => bit (x.waiting = true)) ⧺ bnum L level x ⧺ bnum L left x ⧺ x.errors

/-- Each wire of the state `f x` costs `n` gates. -/
def Cheap (n : ℕ) (f : Machine ρ ν ι up L → Machine ρ ν ι up L) : Prop :=
  ∀ i, C1 n (vec wires) fun x => (f x).wires i

/-- A step up, unless the walk has ended. -/
def climb (x : Machine ρ ν ι up L) : Machine ρ ν ι up L :=
  { x with
    level := if x.left < 1 then x.level else x.level + up
    left := x.left - 1
    fits := by
      have := x.fits
      rcases h : x.left with _ | n <;> rw [h] at this
      · simpa using this
      · rw [Nat.succ_mul] at this
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]; omega
    idle := fun h => by rw [x.idle h] }

/-- A step down, unless the walk has ended. -/
def descend (down : ℕ) (x : Machine ρ ν ι up L) : Machine ρ ν ι up L :=
  { x with
    level := if x.left < 1 then x.level else x.level - down
    left := x.left - 1
    fits := by
      have := x.fits
      have := Nat.mul_le_mul_right up (Nat.sub_le x.left 1)
      split_ifs <;> omega
    idle := fun h => by rw [x.idle h] }

/-- Set the counters, and perhaps the selection. -/
def reset (σ : Option (ι ↪ ν)) (level left : ℕ) (fits : level + left * up + left < 2 ^ L)
    (x : Machine ρ ν ι up L) : Machine ρ ν ι up L :=
  { x with selection := σ.getD x.selection, waiting := false, level, left, fits, idle := nofun }

/-- Drop the selection. -/
def pause (x : Machine ρ ν ι up L) : Machine ρ ν ι up L :=
  { x with waiting := true, left := 0, fits := by have := x.fits; omega, idle := fun _ => rfl }

/-- After a rejection the walk steps down, or gives up and goes to the state `anew`. -/
def reject (down : ℕ) (anew : Machine ρ ν ι up L → Machine ρ ν ι up L) (x : Machine ρ ν ι up L) :
    Machine ρ ν ι up L :=
  if ¬ x.left < 1 ∧ x.level < up + down then anew x else descend down x

/-- Column `j` is an error if the count has not been reached. -/
def record [DecidableEq ν] (j : ν) (x : Machine ρ ν ι up L) : Machine ρ ν ι up L :=
  { x with errors := Function.update x.errors j (if x.left < 1 then 0 else 1) }

theorem has_waiting : B1 0 (vec wires) fun x : Machine ρ ν ι up L => x.waiting = true :=
  (wire wires (inr (inr (inr (inl ()))))).c1

theorem has_level : HasV (vec wires) (bnum L (level : Machine ρ ν ι up L → ℕ)) :=
  fun i => wire wires (inr (inr (inr (inr (inl i)))))

theorem has_left : HasV (vec wires) (bnum L (left : Machine ρ ν ι up L → ℕ)) :=
  fun i => wire wires (inr (inr (inr (inr (inr (inl i))))))

theorem level_lt (x : Machine ρ ν ι up L) : x.level < 2 ^ L := by have := x.fits; omega

theorem left_lt (x : Machine ρ ν ι up L) : x.left < 2 ^ L := by have := x.fits; omega

theorem cheap_id : Cheap n (id : Machine ρ ν ι up L → _) := fun i => (wire wires i).c1

theorem Cheap.mono {f : Machine ρ ν ι up L → _} {m : ℕ} (h : Cheap n f) (le : n ≤ m := by omega) :
    Cheap m f := fun i => (h i).le le

theorem Cheap.ite {p : Machine ρ ν ι up L → Prop} [DecidablePred p] {f g : Machine ρ ν ι up L → _} {m : ℕ}
    (hp : B1 m (vec wires) p) (hf : Cheap n f) (hg : Cheap n g) :
    Cheap (2 * m + 2 * n + 3) fun x => if p x then f x else g x :=
  fun i => (select hp (hf i) (hg i)).congr fun _ => (apply_ite (wires · i) ..).symm

theorem cheap_reset (σ : Option (ι ↪ ν)) (level left : ℕ) (fits : level + left * up + left < 2 ^ L) :
    Cheap n (reset (ρ := ρ) σ level left fits) := by
  intro i
  have kept := cheap_id (n := n) (up := up) i
  rcases i with _ | _ | p | _ | i | i | _
  iterate 2 exact kept
  · rcases σ with _ | σ
    exacts [kept, (Has.const (bit (p.2 = σ p.1))).c1]
  exacts [(Has.const (bit (false = true))).c1, (Has.const (bit (level.testBit i = true))).c1,
    (Has.const (bit (left.testBit i = true))).c1, kept]

theorem cheap_pause : Cheap n (pause : Machine ρ ν ι up L → _) := by
  intro i
  have kept := cheap_id (n := n) (up := up) i
  rcases i with _ | _ | _ | _ | _ | i | _
  iterate 3 exact kept
  exacts [(Has.const (bit (true = true))).c1, kept, (Has.const (bit (Nat.testBit 0 i = true))).c1, kept]

variable (short : L ≤ 1000) (one : 1 < 2 ^ L)
include short one

theorem cheap_climb : Cheap 16003 (climb : Machine ρ ν ι up L → _) := by
  intro i
  have kept {n} := cheap_id (n := n) (up := up) i
  rcases i with _ | _ | _ | _ | i | i | _
  iterate 4 exact kept
  · refine (select (less_cost short has_left left_lt one) kept (plus_cost short has_level up i)).congr
      fun x => ?_
    exact (apply_ite (fun n : ℕ => bit (n.testBit i = true)) (x.left < 1) x.level (x.level + up)).symm
  exacts [minus_cost short has_left left_lt one i, kept]

theorem cheap_descend {down : ℕ} (small : down < 2 ^ L) :
    Cheap 40009 (descend down : Machine ρ ν ι up L → _) := by
  intro i
  have kept {n} := cheap_id (n := n) (up := up) i
  rcases i with _ | _ | _ | _ | i | i | _
  iterate 4 exact kept
  · refine (select (less_cost short has_left left_lt one) kept
      (minus_cost short has_level level_lt small i)).congr fun x => ?_
    exact (apply_ite (fun n : ℕ => bit (n.testBit i = true)) (x.left < 1) x.level (x.level - down)).symm
  exacts [(minus_cost short has_left left_lt one i).le (by omega), kept]

theorem cheap_record [DecidableEq ν] (j : ν) : Cheap 8003 (record j : Machine ρ ν ι up L → _) := by
  intro i
  have kept {n} := cheap_id (n := n) (up := up) i
  rcases i with _ | _ | _ | _ | _ | _ | i
  iterate 6 exact kept
  rcases eq_or_ne j i with rfl | h
  · exact (select (n := 0) (less_cost short has_left left_lt one) (Has.const 0).c1 (Has.const 1).c1).congr
      fun x => (Function.update_self j _ x.errors).symm
  · exact kept.congr fun x => (Function.update_of_ne h.symm _ x.errors).symm

theorem cheap_reject {down : ℕ} (small : up + down < 2 ^ L)
    {anew : Machine ρ ν ι up L → Machine ρ ν ι up L} (h : Cheap 40009 anew) :
    Cheap 100000 (reject down anew) :=
  (Cheap.ite (p := fun x => ¬ x.left < 1 ∧ x.level < up + down) (B1.op (fun a b => ¬ a ∧ b)
    (less_cost short has_left left_lt one) (less_cost short has_level level_lt small))
    h (cheap_descend short one (show down < _ by omega))).mono

end Machine
end ShannonKEM.KEM.Solver
