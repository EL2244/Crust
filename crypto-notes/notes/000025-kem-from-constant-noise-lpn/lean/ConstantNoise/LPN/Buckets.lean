import ConstantNoise.Coins.Loops
import ConstantNoise.LPN.Samples
import ConstantNoise.LPN.Sieve
import ConstantNoise.Programming.Sampling
import ConstantNoise.Programming.Solvers
import ConstantNoise.Programming.Tables

/-!
# Filling the buckets

The first part of a sample has 103 + 54 bits. The solver discards the sample unless the last 54 are zero, and then the
first 103 name its bucket. One pass over 148 · 2^157 samples gives every bucket one sample, and there are n + L + 1
passes. Only the buckets are ever stored, so the memory stays far below the number of samples.
-/

noncomputable section
namespace ConstantNoise.LPN
open Complexity
variable {α : Type} [Bits α] {h z d R : ℕ}

@[fun_prop] theorem isProj_front {f : α → Str (h + z)} (hf : IsProj f) : IsProj fun x => front (f x) :=
  .pi fun i => (IsProj.apply (Fin.castAdd z i)).comp hf

@[fun_prop] theorem isProj_back {f : α → Str (h + z)} (hf : IsProj f) : IsProj fun x => back (f x) :=
  .pi fun i => (IsProj.apply (Fin.natAdd h i)).comp hf

/-- The first part that the samples of a bucket have in common. -/
def bucketName (z : ℕ) (key : Str h) : Str (h + z) := Fin.append key 0

/-- The rest of a sample whose first part is `u`. -/
def restOf (s : Secret (h + z + d)) (u : Str (h + z)) : Law (Equation d) := sampleOff (back s.value) (u ⬝ᵥ front s.value)

/-- Draw a sample, and store it if its first part is the name of a bucket. -/
theorem routine_sieveStep (hh : h = 103) (hz : z = 54) (hd : d = 4195) :
    Routine (fun (s : Table (Str h) (Equation d) × Secret (h + z + d)) (_ : α) =>
      (sieveStep (bucketName z) front (restOf s.2) s.1).map fun table => ((table, s.2), ())) (.ofTime 17622) := by
  have sample : ReadsOnly (fun (s : Secret (h + z + d)) (_ : α) => lpnSample s.value) _ := Routine.sample
  have first : IsProj fun p : α × Equation (h + z + d) => front p.2.1 := by fun_prop
  have named := HasCirc.eqTest (((isProj_front first).append (IsProj.const (0 : Str z))).hasCirc (s := 0))
    (first.hasCirc (s := 0))
  have look := (sample.map ((IsProj.id.snd.hasCirc (s := 0)).prodMk named)).beside (τ := Table (Str h) (Equation d))
  have store := ((Updates.store (K := Str h) (V := Equation d)).zoom (IsPart.fst (τ := Secret (h + z + d)))).comp_proj
    (g := fun p : α × Equation (h + z + d) × F2 => (front (front p.2.1.1), back p.2.1.1, p.2.1.2)) (by fun_prop)
  have keep := Updates.ite (p := fun p => p.2.2 = 1) store (IsProj.const ()).computes.updates IsProj.id.snd.snd fun _ => .rfl
  refine ((look.routine.bind keep.performs.routine).mono (by count_costs; omega)).congr fun ⟨table, s⟩ _ => ?_
  rw [lpnSample_eq, sampleOff_split]
  simp only [sieveStep, restOf, zero_add, Law.bind_map, Law.map_map, Law.map_bind, Law.bind_bind, front_append, back_append]
  refine Law.bind_congr _ fun u => Law.bind_congr _ fun x => ?_
  by_cases e : Fin.append (front u) (0 : Str z) = u <;> simp [bucketName, e]

/-- Each of the 2^103 buckets stays empty with a probability of at most exp(-148). -/
theorem sieve_error (hh : h = 103) (hz : z = 54) :
    (Fintype.card (Str h) * (1 - 1 / Fintype.card (Str (h + z))) ^ (148 * 2 ^ (h + z)) : ℝ) ≤ (2 ^ 171 : ℕ) * slack := by
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  have empty := Real.one_sub_pow_le_exp_neg_mul (x := 1 / 2 ^ (h + z)) (by rw [hh, hz]; norm_num) (148 * 2 ^ (h + z))
  rw [show ((148 * 2 ^ (h + z) : ℕ) * (1 / 2 ^ (h + z)) : ℝ) = 148 by push_cast; field_simp] at empty
  refine (mul_le_mul_of_nonneg_left empty (by positivity)).trans ?_
  rw [hh, slack_eq]
  numerical

/-- A pass takes 148 · 2^157 samples, at less than 17,700 operations each. -/
def passCost : Cost := ⟨2630000 * 2 ^ 157, 2 ^ 182, 4500 * 2 ^ 103, 2 ^ 117⟩

/-- One pass. The chance that a bucket stays empty is within the error that a routine of this length may have. -/
theorem readsOnly_pass (hh : h = 103) (hz : z = 54) (hd : d = 4195) :
    ReadsOnly (fun (s : Secret (h + z + d)) (_ : α) => Law.pi fun key => restOf s (bucketName z key)) passCost := by
  have draws : 148 * 2 ^ (h + z) < 2 ^ 256 := by rw [hh, hz]; norm_num
  have fill := ((routine_sieveStep (α := α × Unit) hh hz hd).loop draws).comp_proj (g := fun a : α => (a, ())) (by fun_prop)
  have read := (Updates.reads (f := fun (table : Table (Str h) (Equation d)) (_ : α × Unit) key => table key)
    fun key => Updates.lookup.comp_proj (IsProj.const key)).zoom (IsPart.fst (τ := Secret (h + z + d)))
  -- The loop leaves the secret alone, and on the table it is the sieve.
  have rounds (s : Secret (h + z + d)) (m table) :
      repeated (fun y : (Table (Str h) (Equation d) × Secret (h + z + d)) × Unit =>
        (sieveStep (bucketName z) front (restOf y.1.2) y.1.1).map fun table => ((table, y.1.2), ())) m ((table, s), ()) =
      (sieve (bucketName z) front (restOf s) m table).map fun table => ((table, s), ()) :=
    repeated_map _ (fun table => ((table, s), ())) (fun _ => rfl) m table
  have sieving := ((fill.bind read.performs.routine).withTables HasCapacity.table).congr
    (f' := fun s _ => (sieve (bucketName z) front (restOf s) (148 * 2 ^ (h + z)) Blank.blank).map fun table => (s, table))
    fun s _ => by dsimp only; rw [rounds]; rfl
  refine Routine.mono (sieving.approx (t := 2 ^ 171)
    (fun s _ => ((sieve_fills (restOf s) (fun key => front_append key 0) _ _).mono (sieve_error hh hz)).map _)
    fun s _ y hy => ?_) ?_
  · obtain ⟨table, -, rfl⟩ := Law.mem_support_map.1 hy
    refine Law.mem_support_map.2 ⟨table, Law.mem_support_pi.2 fun key => ?_, rfl⟩
    have shifted (c : F2) := sampleOff_add (back s.value) 0 (0, c)
    simp only [errorOf_apply, zero_dotProduct, sub_zero, zero_add, ← lpnSample_eq] at shifted
    rw [restOf, ← shifted]
    exact Law.mem_support_map.2 ⟨_, mem_support_lpnSample _ _, sub_add_cancel _ _⟩
  · simp only [passCost, count_table]
    count_costs
    norm_num [hh, hz, hd]

/-- All the passes, after which the first sample of each bucket is added to the others. -/
theorem readsOnly_buckets (hh : h = 103) (hz : z = 54) (hd : d = 4195) (hR : R = 1392640) :
    ReadsOnly (fun (s : Secret (h + z + d)) (_ : α) => (bucket R (back s.value)).iid (Str h))
      ⟨3663 * 10 ^ 9 * 2 ^ 157, 2 ^ 203, 2 ^ 137, 2 ^ 136⟩ := by
  have add := HasCirc.add (s := 0) (t := 0)
    (f := fun (p : (α × (Str h → Equation d)) × (Fin R → Str h → Equation d)) key i => p.2 i key) (g := fun p key _ => p.1.2 key)
    (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  refine (((readsOnly_pass hh hz hd).bind ((ReadsOnly.pi fun _ : Fin R => readsOnly_pass hh hz hd).map add)).mono ?_).congr
    fun s _ => ?_
  · simp only [passCost]
    count_costs
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num [hh, hd, hR]
  · refine (congrArg Law.pi (funext fun key => (bucket_eq _ (bucketName z key ⬝ᵥ front s.value)).symm)).trans ?_
    rw [Law.pi_bind]
    refine Law.bind_congr _ fun first => ?_
    rw [Law.pi_map, pi_transpose]
    rfl

end ConstantNoise.LPN
