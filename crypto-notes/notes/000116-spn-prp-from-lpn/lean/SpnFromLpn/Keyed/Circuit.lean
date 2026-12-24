import SpnFromLpn.Definitions
import SpnFromLpn.Keyed.Convolution

/-!
# Keyed circuits (Definition 8.1)

A keyed gate adds `(x + k) (y + k')` to its target, with two uniform key bits of its own. A keyed circuit is a list of such
gates, and `run` gives the random permutation that it computes. Permutations multiply from right to left, so the first
gate is the last factor.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv

variable {U V W : Type}

/-- The two controls and the target of a gate. -/
@[ext] structure KeyedGate (W : Type) where
  fst : W
  snd : W
  target : W

namespace KeyedGate

/-- The three wires are distinct. Any other gate does nothing, and is dropped before the cipher is laid out. -/
def Valid (g : KeyedGate W) : Prop := g.fst ≠ g.snd ∧ g.fst ≠ g.target ∧ g.snd ≠ g.target

instance [DecidableEq W] : DecidablePred (Valid (W := W)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The same gate on other wires. -/
def map (f : V → W) (g : KeyedGate V) : KeyedGate W := ⟨f g.fst, f g.snd, f g.target⟩

@[simp] theorem map_fst (f : V → W) (g : KeyedGate V) : (g.map f).fst = f g.fst := rfl
@[simp] theorem map_snd (f : V → W) (g : KeyedGate V) : (g.map f).snd = f g.snd := rfl
@[simp] theorem map_target (f : V → W) (g : KeyedGate V) : (g.map f).target = f g.target := rfl

theorem valid_map {f : V → W} (hf : Function.Injective f) {g : KeyedGate V} : (g.map f).Valid ↔ g.Valid := by
  simp [Valid, hf.eq_iff]

open Classical in
/-- What the gate does under the key bits `k`. -/
def perm (g : KeyedGate W) (k : F2 × F2) : Perm (W → F2) :=
  Function.Involutive.toPerm
    (fun x w => x w + if g.Valid ∧ w = g.target then (x g.fst + k.1) * (x g.snd + k.2) else 0) fun x => by
      funext w
      by_cases h : g.Valid
      · simp [h, h.2.1, h.2.2, add_assoc, CharTwo.add_self_eq_zero]
      · simp [h]

theorem perm_apply [DecidableEq W] (g : KeyedGate W) (k : F2 × F2) (x : W → F2) (w : W) :
    g.perm k x w = x w + if g.Valid ∧ w = g.target then (x g.fst + k.1) * (x g.snd + k.2) else 0 := by
  change x w + @ite _ _ (_) _ _ = _
  congr

theorem perm_apply_target {g : KeyedGate W} (h : g.Valid) (k : F2 × F2) (x : W → F2) :
    g.perm k x g.target = x g.target + (x g.fst + k.1) * (x g.snd + k.2) := by
  classical simp [perm_apply, h]

theorem perm_apply_of_ne {g : KeyedGate W} {w : W} (h : w ≠ g.target) (k : F2 × F2) (x : W → F2) :
    g.perm k x w = x w := by
  classical simp [perm_apply, h]

theorem perm_of_not_valid {g : KeyedGate W} (h : ¬g.Valid) (k : F2 × F2) : g.perm k = 1 := by
  classical exact Equiv.ext fun x => funext fun w => by simp [perm_apply, h]

@[simp] theorem perm_inv (g : KeyedGate W) (k : F2 × F2) : (g.perm k)⁻¹ = g.perm k := rfl

end KeyedGate

/-- A list of keyed gates, in the order in which they are applied. -/
abbrev KeyedCircuit (W : Type) : Type := List (KeyedGate W)

/-- The permutation that a circuit computes under independent uniform keys. -/
def run : KeyedCircuit W → Law (Perm (W → F2))
  | [] => 1
  | g :: c => run c * law g.perm

/-- The same circuit on other wires. -/
def relabel (f : V → W) (c : KeyedCircuit V) : KeyedCircuit W := c.map (KeyedGate.map f)

/-- The circuit is run `n` times, each time under new keys. -/
def repeated (n : ℕ) (c : KeyedCircuit W) : KeyedCircuit W := (List.replicate n c).flatten

@[simp] theorem length_relabel (f : V → W) (c : KeyedCircuit V) : (relabel f c).length = c.length := List.length_map _

@[simp] theorem length_repeated (n : ℕ) (c : KeyedCircuit W) : (repeated n c).length = n * c.length := by
  simp [repeated]

theorem relabel_append (f : V → W) (c d : KeyedCircuit V) : relabel f (c ++ d) = relabel f c ++ relabel f d :=
  List.map_append

theorem relabel_relabel (f : V → W) (e : U → V) (c : KeyedCircuit U) : relabel f (relabel e c) = relabel (f ∘ e) c :=
  List.map_map

theorem relabel_repeated (f : V → W) (n : ℕ) (c : KeyedCircuit V) :
    relabel f (repeated n c) = repeated n (relabel f c) := by
  simp [relabel, repeated]

theorem mem_of_mem_repeated {n : ℕ} {c : KeyedCircuit W} {g : KeyedGate W} (h : g ∈ repeated n c) : g ∈ c := by
  obtain ⟨d, hd, hg⟩ := List.mem_flatten.1 h
  exact List.eq_of_mem_replicate hd ▸ hg

@[simp] theorem run_nil : run ([] : KeyedCircuit W) = 1 := rfl
theorem run_cons (g : KeyedGate W) (c : KeyedCircuit W) : run (g :: c) = run c * law g.perm := rfl
theorem run_singleton (g : KeyedGate W) : run [g] = law g.perm := one_mul _

theorem run_append (c d : KeyedCircuit W) : run (c ++ d) = run d * run c := by
  induction c with
  | nil => exact (mul_one _).symm
  | cons g c ih => rw [List.cons_append, run_cons, run_cons, ih, mul_assoc]

theorem run_repeated (n : ℕ) (c : KeyedCircuit W) : run (repeated n c) = run c ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [pow_succ, ← ih, ← run_append]; rfl

/-- Running a circuit backward inverts it. -/
theorem run_reverse (c : KeyedCircuit W) : run c.reverse = (run c).map (·⁻¹) := by
  induction c with
  | nil => rfl
  | cons g c ih => rw [List.reverse_cons, run_append, run_singleton, run_cons, mul_map_inv, ih]; rfl

theorem run_filter_valid [DecidableEq W] (c : KeyedCircuit W) : run (c.filter (·.Valid)) = run c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases h : g.Valid
    · rw [List.filter_cons_of_pos (by simpa), run_cons, run_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa), run_cons, ih, law_congr (g.perm_of_not_valid h), law_const]
      exact (mul_one _).symm

/-- A property that holds for the gates and passes to products holds for the circuit. -/
theorem run_mem_valuesIn {H : Submonoid (Perm (W → F2))} {c : KeyedCircuit W} (h : ∀ g ∈ c, ∀ k, g.perm k ∈ H) :
    run c ∈ valuesIn H := by
  induction c with
  | nil => exact one_mem _
  | cons g c ih =>
    refine mul_mem (ih fun g hg => h g (List.mem_cons_of_mem _ hg)) fun a ha => ?_
    obtain ⟨k, rfl⟩ := mem_support_law.1 ha
    exact h g List.mem_cons_self k

end SpnFromLpn
