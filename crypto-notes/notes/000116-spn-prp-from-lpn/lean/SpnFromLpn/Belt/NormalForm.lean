import SpnFromLpn.Keyed.Circuit

/-!
# An SPN is a circuit of keyed gates (Lemma 9.2)

Pushing the round keys through to the end turns every Toffoli gate into a keyed gate, with two key bits of its own. Pushing
the bit permutations through to the end leaves a circuit in which the wires stand still and the S-boxes move.
-/

noncomputable section
namespace SpnFromLpn.Belt
open Complexity Cryptography Equiv

variable {b : ℕ} {B W : Type}

/-- The gate in the S-box `x`. -/
def boxGate (x : B) : KeyedGate (B × Fin 4) := ⟨(x, 0), (x, 1), (x, 2)⟩

theorem boxGate_valid (x : B) : (boxGate x).Valid := by simp [KeyedGate.Valid, boxGate]

/-- One keyed gate in each S-box. -/
def layer (b : ℕ) : KeyedCircuit (Fin b × Fin 4) := (List.finRange b).map boxGate

/-- The gates of `R` rounds, when each wire is named after the position at which it starts. -/
def rounds (L : Wiring b) (R : ℕ) : KeyedCircuit (Fin b × Fin 4) :=
  (List.range R).flatMap fun τ => relabel (L ^ τ).symm (layer b)

/-- Add a uniform key. -/
def addKey (b : ℕ) : Law (Perm (Block b)) := law fun k : Block b => Equiv.addRight k

/-! ## Pushing the keys through -/

theorem run_ofFn {n : ℕ} (g : Fin n → KeyedGate W) :
    run (List.ofFn g) = law fun k : Fin n → F2 × F2 => (List.ofFn fun i => (g i).perm (k i)).reverse.prod := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, law_const, run_nil, one_eq_pure]
  | succ n ih =>
    rw [List.ofFn_succ, run_cons, ih, law_finCons (n := n), mul_eq_bind', law_bind]
    exact Law.bind_congr _ fun k => (law_map ..).trans (law_congr fun k' => by simp [List.ofFn_succ])

theorem prod_boxGate_apply [DecidableEq B] (k : B → F2 × F2) {l : List B} (hl : l.Nodup) (v : B × Fin 4 → F2) (x : B)
    (j : Fin 4) : (l.map fun x => (boxGate x).perm (k x)).reverse.prod v (x, j) =
      v (x, j) + if x ∈ l ∧ j = 2 then (v (x, 0) + (k x).1) * (v (x, 1) + (k x).2) else 0 := by
  induction l generalizing v with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Perm.mul_apply, ih hl]
    simp only [KeyedGate.perm_apply, boxGate_valid]
    by_cases h : x = y <;> simp [boxGate, h, hy]

/-- A layer of keyed gates is the substitution, with the same key added before and after. -/
theorem run_layer : run (layer b) = law fun k : Block b => Equiv.addRight k * substitute toffoli * Equiv.addRight k := by
  let controls : Block b →+ (Fin b → F2 × F2) := ⟨⟨fun k x => (k (x, 0), k (x, 1)), rfl⟩, fun _ _ => rfl⟩
  have onto : Function.Surjective controls := fun k => ⟨fun p => if p.2 = 0 then (k p.1).1 else (k p.1).2, rfl⟩
  rw [layer, ← List.ofFn_eq_map, run_ofFn, ← law_comp (law_of_surjective controls onto)]
  refine law_congr fun k => Equiv.ext fun v => funext fun ⟨x, j⟩ => ?_
  have word : ∀ (v k : Str 4) (j : Fin 4),
      v j + (if j = 2 then (v 0 + k 0) * (v 1 + k 1) else 0) = toffoli (v + k) j + k j := by decide +kernel
  rw [List.ofFn_eq_map, prod_boxGate_apply _ (List.nodup_finRange b)]
  simp only [List.mem_finRange, true_and]
  exact word (fun j => v (x, j)) (fun j => k (x, j)) j

theorem addKey_absorbs (k : Block b) : (addKey b).map (· * Equiv.addRight k) = addKey b := by
  rw [addKey, law_map, ← law_comp (law_add_left k) fun k' => Equiv.addRight k']
  exact law_congr fun k' => Equiv.ext fun v => add_assoc v k k'

/-- A key passes through the substitution, and is absorbed by the next one. -/
theorem addKey_mul_layer : addKey b * run (layer b) = addKey b * Law.pure (substitute toffoli) * addKey b := by
  rw [run_layer, mul_eq_bind', mul_eq_bind' _ (addKey b), law_bind]
  refine (Law.bind_congr _ fun k => ?_).trans (law_bind (fun k : Block b => Equiv.addRight k) _).symm
  conv_rhs => rw [← addKey_absorbs k]
  simp only [mul_pure, Law.map_map, mul_assoc]

theorem addKey_mul_rewire (L : Wiring b) : addKey b * Law.pure (rewire L) = Law.pure (rewire L) * addKey b :=
  (law_equiv (rewire L) fun k => Equiv.addRight k * rewire L).symm.trans <|
    law_congr (Y := fun k : Block b => rewire L * Equiv.addRight k) fun _ => Equiv.ext fun _ => rfl

theorem law_spn_eq_pow (S : Perm (Str 4)) (L : Wiring b) (R : ℕ) :
    law (spn S L R) = (addKey b * Law.pure (rewire L) * Law.pure (substitute S)) ^ R * addKey b := by
  induction R with
  | zero =>
    rw [pow_zero, one_mul, law_finCons]
    exact Law.bind_congr _ fun k => law_const (Equiv.addRight k)
  | succ R ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, ← ih, law_finCons, mul_eq_bind' _ (addKey b)]
    rfl

/-! ## Pushing the bit permutations through -/

theorem run_mul_rewire (c : KeyedCircuit (Fin b × Fin 4)) (L : Wiring b) :
    run c * Law.pure (rewire L) = Law.pure (rewire L) * run (relabel L.symm c) := by
  induction c with
  | nil => exact (one_mul _).trans (mul_one _).symm
  | cons g c ih =>
    have gate : law g.perm * Law.pure (rewire L) = Law.pure (rewire L) * law (g.map L.symm).perm := by
      rw [mul_pure, pure_mul, law_map, law_map]
      exact law_congr fun k => Equiv.ext fun v => funext fun p => by
        simp [rewire, KeyedGate.perm_apply, KeyedGate.valid_map L.symm.injective]
    rw [run_cons, mul_assoc, gate, ← mul_assoc, ih, mul_assoc]
    rfl

theorem rewire_mul_layer_pow (L : Wiring b) (R : ℕ) :
    (Law.pure (rewire L) * run (layer b)) ^ R = Law.pure (rewire (L ^ R)) * run (rounds L R) := by
  induction R with
  | zero => rfl
  | succ R ih =>
    have last : rounds L (R + 1) = rounds L R ++ relabel (L ^ R).symm (layer b) := by
      simp only [rounds, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [pow_succ', ih, mul_assoc, ← mul_assoc (run _), run_mul_rewire, last, run_append, pow_succ']
    rfl

/-- **Lemma 9.2.** The SPN is a keyed circuit, followed by a fixed bit permutation and the addition of a key. -/
theorem normal_form (L : Wiring b) (R : ℕ) :
    law (spn toffoli L R) = addKey b * Law.pure (rewire (L ^ R)) * run (rounds L R) := by
  have round : SemiconjBy (addKey b) (Law.pure (rewire L) * run (layer b))
      (addKey b * Law.pure (rewire L) * Law.pure (substitute toffoli)) := by
    rw [SemiconjBy, ← mul_assoc, addKey_mul_rewire, mul_assoc, addKey_mul_layer]
    simp only [mul_assoc]
  rw [law_spn_eq_pow, ← (round.pow_right R).eq, rewire_mul_layer_pow, mul_assoc]

end SpnFromLpn.Belt
