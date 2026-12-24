import SpnFromLpn.Feistel.Network
import SpnFromLpn.Feistel.Scrambling
import SpnFromLpn.Feistel.TwoHalves

/-!
# The network with ideal round functions (Lemmas 9.7, 9.9 and 9.14)

In each lap, a difference between two queries stays where it is and reaches one more register. After `ν - 1` laps all the
queries differ on every register, so that the next lap refreshes the registers one by one. The last `ν` laps, run
backward, do the same for ciphertexts.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv Set

variable {ν m n : ℕ} {P : Type} {steps : List (Step ν P)}

theorem IsLaps.split (h : IsLaps (m + n) steps) : ∃ early late, steps = early ++ late ∧ IsLaps m early ∧ IsLaps n late := by
  obtain ⟨laps, rfl, length, full⟩ := h
  exact ⟨_, _, by rw [← List.flatten_append, List.take_append_drop],
    ⟨laps.take m, rfl, by simp [length], fun lap h => full lap (List.mem_of_mem_take h)⟩,
    ⟨laps.drop m, rfl, by simp [length], fun lap h => full lap (List.mem_of_mem_drop h)⟩⟩

theorem IsLaps.scramble_mem (h : IsLaps n steps) (pos : 0 < n) (r : ZMod ν) : .scramble r ∈ steps := by
  obtain ⟨laps, rfl, rfl, full⟩ := h
  obtain ⟨lap, mem⟩ := List.exists_mem_of_length_pos pos
  exact List.mem_flatten.2 ⟨lap, mem, full lap mem r⟩

theorem IsLaps.reverse (h : IsLaps n steps) : IsLaps n steps.reverse := by
  obtain ⟨laps, rfl, rfl, full⟩ := h
  refine ⟨_, List.reverse_flatten, by simp, fun _ mem r => ?_⟩
  obtain ⟨lap, forward, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 mem)
  exact List.mem_reverse.2 (full lap forward r)

namespace Feistel

/-- The wires of the register `r`. -/
def register (r : ZMod ν) : Set (ZMod ν × P) := {w | w.1 = r}

theorem range_eq_register (r : ZMod ν) : range (Function.Embedding.sectR r P) = register r :=
  Set.ext fun w => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨w.2, Prod.ext h.symm rfl⟩⟩

/-- A step of the network in which the register `r` scrambles the next one by `F r`. -/
def idealStep (F : ZMod ν → Law (Perm (ZMod ν × P → F2))) : Step ν P → Law (Perm (ZMod ν × P → F2))
  | .scramble r => F r
  | .padding r g => law (g.map (Prod.mk r)).perm

/-- The whole of that network. -/
def idealNetwork (F : ZMod ν → Law (Perm (ZMod ν × P → F2))) : List (Step ν P) → Law (Perm (ZMod ν × P → F2))
  | [] => 1
  | step :: steps => idealNetwork F steps * idealStep F step

variable {F : ZMod ν → Law (Perm (ZMod ν × P → F2))} {δ : ℝ}

theorem idealNetwork_append (early late : List (Step ν P)) :
    idealNetwork F (early ++ late) = idealNetwork F late * idealNetwork F early := by
  induction early with
  | nil => exact (mul_one _).symm
  | cons step early ih => rw [List.cons_append, idealNetwork, idealNetwork, ih, mul_assoc]

theorem idealNetwork_inv (symmetric : ∀ r, (F r).map (·⁻¹) = F r) (steps : List (Step ν P)) :
    (idealNetwork F steps).map (·⁻¹) = idealNetwork F steps.reverse := by
  induction steps with
  | nil => rfl
  | cons step steps ih =>
    have one : (idealStep F step).map (·⁻¹) = idealNetwork F [step] := by
      refine .trans ?_ (one_mul _).symm
      cases step
      exacts [symmetric _, rfl]
    rw [List.reverse_cons, idealNetwork_append, ← one, ← ih, ← mul_map_inv, idealNetwork]

/-- A padding gate permutes the values of any set of registers. -/
theorem padding_permutes (r : ZMod ν) (g : KeyedGate P) (U : ZMod ν → Prop) :
    ∀ f ∈ (idealStep F (.padding r g)).support, Permutes {w | U w.1} f := by
  classical
  intro _ mem x y same w hw
  obtain ⟨key, rfl⟩ := mem_support_law.1 mem
  rw [KeyedGate.perm_apply, KeyedGate.perm_apply, same hw]
  split_ifs with h
  · have here : U r := (congrArg (fun v : ZMod ν × P => U v.1) h.2).mp hw
    rw [same (x := (g.map (Prod.mk r)).fst) here, same (x := (g.map (Prod.mk r)).snd) here]
  · rfl

variable [NeZero ν] [Fintype P]

/-- The round functions scramble, with an error that also covers the chance that two fresh registers are equal. -/
structure IsIdeal (δ : ℝ) (F : ZMod ν → Law (Perm (ZMod ν × P → F2))) : Prop where
  scrambles : ∀ r, Scrambles (register r) (register (r + 1)) δ (F r)
  symmetric : ∀ r, (F r).map (·⁻¹) = F r
  wide : 1 / 2 ^ Fintype.card P ≤ δ

namespace IsIdeal
variable (ideal : IsIdeal δ F)
include ideal

theorem nonneg : 0 ≤ δ := (ideal.scrambles 0).refreshes.nonneg

/-! ## A difference spreads to every register -/

theorem step_passes (r : ZMod ν) : Spreads (register r) (register (r + 1)) (8 * δ) (F r) := by
  have fresh := (ideal.scrambles r).refreshes
  rw [← range_eq_register (r + 1)] at fresh ⊢
  exact fresh.spreads ideal.wide

theorem step_keeps (step : Step ν P) (r : ZMod ν) : Spreads (register r) (register r) (8 * δ) (idealStep F step) := by
  have nonneg : 0 ≤ 8 * δ := by linarith [ideal.nonneg]
  obtain c | ⟨c, g⟩ := step
  · by_cases target : r = c + 1
    · exact target ▸ (ideal.scrambles c).spreads_target (ideal.step_passes c)
    · exact (spreads_of_permutes fun f hf => (ideal.scrambles c).values f hf (register r)
        (fun _ hr hc _ hv => hv.trans (hc.symm.trans hr)) fun _ hr ht => (target (hr.symm.trans ht)).elim).mono nonneg
  · exact (spreads_of_permutes (padding_permutes c g (· = r))).mono nonneg

theorem keeps (steps : List (Step ν P)) (r : ZMod ν) :
    Spreads (register r) (register r) (steps.length * (8 * δ)) (idealNetwork F steps) := by
  induction steps with
  | nil => exact Spreads.one.mono (by simp)
  | cons step steps ih => exact (ih.mul (ideal.step_keeps step r)).mono (by simp [add_mul])

theorem passes {r : ZMod ν} (mem : .scramble r ∈ steps) :
    Spreads (register r) (register (r + 1)) (steps.length * (8 * δ)) (idealNetwork F steps) := by
  induction mem with
  | head steps => exact ((ideal.keeps steps _).mul (ideal.step_passes r)).mono (by simp [add_mul])
  | tail step _ ih => exact (ih.mul (ideal.step_keeps step r)).mono (by simp [add_mul])

/-- A difference advances by one register in each lap. -/
theorem advances (laps : IsLaps n steps) (r : ZMod ν) :
    Spreads (register r) (register (r + n)) (steps.length * (8 * δ)) (idealNetwork F steps) := by
  induction n generalizing steps with
  | zero => simpa using ideal.keeps steps r
  | succ n ih =>
    obtain ⟨early, late, rfl, laps, lap⟩ := laps.split
    rw [idealNetwork_append, Nat.cast_succ, ← add_assoc]
    exact ((ideal.passes (lap.scramble_mem Nat.one_pos _)).mul (ih laps)).mono (by simp [add_mul, add_comm])

/-- **Diffusion.** After `ν - 1` laps, two different queries differ on every register. -/
theorem diffuses (laps : IsLaps (ν - 1) steps) (r : ZMod ν) :
    Spreads univ (register r) (steps.length * (8 * δ)) (idealNetwork F steps) := by
  refine ⟨(ideal.keeps steps r).nonneg, fun x y differ => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, x w ≠ y w := not_forall.1 fun same => differ fun w _ => same w
  obtain ⟨rest, sum⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt (r - w.1).val_lt)
  obtain ⟨early, late, rfl, laps, -⟩ := (sum ▸ laps).split
  have reach := (ideal.keeps late _).mul (ideal.advances laps w.1)
  rw [← idealNetwork_append, ZMod.natCast_zmod_val, add_sub_cancel] at reach
  exact (reach.le x y fun same => hw (same rfl)).trans (by simp [add_mul, add_comm])

/-! ## One more lap refreshes every register -/

/-- **Covering.** Suppose that after `μ` the queries differ on every register, and the registers in `U` are fresh. If the
steps that follow scramble all the other registers, then everything is fresh. -/
theorem covers {μ : Law (Perm (ZMod ν × P → F2))} {U : ZMod ν → Prop} {p ε : ℝ}
    (differ : ∀ r, Spreads univ (register r) p μ) (fresh : Refreshes univ {w | U w.1} ε μ)
    (rest : ∀ r, U (r + 1) ∨ .scramble r ∈ steps) :
    Refreshes univ univ (ε + steps.length * (p + steps.length * (8 * δ))) (idealNetwork F steps * μ) := by
  induction steps generalizing μ U p ε with
  | nil =>
    have all (r : ZMod ν) : U r := by simpa using rest (r - 1)
    simpa [all, idealNetwork] using fresh
  | cons step steps ih =>
    have differ' (r) := (ideal.step_keeps step r).mul (differ r)
    have δ0 := ideal.nonneg
    have p0 := (differ 0).nonneg
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) steps.length) δ0
    rw [idealNetwork, mul_assoc (idealNetwork F steps), List.length_cons, Nat.cast_succ]
    obtain c | ⟨c, g⟩ := step
    · have scrambles := ideal.scrambles c
      have more : Refreshes univ {w | U w.1 ∨ w.1 = c + 1} _ (F c * μ) :=
        fresh.union (scrambles.refreshes.mul_spreads (differ c))
          (fun f hf => permutes_compl (scrambles.values f hf) (fun _ => id) scrambles.apart)
          fun f hf => scrambles.values f hf _
            (fun w hw hc v hv => show ¬(U v.1 ∨ v.1 = c + 1) from Eq.trans hc (Eq.symm hv) ▸ (hw : ¬(U w.1 ∨ w.1 = c + 1)))
            fun _ hw ht => (hw (.inr ht)).elim
      exact (ih (U := fun r => U r ∨ r = c + 1) differ' more fun r => by simpa [or_assoc] using rest r).mono (by nlinarith)
    · exact (ih differ' (fresh.stays (padding_permutes c g (¬U ·))) fun r => by simpa using rest r).mono (by nlinarith)

/-- `ν` laps send any distinct queries to nearly independent uniform values. -/
theorem half (laps : IsLaps ν steps) (short : steps.length ≤ n) : Randomizes (n ^ 2 * (8 * δ)) (idealNetwork F steps) := by
  obtain ⟨early, late, rfl, laps, lap⟩ := IsLaps.split (m := ν - 1) (n := 1) (steps := steps)
    (by rwa [Nat.sub_add_cancel (NeZero.pos ν)])
  have δ0 := ideal.nonneg
  rw [idealNetwork_append]
  refine ((ideal.covers (U := fun _ => False) (ideal.diffuses laps) refreshes_empty
    fun r => .inr (lap.scramble_mem Nat.one_pos r)).mono ?_).randomizes
  rw [List.length_append] at short
  rw [zero_add, ← add_mul, ← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (by omega) short) (by positivity)

/-- **The ideal network is secure** against any attacker with `q` queries, however much it computes. -/
theorem queryIndist [DecidableEq P] (laps : IsLaps (2 * ν) steps) (short : steps.length ≤ n) (q : ℕ) :
    QueryIndist q (2 * (q ^ 2 * (n ^ 2 * (8 * δ))) + q.choose 2 / Fintype.card (ZMod ν × P → F2))
      ((idealNetwork F steps).map bothWays) (idealPermutation _) := by
  obtain ⟨early, late, rfl, first, second⟩ := (Nat.two_mul ν ▸ laps).split
  have δ0 := ideal.nonneg
  rw [List.length_append] at short
  rw [idealNetwork_append]
  refine two_halves (by positivity) (ideal.half first (by omega)) ?_ q
  rw [idealNetwork_inv ideal.symmetric]
  exact ideal.half second.reverse (by rw [List.length_reverse]; omega)

end IsIdeal
end Feistel
end SpnFromLpn
