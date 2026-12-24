import SpnFromLpn.Belt.Layout
import SpnFromLpn.Belt.Schedule
import SpnFromLpn.Feistel.Network

/-!
# The executions may be taken one after another (Lemma 9.4)

While a pair of registers travels down the pipeline, no other gate touches it. So an execution that starts later never gets
to a wire first, and the gates may be sorted by the start of their executions. What appears is the Feistel network.
-/

noncomputable section
namespace SpnFromLpn.Belt
open Complexity Equiv

variable {b : ℕ} {P : Type} {Φ : KeyedCircuit (P ⊕ P)} {seat : Fin b × Fin 4 ≃ Place Φ.length × P}
  {box : Fin Φ.length → Fin b} {a a' : ℕ × Fin b}

theorem wireAt_pairAt {ℓ : ℕ} (τ : ℕ) (r : Place ℓ) (u : P ⊕ P) :
    wireAt τ (pairAt r u) = pairAt (r - 8 * (τ : Place ℓ)) u := by
  cases u <;> simp [wireAt, pairAt, add_sub_right_comm]

theorem wireAt_injective {ℓ : ℕ} (τ : ℕ) : Function.Injective (wireAt τ : Place ℓ × P → _) := fun _ _ h =>
  Prod.ext (sub_left_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem Pipelined.gateAt_box (h : Pipelined Φ seat box) (τ : ℕ) (i : Fin Φ.length) :
    gateAt seat (τ, box i) = Φ[i.val].map (pairAt (8 * (i.val : Place Φ.length) - 8 * (τ : Place Φ.length))) := by
  rw [gateAt, h.gate]
  simp only [KeyedGate.map, wireAt_pairAt]

/-! ## Sorting the gates -/

theorem apart_of_same_round (round : a.1 = a'.1) (ne : a ≠ a') : Apart (gateAt seat a) (gateAt seat a') := by
  simp only [Apart, gateAt, uses_map, ← round]
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨s', hs', rfl⟩, eq⟩
  obtain rfl := seat.injective (wireAt_injective _ eq)
  exact ne (Prod.ext round ((uses_boxGate.1 hs).1.symm.trans (uses_boxGate.1 hs').1))

/-- Only the `i`th gate of the pipeline touches the places that it occupies. -/
theorem Pipelined.delay_eq (h : Pipelined Φ seat box) {x : Fin b} {z : Place Φ.length × P}
    (uses : Uses ((boxGate x).map seat) z) {i : ℕ} (hi : i < Φ.length) (occupied : Occupied i z.1) : delay box x = i := by
  by_cases hx : ∃ j, box j = x
  · obtain ⟨j, rfl⟩ := hx
    obtain ⟨u, -, rfl⟩ := uses_map.1 (h.gate j ▸ uses)
    have own := occupied_pairAt j.2 u
    rw [delay_box h.injective]
    unfold Occupied at own occupied
    omega
  · obtain ⟨p, free, place⟩ := h.padding x hx
    obtain ⟨⟨y, j⟩, hs, rfl⟩ := uses_map.1 uses
    obtain ⟨rfl, hj⟩ := uses_boxGate.1 hs
    exact (free i hi (place j hj ▸ occupied)).elim

/-- A gate that overtakes an earlier execution acts on other wires. -/
theorem Pipelined.apart_of_start_lt (h : Pipelined Φ seat box) (round : a.1 ≤ a'.1) (lt : start box a' < start box a) :
    Apart (gateAt seat a) (gateAt seat a') := by
  obtain ⟨τ, x⟩ := a
  obtain ⟨τ', x'⟩ := a'
  simp only [start] at round lt
  obtain ⟨i, rfl⟩ : ∃ i, box i = x' := by_contra fun hx => by rw [delay_padding hx] at lt; omega
  rw [delay_box h.injective] at lt
  -- In the round `τ`, the registers of the earlier execution are at station `j`.
  obtain ⟨j, hj⟩ : ∃ j, j + τ' = i + τ := ⟨i + τ - τ', by omega⟩
  have same : 8 * (i.val : Place Φ.length) - 8 * τ' = 8 * j - 8 * τ := by
    have := congrArg (Nat.cast : ℕ → Place Φ.length) hj
    rw [Nat.cast_add, Nat.cast_add] at this
    linear_combination (-8) * this
  intro w hw hw'
  rw [h.gateAt_box, same] at hw'
  obtain ⟨z, hz, rfl⟩ := uses_map.1 hw
  obtain ⟨u, -, hu⟩ := uses_map.1 hw'
  obtain rfl := wireAt_injective τ ((wireAt_pairAt ..).trans hu)
  have := h.delay_eq hz (i := j) (by omega) (occupied_pairAt (by omega) u)
  dsimp only at this
  omega

/-- **Lemma 9.4.** Listing the gates by the start of their executions does not change the cipher. -/
theorem Pipelined.run_byRound (h : Pipelined Φ seat box) {T R : ℕ} (time : T + Φ.length ≤ R) :
    run ((byRound b R).map (gateAt seat)) = run ((byStart box T R).map (gateAt seat)) :=
  run_eq_of_perm _
    (fun _ _ first later => later.elim (h.apart_of_start_lt first.1) fun second =>
      apart_of_same_round (first.1.antisymm second.1) first.2)
    (r := NoLater) (r' := fun a a' => start box a < start box a' ∨ NoLater a a')
    (byRound_perm_byStart h.injective time) (byRound_sorted b R) (byStart_sorted h.injective T R)

/-! ## Reading off the network -/

/-- The steps that start in the round `τ`: the padding gates, and the round function on the pair that enters the pipeline. -/
def stepsAt (seat : Fin b × Fin 4 ≃ Place Φ.length × P) (box : Fin Φ.length → Fin b) (τ : ℕ) :
    List (Step (8 * Φ.length + 1) P) :=
  (paddingBoxes box).map (fun x => .padding (gateAt seat (τ, x)).fst.1 ((gateAt seat (τ, x)).map Prod.snd)) ++
    [.scramble (-(8 * τ))]

theorem Pipelined.network_stepsAt (h : Pipelined Φ seat box) (τ : ℕ) :
    network Φ (stepsAt seat box τ) = (startingAt box τ).map (gateAt seat) := by
  rw [network, stepsAt, startingAt, List.flatMap_append, List.map_append, List.flatMap_singleton, List.map_map, List.map_map]
  congr 1
  · rw [List.flatMap_map, List.map_eq_flatMap]
    refine List.flatMap_congr fun x hx => ?_
    obtain ⟨p, -, place⟩ := h.padding x (mem_paddingBoxes.1 hx)
    simp [Step.circuit, gateAt, KeyedGate.map, boxGate, wireAt, place]
  · have pair (i : ℕ) : 8 * (i : Place Φ.length) - 8 * (τ + i : ℕ) = -(8 * τ) := by rw [Nat.cast_add]; ring
    change Φ.map (KeyedGate.map (pairAt _)) = _
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_map, Function.comp, h.gateAt_box, List.getElem_finRange, Fin.cast_mk, pair]

/-- Since 8 is coprime to the number of places, in that many rounds every register enters the pipeline. -/
theorem isLaps_stepsAt (n : ℕ) : IsLaps n ((List.range (n * (8 * Φ.length + 1))).flatMap (stepsAt seat box)) := by
  induction n with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨laps, eq, length, full⟩ := ih
    refine ⟨laps ++ [((List.range (8 * Φ.length + 1)).map (n * (8 * Φ.length + 1) + ·)).flatMap (stepsAt seat box)], ?_,
      by simp [length], List.forall_mem_append.2 ⟨full, List.forall_mem_singleton.2 fun r => ?_⟩⟩
    · rw [Nat.succ_mul n, List.range_add, List.flatMap_append, eq, List.flatten_append, List.flatten_singleton]
    · refine List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 (ZMod.val_lt ((Φ.length : Place Φ.length) * r))),
        List.mem_append_right _ (List.mem_singleton.2 (congrArg Step.scramble ?_))⟩
      have cycle := ZMod.natCast_self (8 * Φ.length + 1)
      rw [Nat.cast_add, Nat.cast_mul, cycle, ZMod.natCast_zmod_val]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at cycle
      linear_combination r * cycle

theorem rounds_conveyor (R : ℕ) : rounds (conveyor seat) R = relabel seat.symm ((byRound b R).map (gateAt seat)) := by
  simp only [rounds, relabel, byRound, SProd.sprod, List.product, layer, List.map_flatMap, List.map_map]
  exact List.flatMap_congr fun τ _ => List.map_congr_left fun x _ => by
    simp only [Function.comp, gateAt, KeyedGate.map, conveyor_pow_symm]

/-- The rounds of a pipelined layout run `n` laps of the Feistel network, with other gates before and after. -/
theorem Pipelined.runs_network (h : Pipelined Φ seat box) {n R : ℕ} (time : n * (8 * Φ.length + 1) + Φ.length ≤ R) :
    ∃ (before after : KeyedCircuit (Fin b × Fin 4)) (steps : List (Step (8 * Φ.length + 1) P)),
      IsLaps n steps ∧ before.length + (network Φ steps).length + after.length = R * b ∧
      run (rounds (conveyor seat) R) = run after * run (relabel seat.symm (network Φ steps)) * run before := by
  generalize hT : n * (8 * Φ.length + 1) = T at time
  have middle : network Φ ((List.range T).flatMap (stepsAt seat box)) =
      ((List.range T).flatMap (startingAt box)).map (gateAt seat) := by
    rw [network, List.flatMap_assoc, List.map_flatMap]
    exact List.flatMap_congr fun τ _ => h.network_stepsAt τ
  refine ⟨relabel seat.symm (((byRound b R).filter (start box · < 0)).map (gateAt seat)),
    relabel seat.symm (((byRound b R).filter (T ≤ start box ·)).map (gateAt seat)),
    (List.range T).flatMap (stepsAt seat box), hT ▸ isLaps_stepsAt n, ?_, ?_⟩
  · rw [← length_byRound b R, (byRound_perm_byStart h.injective time).length_eq]
    simp only [middle, byStart, length_relabel, List.length_map, List.length_append]
  · have renamed (c : KeyedCircuit (Place Φ.length × P)) : run (relabel seat.symm c) = _ :=
      run_relabel seat.symm.toEmbedding c
    simp only [rounds_conveyor, renamed, h.run_byRound time, middle, byStart, List.map_append, run_append, mul_map,
      mul_assoc]

end SpnFromLpn.Belt
