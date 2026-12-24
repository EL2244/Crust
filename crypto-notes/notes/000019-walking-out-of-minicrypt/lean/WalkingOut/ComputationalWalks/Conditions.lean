import WalkingOut.ComputationalWalks.Relays

/-!
# A computational walk meets the four conditions, up to small errors

Conditions (ii) and (iii) are in `Relays`. Here are the two that concern the bottom and the top.
-/

noncomputable section
namespace WalkingOut.WalkMaps.Suits
open Complexity Cryptography
variable {a s c m D T₀ P Z S S' : ℕ} {W : WalkMaps a s c} {O : GateSet} {η : ℝ} (h : W.Suits O m D T₀ P Z S' η)
include h

/-- (i) If `a = 1`, Read tests a masked copy of a string at the bottom, unless the last round has no correct move. -/
theorem read_one (room : Z ≤ S') : (W.recipe m D T₀).behavior.misread true ≤ 2 * η + η := by
  -- Fix all the coins except Alice's and Bob's for the entry `u*` of the last round. Bob's move there stays fixed.
  have same_index (u) (b : Fin (m + 1) → ListCoins a c D) (r : Str c) :
      W.chosen 1 (updateEntry b (.last m) u ((b (.last m) u).1, r) (.last m)) = W.chosen 1 (b (.last m)) :=
    W.chosen_congr 1 fun v => by by_cases here : v = u <;> simp [updateEntry, here]
  have part := isPart_at (fun u : Fin (D + 1) => isPart_prod (isPart_entry (A := Str c) (Fin.last m) u)
      (isPart_comp (isPart_entry (Fin.last m) u) (get' := Prod.snd) (set' := fun (x : Str a × Str c) r => (x.1, r)) {}))
    (fun ω => W.chosen 1 (ω.2 (.last m))) fun u ω x => same_index u ω.2 x.2
  rw [Recipe.misread_eq, ← pr_unif_comp part.law_set, pr_unif_prod]
  refine (Law.ex_le_add_pr _ (by linarith [h.nonneg]) (fun _ => Law.pr_le_one _ _) fun (coins, b) hit => ?_).trans
    (add_le_add le_rfl (h.rarely_misses le_rfl m.succ_pos (.last m)))
  refine (Law.pr_mono _ fun (r', r) => ?_).trans (h.bottom_entry room)
  simp [Recipe.reading, Recipe.reply, recipe, same_index, respond, results, W.moved_chosen hit]

/-- (i) If `a = 0`, Read tests a fresh string from the top. -/
theorem read_zero : (W.recipe m D T₀).behavior.misread false ≤ η := by
  -- Fix all the coins except Alice's for the entry `u*` of the last round.
  have part := isPart_at (fun u : Fin (D + 1) => (isPart_entry (A := Str c) (Fin.last m) u).fst)
    (fun ω : _ × (Fin (m + 1) → ListCoins a c D) => W.chosen 1 (ω.2 (.last m))) fun _ _ _ => rfl
  have last_clock : clock T₀ m + 1 = T₀ + 2 * (m + 1) := rfl
  rw [Recipe.misread_eq]
  refine part.pr_le fun ω => (Law.pr_mono _ fun r => ?_).trans h.ends.2
  simp [Recipe.reading, Recipe.reply, recipe, respond, last_clock]

/-- (iv) In `Stop_0` all requests are null, and the entries are independent. -/
theorem top_hides_the_bit (room : S + Z ≤ S') : (W.recipe m D T₀).behavior.stop 0 true
    ≈[O; S, (m + 1 : ℕ) * ((D + 1 : ℕ) * (η + η + η))] (W.recipe m D T₀).behavior.stop 0 false := by
  have null (b) : (W.recipe m D T₀).stopAt 0 b = (W.recipe m D T₀).top b := funext fun j => by
    cases j using Fin.cases <;> simp [Recipe.stopAt, recipe]
  let entry (bit : Bool) (j : ℕ) (r' : Str c) : Str a × Str c → Str s × Str s := fun (move, r) =>
    (W.moved j (m + 1) move r, W.respond (m + 1) bit j r' (W.moved j (m + 1) move r))
  let round (bit : Bool) (i : Fin (m + 1)) (alice : Fin (D + 1) → Str c) (bob : ListCoins a c D) (u : Fin (D + 1)) :=
    entry bit (clock T₀ i) (alice u) (bob u)
  have all := indist_independent (f := round true) (g := round false) fun i =>
    indist_independent (f := fun _ => entry true (clock T₀ i)) (g := fun _ => entry false (clock T₀ i)) fun _ =>
      h.top_entry clock_pos (clock_lt i) room
  simp only [Recipe.stop_eq, null]
  exact all.map_proj (f := fun x => ((), fun i => (fun u => (x i u).1, fun u => (x i u).2))) (by fun_prop)

/-- **The conditions of signed cancellation hold up to multiples of `η`.** -/
theorem cancels (room : S + (D + 1) * Z + (D + 1) * Z ≤ S') : (W.recipe m D T₀).behavior.Cancels O m S (4 * η)
    ((m + 1 : ℕ) * ((D + 1 : ℕ) * (η + η + η))) ((D + 2) * η) ((D + 4) * η) :=
  have one_entry : Z ≤ (D + 1) * Z := Nat.le_mul_of_pos_left _ D.succ_pos
  { reads := Recipe.readPlaysStop _
    reliable := by linarith [h.read_one (by omega), h.read_zero]
    sinks := h.relay_sinks room
    rises := h.relay_rises room
    top := h.top_hides_the_bit (by omega) }

end WalkingOut.WalkMaps.Suits
