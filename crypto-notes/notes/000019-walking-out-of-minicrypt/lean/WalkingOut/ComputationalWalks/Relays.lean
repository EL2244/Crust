import WalkingOut.ComputationalWalks.OneEntry

/-!
# In a computational walk, a relay looks like a stop

These are conditions (ii) and (iii) of signed cancellation. Fix all the coins of a run except those behind the entry
`u*` of round `i` and the request of round `i + 1`. What is left is the situation of `OneEntry`, unless round `i` has no
correct move.
-/

noncomputable section
namespace WalkingOut.WalkMaps
open Complexity Cryptography Function
variable {a s c m D T₀ P Z S S' : ℕ} {O : GateSet} {η : ℝ}

/-! ## Drawing these coins again -/

section
variable (W : WalkMaps a s c) (i : Fin m) (u : Fin (D + 1)) (b : Fin (m + 1) → ListCoins a c D)

/-- Bob's coins, with the string `r` for entry `u` of round `i` and the coins `next` for round `i + 1`. -/
def redraw : Str c × ListCoins a c D → Fin (m + 1) → ListCoins a c D :=
  fun (r, next) t v => if t = i.succ then next v else ((b t v).1, if t = i.castSucc ∧ v = u then r else (b t v).2)

theorem isPart_redraw :
    IsPart (fun b : Fin (m + 1) → ListCoins a c D => ((b i.castSucc u).2, b i.succ)) (redraw i u) where
  get_set _ _ := by simp [redraw, Fin.castSucc_lt_succ.ne, Prod.ext_iff, funext_iff]
  set_get _ := funext₂ fun t v => by simp only [redraw]; split_ifs <;> simp_all
  set_set _ _ _ := funext₂ fun t v => by simp only [redraw]; split_ifs <;> rfl

theorem redraw_succ (x : Str c × ListCoins a c D) : redraw i u b x i.succ = x.2 := funext fun _ => ite_eq_left rfl

/-- His moves in round `i` are unchanged, and so is `u*`. -/
theorem chosen_redraw (t : ℕ) (x : Str c × ListCoins a c D) :
    W.chosen t (redraw i u b x i.castSucc) = W.chosen t (b i.castSucc) :=
  W.chosen_congr t fun _ => by simp [redraw, Fin.castSucc_lt_succ.ne]

/-- The transcript `τ`, with `y` and `e` as entry `u` of round `i`, and with `next` as round `i + 1`. -/
def plant (τ : Transcript (m + 1) Unit (Entries s D) (Entries s D)) :
    (Str s × Str s) × Entries s D × Entries s D → Transcript (m + 1) Unit (Entries s D) (Entries s D) :=
  fun ((y, e), next) => ((), fun t => if t = i.succ then next else
    (fun v => if t = i.castSucc ∧ v = u then y else (τ.2 t).1 v,
      fun v => if t = i.castSucc ∧ v = u then e else (τ.2 t).2 v))

/-- Building it takes no gates. -/
theorem isProj_plant (τ : Transcript (m + 1) Unit (Entries s D) (Entries s D)) : IsProj (plant i u τ) :=
  (IsProj.const ()).prodMk <| .pi fun _ => .ite _ IsProj.id.snd <|
    (IsProj.pi fun _ => .ite _ IsProj.id.fst.fst (.const _)).prodMk (.pi fun _ => .ite _ IsProj.id.fst.snd (.const _))

variable (bit : Bool) (coins : Fin (m + 1) → Fin (D + 1) → Str c) (r r' : Str c) (next : ListCoins a c D)

/-- The new coins change the transcript only in those places. -/
theorem stopBut_redraw (request : Entries s D) :
    let walk := W.recipe m D T₀
    let y := W.moved (clock T₀ i) (m + 1 - i) (b i.castSucc u).1 r
    walk.stopBut bit i (updateEntry coins i.castSucc u r', redraw i u b (r, next)) request =
      plant i u (walk.transcript bit coins (walk.stopAt i b))
        ((y, W.respond (m + 1) bit (clock T₀ i) r' y), request, walk.answer bit coins i.succ request) := by
  refine congrArg ((), ·) (funext fun t => ?_)
  by_cases later : t = i.succ
  · simp [later, recipe, updateEntry, Fin.castSucc_lt_succ.ne']
  rw [ite_eq_right later, update_of_ne later]
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> by_cases here : t = i.castSucc ∧ v = u <;>
    simp [Recipe.transcript, Recipe.stopAt, recipe, results, redraw, updateEntry, ite_apply, later, here,
      Fin.castSucc_lt_succ.ne]

/-- If `u` is `u*`, then Bob relays Alice's new answer. -/
theorem relay_redraw (chosen : W.chosen (m + 1 - i) (b i.castSucc) = u) :
    let walk := W.recipe m D T₀
    let y := W.moved (clock T₀ i) (m + 1 - i) (b i.castSucc u).1 r
    walk.relay (redraw i u b (r, next)) i.succ
        (walk.reply bit (updateEntry coins i.castSucc u r', redraw i u b (r, next)) i.castSucc) =
      W.steps (clock T₀ i + 1) (W.respond (m + 1) bit (clock T₀ i) r' y) next := by
  have previous : before i.succ = i.castSucc := rfl
  simp only [recipe, Recipe.reply, previous, Fin.val_castSucc, chosen_redraw, chosen, redraw_succ]
  simp [results, redraw, Fin.castSucc_lt_succ.ne]

end

/-! ## The two conditions -/

/-- The exchange at the entry `u*` of round `i`, if the move there is correct. -/
abbrev exchangeAt (W : WalkMaps a s c) (D T₀ : ℕ) (bit : Bool) (i : Fin m) :
    (Str s → ListCoins a c D → Entries s D) → Law ((Str s × Str s) × Entries s D) :=
  W.exchange D (clock T₀ i) (m + 1 - i - 1) (W.respond (m + 1) bit (clock T₀ i))

namespace Suits
variable {W : WalkMaps a s c} (h : W.Suits O m D T₀ P Z S' η)
include h

/-- To compare `Relay_(i+1)` with a list at height `t` in round `i + 1`, it is enough to follow the entry `u*` of round
`i`. The reduction has to compute Alice's answers in round `i + 1`. -/
theorem relay_looks_like (bit : Bool) (i : Fin m) (t : ℕ) {ε : ℝ}
    (one_entry : W.exchangeAt D T₀ bit i (W.steps (clock T₀ i + 1)) ≈[O; S + (D + 1) * Z, ε]
      W.exchangeAt D T₀ bit i fun _ => W.results (clock T₀ i + 2) t) :
    (W.recipe m D T₀).behavior.relay (i + 1) bit ≈[O; S, ε + η]
      law fun ω => (W.recipe m D T₀).stopBut bit i ω (W.results (clock T₀ i + 2) t (ω.2 i.succ)) := by
  have part := isPart_at
    (fun u : Fin (D + 1) => isPart_prod (isPart_entry (A := Str c) i.castSucc u) (isPart_redraw i u))
    (fun ω => W.chosen (m + 1 - i) (ω.2 i.castSucc)) fun u ω x => W.chosen_redraw i u ω.2 _ x.2
  rw [Recipe.relay_eq]
  refine indist_of_part_unless part one_entry.nonneg
    (h.rarely_misses (t := m + 1 - i) (by omega) (by omega) i.castSucc) fun (coins, b) hit => ?_
  -- The reduction answers the request, and plants everything in the transcript that the fixed coins give.
  let walk := W.recipe m D T₀
  let complete (x : (Str s × Str s) × Entries s D) :=
    plant i (W.chosen (m + 1 - i) (b i.castSucc)) (walk.transcript bit coins (walk.stopAt i b))
      (x.1, x.2, walk.answer bit coins i.succ x.2)
  have size : HasCircWith O complete (0 + (0 + (D + 1) * Z)) :=
    (IsProj.id.fst.with.prodMk <| IsProj.id.snd.with.prodMk <|
      (h.sized.answer bit i.succ).comp_proj ((IsProj.const coins).prodMk IsProj.id.snd)).proj_comp (isProj_plant _ _ _)
  refine indist_congr (indist_map (S := S) one_entry size (by omega)) (fun (r', r, next) => ?_) fun (r', r, next) => ?_
  all_goals simp only [stopBut_redraw, relay_redraw, redraw_succ, W.moved_chosen hit, complete, walk]

variable (room : S + (D + 1) * Z + (D + 1) * Z ≤ S')
include room

/-- (ii) If `a = 1`, the answer at `u*` is a string one step lower, so a relay looks like a live request. -/
theorem relay_sinks (i : Fin m) : (W.recipe m D T₀).behavior.relay (i + 1) true ≈[O; S, (D + 4) * η]
    (W.recipe m D T₀).behavior.stop (i + 1) true := by
  have one_entry := h.relay_remasked (t := m + 1 - i - 1) clock_pos (clock_succ_lt i) (by omega) (by omega) room
  rw [Recipe.stop_below]
  exact (h.relay_looks_like true i _ one_entry).mono le_rfl (by push_cast; linarith)

/-- (iii) If `a = 0`, that answer is a fresh string at the top, so a relay looks like a null request. -/
theorem relay_rises (i : Fin m) : (W.recipe m D T₀).behavior.relay (i + 1) false ≈[O; S, (D + 2) * η]
    (W.recipe m D T₀).behavior.stop i false := by
  have one_entry := h.relay_fresh (m + 1 - i - 1) (clock_succ_lt i) m.succ_pos le_rfl room
  rw [Recipe.stop_above]
  exact (h.relay_looks_like false i _ one_entry).mono le_rfl (by push_cast; linarith)

end Suits
end WalkingOut.WalkMaps
