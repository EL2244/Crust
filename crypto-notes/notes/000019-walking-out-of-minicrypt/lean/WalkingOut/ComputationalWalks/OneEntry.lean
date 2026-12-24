import WalkingOut.ComputationalWalks.Circuits

/-!
# Following one entry of a list

The properties (Re-randomization), (Step) and (Top) are used only here. Each lemma is about one string `y` that Bob
sends, Alice's answer `e` to it, and perhaps the list that Bob sends next. His coins for `y` are `r`, and hers are `r'`.
-/

noncomputable section
namespace WalkingOut.WalkMaps
open Complexity Cryptography
variable {a s c m D T₀ P Z S S' j t : ℕ} {W : WalkMaps a s c} {O : GateSet} {η : ℝ}

/-- The string `y` of height `t`, Alice's answer `e`, and Bob's next request, which he makes from `e` and his coins. -/
def exchange (W : WalkMaps a s c) (D j t : ℕ) (answer : Str c → Str s → Str s)
    (request : Str s → ListCoins a c D → Entries s D) : Law ((Str s × Str s) × Entries s D) :=
  law fun ((r', r, next) : Str c × Str c × ListCoins a c D) =>
    let y := W.fresh j t r
    ((y, answer r' y), request (answer r' y) next)

namespace Suits
variable (h : W.Suits O m D T₀ P Z S' η)
include h

theorem nonneg : 0 ≤ η := (Law.pr_nonneg _ _).trans h.ends.1

/-- (Re-randomization) Alice's masked copy of `y` looks like a fresh string of the same height. -/
theorem remask (j_pos : 1 ≤ j) (early : j < T₀ + 2 * (m + 1)) (below_top : t ≤ m + 1) :
    (law fun ((r', r) : Str c × Str c) => (W.fresh j t r, W.remask j (W.fresh j t r, r'))) ≈[O; S', η]
      law fun ((r', r) : Str c × Str c) => (W.fresh j t r, W.fresh (j + 1) t r') := by
  have forget_move : (law fun x : Str a × Str c × Str c => x.2.swap) = unif _ :=
    (law_snd _).trans (law_bijective Prod.swap_bijective)
  simp only [← law_comp forget_move]
  exact h.hides.remask j t j_pos early below_top

/-- (Step), once for each entry. A list of steps from a fresh string `e` looks like a list that Bob sampled himself. -/
theorem steps (j_pos : 1 ≤ j) (early : j < T₀ + 2 * (m + 1)) (above_bottom : 1 ≤ t) (below_top : t ≤ m + 1)
    (room : S + (D + 1) * Z ≤ S') :
    (law fun ((r, next) : Str c × ListCoins a c D) => (W.fresh j t r, W.steps j (W.fresh j t r) next))
      ≈[O; S, (D + 1 : ℕ) * η]
      law fun ((r, next) : Str c × ListCoins a c D) => (W.fresh j t r, W.results (j + 1) t next) :=
  indist_given (z := W.fresh j t) (f := fun _ (x : Str a × Str c) e => W.step j (e, x.2))
    (g := fun _ x _ => W.moved (j + 1) t x.1 x.2) (fun _ _ => (h.sized.step j j_pos early).comp_proj (by fun_prop))
    (fun _ _ => (IsProj.const _).with) fun _ => by
      convert (h.hides.step j t j_pos early above_bottom below_top).mono room le_rfl using 1 <;> exact law_left_comm _

/-- If Alice answers with a fresh string of height `t`, then relaying it looks like sending a list at height `t`. -/
theorem relay_fresh (t₀ : ℕ) (early : j + 1 < T₀ + 2 * (m + 1)) (above_bottom : 1 ≤ t) (below_top : t ≤ m + 1)
    (room : S + (D + 1) * Z ≤ S') :
    W.exchange D j t₀ (fun r' _ => W.fresh (j + 1) t r') (W.steps (j + 1)) ≈[O; S, (D + 1 : ℕ) * η]
      W.exchange D j t₀ (fun r' _ => W.fresh (j + 1) t r') fun _ => W.results (j + 2) t := by
  -- Fix `y`.
  refine indist_of_part (get := fun x => (x.1, x.2.2)) (set := fun x p => (p.1, x.2.1, p.2)) {} fun (_, r, _) => ?_
  have wiring : IsProj fun x : Str s × Entries s D => ((W.fresh j t₀ r, x.1), x.2) := by fun_prop
  exact (h.steps j.succ_pos early above_bottom below_top room).map_proj wiring

/-- The same holds if she masks `y` again. Replace her answer by a fresh string, replace the steps, and undo the first
change. -/
theorem relay_remasked (j_pos : 1 ≤ j) (early : j + 1 < T₀ + 2 * (m + 1)) (above_bottom : 1 ≤ t) (below_top : t ≤ m + 1)
    (room : S + (D + 1) * Z ≤ S') :
    W.exchange D j t (fun r' y => W.remask j (y, r')) (W.steps (j + 1)) ≈[O; S, η + (D + 1 : ℕ) * η + η]
      W.exchange D j t (fun r' y => W.remask j (y, r')) fun _ => W.results (j + 2) t := by
  have replace_answer {request : Str s → ListCoins a c D → Entries s D}
      (size : ∀ next, HasCircWith O (request · next) ((D + 1) * Z)) :
      W.exchange D j t (fun r' y => W.remask j (y, r')) request ≈[O; S, η]
        W.exchange D j t (fun r' _ => W.fresh (j + 1) t r') request := by
    -- Fix Bob's coins for the request.
    refine indist_of_part (get := fun x => (x.1, x.2.1)) (set := fun x p => (p.1, p.2, x.2.2)) {} fun (_, _, next) => ?_
    have size : HasCircWith O (fun x : Str s × Str s => (x, request x.2 next)) (0 + (D + 1) * Z) :=
      IsProj.id.with.prodMk ((size next).comp_proj IsProj.id.snd)
    exact (h.remask j_pos (by omega) below_top).map_with size (by omega)
  have replace := replace_answer (request := W.steps (j + 1))
    fun next => (h.sized.steps j.succ_pos early).comp_proj (IsProj.id.prodMk (.const next))
  have undo := (replace_answer (request := fun _ => W.results (j + 2) t) fun _ => (IsProj.const _).with).symm
  exact (replace.trans (h.relay_fresh t early above_bottom below_top room)).trans undo

/-- At the top, one entry and its answer hide Alice's bit: by (Top), (Re-randomization), and (Top) again. -/
theorem top_entry (j_pos : 1 ≤ j) (early : j < T₀ + 2 * (m + 1)) (room : S + Z ≤ S') :
    let entry (bit : Bool) := fun ((r', move, r) : Str c × Str a × Str c) =>
      (W.moved j (m + 1) move r, W.respond (m + 1) bit j r' (W.moved j (m + 1) move r))
    law (entry true) ≈[O; S, η + η + η] law (entry false) := by
  intro entry
  let unmoved (bit : Bool) := fun ((r', r) : Str c × Str c) =>
    (W.fresh j (m + 1) r, W.respond (m + 1) bit j r' (W.fresh j (m + 1) r))
  have top : (law fun x : Str a × Str c => W.moved j (m + 1) x.1 x.2) ≈[O; S', η] law (W.fresh j (m + 1)) := by
    have forget : (law fun x : Str a × Str c × Str c => (x.1, x.2.1)) = unif _ :=
      law_pair_unif (Y := fun _ => Prod.fst) law_id fun _ => (law_fst fun r => r).trans law_id
    rw [← law_snd (Ξ := Str a) (W.fresh j (m + 1))]
    simp only [← law_comp forget]
    exact h.hides.top j j_pos early.le
  have forget_move (bit : Bool) : law (entry bit) ≈[O; S, η] law (unmoved bit) := by
    rw [law_prod, law_prod (unmoved bit)]
    refine .bind _ fun r' => ?_
    have answering := (h.sized.respond bit j_pos early).comp_proj ((IsProj.const r').prodMk .id)
    exact top.map_with ((IsProj.id.with (s := 0)).prodMk answering) (by omega)
  exact ((forget_move true).trans ((h.remask j_pos early le_rfl).mono (by omega) le_rfl)).trans (forget_move false).symm

/-- End accepts Alice's masked copy of a string at the bottom: by (Re-randomization) and (End test). -/
theorem bottom_entry (room : Z ≤ S') : ((unif (Str c × Str c)).pr fun (r', r) =>
    W.atBottom (W.remask (clock T₀ m) (W.fresh (clock T₀ m) 0 r, r')) ≠ 1) ≤ 2 * η := by
  have gap := h.remask (t := 0) clock_pos (clock_lt (.last m)) (Nat.zero_le _) (fun x => W.atBottom x.2)
    ((h.sized.atBottom.comp_proj IsProj.id.snd).mono room)
  have ends : ((unif (Str c × Str c)).pr fun x => W.atBottom (W.fresh (clock T₀ m + 1) 0 x.1) ≠ 1) ≤ η :=
    (pr_unif_fst fun r => W.atBottom (W.fresh (clock T₀ m + 1) 0 r) ≠ 1).trans_le h.ends.1
  simp only [ne_eq, Law.pr_not, pr_law, Fin.val_last] at gap ends ⊢
  linarith [(abs_le.1 gap).1]

end Suits
end WalkingOut.WalkMaps
