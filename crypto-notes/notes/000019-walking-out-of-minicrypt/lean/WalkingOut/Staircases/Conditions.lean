import WalkingOut.Runs.Hybrids
import WalkingOut.Staircases.Routes

/-!
# What holds on a staircase without any assumption

Conditions (i) and (ii) of signed cancellation: Read is reliable, and if `a = 1` a relay leaves no trace.
-/

noncomputable section
namespace WalkingOut.Staircase
open Function
open scoped RightActions
variable {G X : Type} [Group G] {D m : ℕ} (W : Staircase G X D (m + 1))

/-- The fresh point behind one of Alice's answers is a part of her coins. -/
theorem isPart_fresh (j : Fin (m + 1)) (u : Fin D) :
    IsPart (fun coins : W.AliceCoins => (coins j u).2) fun coins g => updateEntry coins j u ((coins j u).1, g) :=
  isPart_comp (isPart_entry j u) (get' := Prod.snd) (set' := fun c g => (c.1, g)) {}

variable [Finite G] [MulAction Gᵐᵒᵖ X]

/-- (i) If `a = 1`, Read tests the end of a route whose last mask is Alice's, so it is always right. -/
theorem read_reaches_bottom (valid : W.Valid) : W.recipe.behavior.misread true = 0 := by
  rw [Recipe.misread_eq]
  refine Law.pr_eq_zero _ fun (coins, g₀, f, _) => not_not.2 ?_
  let h := (coins (.last m) (W.index g₀ (W.earlier f m))).1
  have bottom := valid.reachesBottom g₀ (update f (.last m) h)
  rwa [show W.route g₀ _ (m + 1) _ = _ from W.route_update_succ g₀ f (.last m) h, mul_assoc (W.route ..),
    op_smul_mul, op_smul_mul] at bottom

/-- (i) If `a = 0`, Read tests a uniform point of the orbit. -/
theorem read_tests_uniform_point : W.recipe.behavior.misread false = W.δ := by
  have uniform_point : law (W.recipe.reading false) = law fun g : G => W.Z (W.x <• g) := by
    -- Fix Bob's coins. He multiplies one of Alice's fresh group elements by his last correction.
    refine (law_prod' _).trans ((Law.bind_congr _ fun (g₀, f, _) => ?_).trans (Law.bind_const _ _))
    rw [← law_comp (law_mul_right (W.correction g₀ (W.earlier f m))) fun g => W.Z (W.x <• g),
      ← law_comp (W.isPart_fresh (.last m) (W.index g₀ (W.earlier f m))).law_get]
    exact law_congr fun coins => congrArg W.Z (op_smul_op_smul ..)
  simp only [Recipe.misread_eq, Bool.ne_false_iff]
  exact congrArg (·.pr (· = true)) uniform_point

/-- (i) So Read errs only if `a = 0`, and then with probability `δ`. -/
theorem read_is_reliable (valid : W.Valid) :
    W.recipe.behavior.misread true + W.recipe.behavior.misread false = W.δ := by
  rw [W.read_reaches_bottom valid, W.read_tests_uniform_point, zero_add]

/-- (ii) If `a = 1`, a relay leaves no trace. It sends the next point of the route with `h f_i` in place of `f_i`, where
`h` is Alice's mask, and this product is as uniform as `f_i`. -/
theorem relay_is_stop (i : Fin m) : W.recipe.behavior.relay (i + 1) true = W.recipe.behavior.stop (i + 1) true := by
  rw [Recipe.relay_eq, Recipe.stop_below]
  -- Fix all the coins but `f_i`.
  refine (isPart_update (K := fun _ => W.H) i.castSucc).fst.snd.snd.law_congr fun (coins, g₀, f, fresh) => ?_
  let h := (coins i.castSucc (W.index g₀ (W.earlier f i))).1
  refine (law_congr fun v => ?_).trans (law_comp (law_mul_left h) _)
  simp only [stopBut_update, relay_update, stair_update]
  congr 1
  simp only [Recipe.reply, recipe, respond, ite_true, op_smul_op_smul, Subgroup.coe_mul, mul_assoc, h]

end WalkingOut.Staircase
