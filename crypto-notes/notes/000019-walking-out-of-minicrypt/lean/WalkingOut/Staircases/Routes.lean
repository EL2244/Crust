import WalkingOut.Staircases.Recipe

/-!
# Changing one mask of a route

The proof of Theorem 9.3 rests on one observation: Bob's mask `f_i` is used for nothing before the step from `g_i` to
`g_(i+1)`. So Alice's mask can take its place, or be multiplied into it. This file says what happens to a run when `f_i`
is replaced by another mask `v`.
-/

noncomputable section
namespace WalkingOut.Staircase
open Function
open scoped RightActions
variable {G X : Type} [Group G] {D L m j : ℕ}

/-! ## The route -/

section
variable (W : Staircase G X D L) (g₀ : G) (f : Fin L → W.H) (i : Fin L) (v : W.H)

theorem earlier_succ (lt : j < L) : W.earlier f (j + 1) = W.earlier f j ++ [(f ⟨j, lt⟩ : G)] := by
  simp [earlier, List.take_add_one, lt]

/-- The rule does not see `f_i` before step `i` is over. -/
theorem earlier_update (le : j ≤ i) : W.earlier (update f i v) j = W.earlier f j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < L := by omega
    rw [W.earlier_succ _ lt, W.earlier_succ _ lt, ih (by omega), update_of_ne (Fin.ne_of_lt le)]

/-- The route up to `g_i` does not depend on `f_i`. -/
theorem route_update (le : j ≤ i) (h : j ≤ L) : W.route g₀ (update f i v) j h = W.route g₀ f j h := by
  induction j with
  | zero => rfl
  | succ j ih => rw [route, route, ih (by omega), W.earlier_update f i v (by omega), update_of_ne (Fin.ne_of_lt le)]

/-- The next element of the route becomes `g_i m_(u_i) v w_i`. -/
theorem route_update_succ : W.route g₀ (update f i v) (i + 1) i.isLt =
    W.route g₀ f i i.isLt.le * W.move (W.index g₀ (W.earlier f i)) * v * W.correction g₀ (W.earlier f i) := by
  rw [route, W.route_update g₀ f i v le_rfl, W.earlier_update f i v le_rfl, Fin.eta, update_self]

end

/-! ## The walk as a recipe

From here on the staircase has `L = m + 1` steps. -/

variable [MulAction Gᵐᵒᵖ X] (W : Staircase G X D (m + 1))

/-- Alice's answer `u` to the request `y`, given her mask and her fresh point for it. -/
def respond (a : Bool) (u : Fin D) (coins : W.H × G) (y : X) : X :=
  if a then y <• (W.move u * coins.1) else W.x <• coins.2

/-- Bob's coins besides his plan: `g₀`, the masks `f_j`, and the fresh points. -/
abbrev RouteCoins : Type := G × (Fin (m + 1) → W.H) × (Fin (m + 1) → G)

/-- The ingredients of `W.conversation`. -/
def recipe : Recipe m W.AliceCoins W.RouteCoins X (Fin D → X) where
  stair := fun (g₀, f, _) j => W.x <• W.route g₀ f j j.isLt.le
  relay := fun (g₀, f, _) j e =>
    e (W.index g₀ (W.earlier f (before j))) <• (f (before j) * W.correction g₀ (W.earlier f (before j)))
  top := fun (_, _, fresh) j => W.x <• fresh j
  answer a coins j y u := W.respond a u (coins j u) y
  test := fun (g₀, f, _) e => W.Z (e (W.index g₀ (W.earlier f m)) <• W.correction g₀ (W.earlier f m))
  unused := W.x

theorem conversation_eq : W.conversation = W.recipe.conversation := rfl

/-- The walk is the majority vote of Lemma 9.2 for this recipe. -/
theorem walk_eq [Finite G] (lam : ℕ) :
    W.walk lam = majorityVote (W.recipe.behavior.run (m + 1)) (stairRuns (m + 1) lam) := by
  rw [walk, conversation_eq, Recipe.run_eq]

/-! ## The requests -/

variable (a : Bool) (i : Fin m) (coins : W.AliceCoins) (g₀ : G) (f : Fin (m + 1) → W.H) (fresh : Fin (m + 1) → G)
  (v : W.H)

/-- If Bob stops or relays at step `i + 1`, then `f_i` can affect only the request of round `i + 1`. -/
theorem stopBut_update (y : X) : W.recipe.stopBut a i (coins, g₀, update f i.castSucc v, fresh) y =
    W.recipe.stopBut a i (coins, g₀, f, fresh) y :=
  W.recipe.stopBut_congr (b := (g₀, f, fresh)) (b' := (g₀, update f i.castSucc v, fresh))
    (fun _ le => congrArg (W.x <• ·) (W.route_update g₀ f i.castSucc v le _)) (fun _ _ => rfl) a coins y

/-- The same holds for his fresh point of that round. -/
theorem stopBut_update_fresh (r : G) (y : X) : W.recipe.stopBut a i (coins, g₀, f, update fresh i.succ r) y =
    W.recipe.stopBut a i (coins, g₀, f, fresh) y :=
  W.recipe.stopBut_congr (b := (g₀, f, fresh)) (b' := (g₀, f, update fresh i.succ r)) (fun _ _ => rfl)
    (fun _ lt => congrArg (W.x <• ·) (update_of_ne (Fin.ne_of_gt lt) r fresh)) a coins y

/-- The request of round `i + 1`, if Bob goes on by himself. -/
theorem stair_update : W.recipe.stair (g₀, update f i.castSucc v, fresh) i.succ =
    W.recipe.stair (g₀, f, fresh) i.castSucc <•
      (W.move (W.index g₀ (W.earlier f i)) * v * W.correction g₀ (W.earlier f i)) := by
  refine (congrArg (W.x <• ·) (W.route_update_succ g₀ f i.castSucc v)).trans ?_
  simp only [recipe, op_smul_op_smul, mul_assoc, Fin.val_castSucc]

/-- The request of round `i + 1`, if he relays. -/
theorem relay_update :
    W.recipe.relay (g₀, update f i.castSucc v, fresh) i.succ
        (W.recipe.reply a (coins, g₀, update f i.castSucc v, fresh) i.castSucc) =
      W.recipe.reply a (coins, g₀, f, fresh) i.castSucc (W.index g₀ (W.earlier f i)) <•
        (v * W.correction g₀ (W.earlier f i)) := by
  have previous : before i.succ = i.castSucc := rfl
  simp only [recipe, Recipe.reply, previous, update_self]
  rw [W.earlier_update f _ v le_rfl, W.route_update g₀ f _ v le_rfl]
  rfl

end WalkingOut.Staircase
