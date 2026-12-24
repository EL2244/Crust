import WalkingOut.Staircases.Conditions
import Shared.Complexity.Circuit.Bool
import Shared.Cryptography.Indist

/-!
# Where the walk on a staircase uses its assumption

Conditions (iii) and (iv) of signed cancellation, and the bound `δ ≤ ε`. Each proof plants a challenge `(z, z')` for the
hiding assumption in a transcript. Acting by a fixed group element takes `action` gates. There is no oracle here, which
is written `noGates`.
-/

noncomputable section
namespace WalkingOut.Staircase
open Complexity Cryptography Function
open scoped RightActions
variable {G X : Type} [Group G] [MulAction Gᵐᵒᵖ X] {D m S T t action test : ℕ} (W : Staircase G X D (m + 1)) {ε : ℝ}

/-! ## The transcripts that the reductions build -/

/-- The transcript of `Stop_i` for `a = 0`, with `z` as answer `u` of round `i` and `z'` as the next request. -/
def plant (i : Fin m) (u : Fin D) (coins : W.AliceCoins) (b : W.RouteCoins) :
    X × X → Transcript (m + 1) Unit X (Fin D → X) := fun (z, z') =>
  ((), fun j => (update (W.recipe.stopAt i b) i.succ z' j,
    fun v => if j = i.castSucc ∧ v = u then z else W.x <• (coins j v).2))

/-- It is a true transcript if `z` is one of Alice's fresh points. -/
theorem stopBut_eq_plant (i : Fin m) (u : Fin D) (coins : W.AliceCoins) (b : W.RouteCoins) (h : W.H) (g : G) (y : X) :
    W.recipe.stopBut false i (updateEntry coins i.castSucc u (h, g), b) y = W.plant i u coins b (W.x <• g, y) := by
  refine congrArg ((), ·) (funext fun j => Prod.ext rfl (funext fun v => ?_))
  by_cases here : j = i.castSucc ∧ v = u <;> simp [recipe, respond, updateEntry, here]

/-- Building it takes no gates. -/
theorem isProj_plant [Bits X] (i : Fin m) (u : Fin D) (coins : W.AliceCoins) (b : W.RouteCoins) :
    IsProj (W.plant i u coins b) :=
  (IsProj.const ()).prodMk <| .pi fun j =>
    .prodMk ((IsProj.apply j).comp (.update i.succ (.const _) IsProj.id.snd))
      (.pi fun _ => .ite _ IsProj.id.fst (.const _))

/-- The group elements behind the requests of `Stop_0`: first `g₀`, and then the fresh ones. -/
def topElements : W.RouteCoins → Fin (m + 1) → G := fun (g₀, _, fresh) => update fresh 0 g₀

theorem stopAt_zero (b : W.RouteCoins) (j : Fin (m + 1)) : W.recipe.stopAt 0 b j = W.x <• W.topElements b j := by
  cases j using Fin.cases <;> simp [Recipe.stopAt, topElements, recipe, route]

variable [Finite G]

omit [MulAction Gᵐᵒᵖ X] in
/-- They are uniform and independent. -/
theorem law_topElements : law W.topElements = unif _ :=
  have forget_masks : (law fun b : W.RouteCoins => (b.1, b.2.2)) = unif _ :=
    law_pair_unif (Y := fun _ => Prod.snd) law_id fun _ => (law_snd fun fresh => fresh).trans law_id
  calc law W.topElements
    _ = law fun p : G × (Fin (m + 1) → G) => update p.2 0 p.1 := law_comp forget_masks fun p => update p.2 0 p.1
    _ = law fun p : (Fin (m + 1) → G) × G => update p.1 0 p.2 := law_equiv (.prodComm ..) fun p => update p.1 0 p.2
    _ = unif _ := law_update (K := fun _ => G) 0

/-! ## The reductions -/

variable [Bits X] {W} (hides : W.Hiding T ε)
include hides

/-- A mask still hides between a known move `u` and a known correction `w`. Take the challenge to `(z u⁻¹, z' w)`. -/
theorem Hiding.shifted (u w : G) (size : HasCirc (fun z : X × X => (z.1 <• u⁻¹, z.2 <• w)) t) (room : S + t ≤ T) :
    (law fun ((g, h, _) : G × W.H × G) => (W.x <• g, W.x <• (g * u * h * w))) ≈[noGates; S, ε]
      law fun ((g, _, r) : G × W.H × G) => (W.x <• g, W.x <• r) := by
  have masked : (law fun c : G × W.H × G => (c.1 * u, c.2.1)) = unif _ :=
    law_pair_unif (Y := fun _ => Prod.fst) (law_mul_right u) fun _ => (law_fst fun h => h).trans law_id
  have unrelated : (law fun c : G × W.H × G => (c.1 * u, c.2.2 * w⁻¹)) = unif _ :=
    law_pair_unif (Y := fun _ (c : W.H × G) => c.2 * w⁻¹) (law_mul_right u)
      fun _ => (law_snd (· * w⁻¹)).trans (law_mul_right w⁻¹)
  have moved := indistWith_noGates.2 (Indist.map hides size room)
  rw [law_map, law_map, ← law_comp masked, ← law_comp unrelated] at moved
  simpa only [op_smul_op_smul, mul_inv_cancel_right, inv_mul_cancel_right] using moved

/-- If masks preserve the test, then checking whether `Z(z) = Z(z')` has advantage `2δ(1 - δ) ≥ δ`. So `δ ≤ ε`. -/
theorem bottom_is_rare (half : W.δ ≤ 1 / 2) (testing : HasCirc W.Z test) (room : 2 * test + 1 ≤ T)
    (preserved : ∀ g, ∀ h ∈ W.H, W.Z (W.x <• (g * h)) = W.Z (W.x <• g)) : W.δ ≤ ε := by
  let differ (z : X × X) : Bool := W.Z z.1 != W.Z z.2
  have size : HasCirc differ T :=
    (HasCirc.boolOp (· != ·) (testing.comp_proj IsProj.id.fst) (testing.comp_proj IsProj.id.snd)).mono (by omega)
  have masked : ((unif (G × W.H)).pr fun c => differ (W.x <• c.1, W.x <• (c.1 * c.2))) = 0 :=
    Law.pr_eq_zero _ fun (g, h) => by simpa [differ] using (preserved g h h.property).symm
  have given_first (g : G) : ((unif G).pr fun r => differ (W.x <• g, W.x <• r)) =
      if W.Z (W.x <• g) then 1 - W.δ else W.δ := by
    split_ifs with first <;> simp [differ, first, δ, ← Law.pr_not]
  have unrelated : ((unif (G × G)).pr fun c => differ (W.x <• c.1, W.x <• c.2)) = 2 * W.δ * (1 - W.δ) := by
    rw [pr_unif_prod, Law.ex_congr _ given_first, Law.ex_ite, ← δ]
    ring
  have gap : |0 - 2 * W.δ * (1 - W.δ)| ≤ ε := by
    rw [← masked, ← unrelated]
    exact (indistWith_noGates.2 hides).bool size.with
  have nonneg : 0 ≤ W.δ := Law.pr_nonneg _ _
  nlinarith [(abs_le.1 gap).1, half]

variable (acting : ∀ g : G, HasCirc (fun y : X => y <• g) action)
include acting

/-- (iii) If `a = 0`, the relayed request is a masked copy of one of Alice's fresh points. Put `z` for that point and
`z' w` for the request. -/
theorem relay_looks_like_stop (room : S + action ≤ T) (i : Fin m) :
    W.recipe.behavior.relay (i + 1) false ≈[noGates; S, ε] W.recipe.behavior.stop i false := by
  rw [Recipe.relay_eq, Recipe.stop_above]
  -- Fix all coins but Alice's fresh point for the correct move, Bob's mask `f_i` and his fresh point for round `i + 1`.
  have bobs := (isPart_prod (isPart_update (K := fun _ => W.H) i.castSucc)
    (isPart_update (K := fun _ => G) i.succ)).snd (Ξ := G)
  have part := isPart_at (fun u => isPart_prod (W.isPart_fresh i.castSucc u) bobs)
    (fun (_, g₀, f, _) => W.index g₀ (W.earlier f i))
    fun _ (_, g₀, f, _) _ => congrArg (W.index g₀) (W.earlier_update f i.castSucc _ le_rfl)
  refine indist_of_part part fun (coins, g₀, f, fresh) => ?_
  -- What is left of either side is a challenge, corrected by `w` and planted in a fixed transcript.
  let w := W.correction g₀ (W.earlier f i)
  have size : HasCirc (fun z : X × X => (z.1 <• (1 : G)⁻¹, z.2 <• w)) (0 + action) :=
    (IsProj.id.fst.hasCirc.prodMk ((acting w).comp_proj IsProj.id.snd)).congr (by simp)
  have planted := indist_wire (hides.shifted (S := S) 1 w size (by omega))
    (W.isProj_plant i (W.index g₀ (W.earlier f i)) coins (g₀, f, fresh))
  simp only [stopBut_update, stopBut_update_fresh, relay_update]
  refine indist_congr planted (fun (g, h, r) => ?_) (fun (g, h, r) => ?_) <;>
    refine (W.stopBut_eq_plant ..).trans (congrArg (W.plant _ _ _ _ ⟨_, ·⟩) ?_)
  · simp [Recipe.reply, recipe, respond, mul_smul, w]
  · simp [recipe]

/-- On a uniform request, Alice's list looks like `D` fresh points. Replace the answers one at a time, with the request
`z m_u⁻¹` and the answer `z'`. -/
theorem one_list_hides_the_bit (room : S + (D + 1) * action ≤ T) :
    let round (a : Bool) := fun ((g, coins) : G × (Fin D → W.H × G)) =>
      (W.x <• g, fun u => W.respond a u (coins u) (W.x <• g))
    law (round true) ≈[noGates; S, D * ε] law (round false) := by
  refine indist_given (z := fun g : G => W.x <• g) (f := W.respond true) (g := W.respond false) (t := action)
    (fun u c => (acting (W.move u * c.1)).with) (fun _ c => (IsProj.const (W.x <• c.2)).with) fun u => ?_
  have size : HasCirc (fun z : X × X => (z.1 <• (W.move u)⁻¹, z.2 <• (1 : G))) (action + 0) :=
    (((acting (W.move u)⁻¹).comp_proj IsProj.id.fst).prodMk IsProj.id.snd.hasCirc).congr (by simp)
  refine indist_congr (hides.shifted (W.move u) 1 size (by linarith)) (fun c => ?_) fun _ => rfl
  simp [respond, mul_smul]

/-- (iv) The requests of `Stop_0` are independent and uniform, so the `L` lists can be replaced one at a time. -/
theorem top_hides_the_bit (room : S + (D + 1) * action ≤ T) :
    W.recipe.behavior.stop 0 true ≈[noGates; S, (m + 1 : ℕ) * (D * ε)] W.recipe.behavior.stop 0 false := by
  let round (a : Bool) (g : G) (coins : Fin D → W.H × G) := (W.x <• g, fun u => W.respond a u (coins u) (W.x <• g))
  have rounds := indist_independent (D := m + 1) (f := fun _ => round true) (g := fun _ => round false)
    fun _ => one_list_hides_the_bit hides acting room
  have independent : (law fun ω : W.AliceCoins × W.RouteCoins => (W.topElements ω.2, ω.1)) = unif _ :=
    (law_comp_snd (fun _ => W.law_topElements) Prod.swap).trans (law_bijective Prod.swap_bijective)
  simp only [← law_comp independent] at rounds
  simp only [Recipe.stop_eq, Recipe.transcript, stopAt_zero]
  exact indist_congr (indist_wire rounds ((IsProj.const ()).prodMk .id)) (fun _ => rfl) fun _ => rfl

end WalkingOut.Staircase
