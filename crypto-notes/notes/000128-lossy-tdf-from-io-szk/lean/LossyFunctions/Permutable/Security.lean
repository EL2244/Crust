import LossyFunctions.Hybrids.OneTest
import LossyFunctions.Permutable.Correctness
import LossyFunctions.Permutable.Symmetry
import Shared.Probability.Triangular

/-!
# A permuted key hides whether it swaps

Make the roots of all the trees uniform, and fix every round but the punctured one. The missing leaves look uniform, so
the written heights look as if they were drawn with fresh coins, and then they do not show the exchange. Each step runs
the test once, behind a classical circuit, so the test may be quantum.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography Finset Function

variable (S : MidpointSampler) {k : ℕ} {G : Str k → Str k × Str k} {Z : Type} [Bits Z] {D : Z → Law F2}
  {s T g l m h y : ℕ} {ε : ℝ}

/-- The written heights depend only on the coins at the missing leaves. -/
theorem heights_eq_coinHeights (low : h < k) (short : y + 1 < 2 ^ k) (c : Bool) (roots : Fin (2 * k) → Str k) :
    heights k y (reflectIf c y ((rule S G roots).merge h)) =
      coinHeights S c h y fun t => stretch G _ (ggm G (roots t) (List.ofFn (bin k (hole y t)))) := by
  obtain ⟨steps, centers⟩ := fill_local (H := h + 1) (y := y) (q := rule S G roots) (R := (· * 2 ^ h))
    (q' := coinRule S y fun t => stretch G _ (ggm G (roots t) (List.ofFn (bin k (hole y t)))))
    (fun i lt u beside => by
      funext a b
      simp only [rule, ruleOf, coinRule, orZero, dite_eq_left (show 2 * i + u % 2 < 2 * k by omega), ite_eq_left beside,
        ite_eq_left (beside.le.trans_lt short), beside_iff_hole.1 beside]) fun _ _ _ => rfl
  refine funext fun t => congrArg (bin _) ?_
  simp only [reflectIf, reflect, Rule.merge, steps y le_rfl (by omega), steps (y + 1) (by omega) (by omega),
    steps (y + 2) (by omega) le_rfl]
  rcases Nat.lt_or_ge (t / 2) (h + 1) with lt | ge
  · rw [centers _ lt _ (beside_hole y t)]
  · rw [center, ← Nat.sub_add_cancel ge, pow_add _ _ (h + 1), ← mul_assoc, fill_mul, fill_mul]

section Generator
variable (hG : Fools D (s + T) ε (law G) (unif _)) (circ : HasCirc G g)
include hG circ

theorem fools_seeds (room : l * g ≤ T) : Fools D s (l * ε) (law (seeds G l)) (unif _) := by
  have path : Fools D s (l * ε) (law (copath G fun _ : Fin l => 0)) (unif _) := fun f hf =>
    copath_any_test circ _ _ fun r hr => hG _ ((hf.comp hr).mono (by omega))
  have := path.map_proj IsProj.id.fst
  rwa [unif_map, law_fst fun v => v] at this

theorem fools_stretch (pos : 0 < k) (room : l * g ≤ T) : Fools D s (l * ε) (law (stretch G l)) (unif _) := by
  have := (fools_seeds hG circ room).map_proj (f := fun v t => v t ⟨0, pos⟩) (by fun_prop)
  rw [unif_map, law_pi_unif fun _ => law_apply _] at this
  unfold stretch
  simpa only [orZero, dite_eq_left pos, law_map] using this

theorem fools_forest (room : k * (2 * k) * g ≤ T) : Fools D s ((k * (2 * k) : ℕ) * ε) (law (forest G)) (unif _) := by
  have := (fools_seeds hG circ room).map_proj (Y := Forest k) (f := fun v j t => v (finProdFinEquiv (j, t))) (by fun_prop)
  rwa [unif_map, show (law fun (v : _ → Str k) (j : Fin k) (t : Fin (2 * k)) => v (finProdFinEquiv (j, t))) = unif _ from
    law_bijective ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans (Equiv.curry _ _ _)).bijective] at this

theorem fools_leaf (room : k * g ≤ T) (x : Str k) :
    Fools D s (2 * (k * ε)) (law fun root => (ggmPuncture G root fun _ : Fin 1 => x, ggm G root (List.ofFn x)))
      ((law fun root => ggmPuncture G root fun _ => x).prod (unif _)) := fun _ hf =>
  ggmPuncture_any_test circ x _ fun _ hr => hG _ ((hf.comp hr).mono (by omega))

end Generator

/-- Every circuit that the reduction needs has at most `T` gates. -/
structure Affords (G : Str k → Str k × Str k) (g T : ℕ) : Prop where
  generator : HasCirc G g
  forest : k * (2 * k) * g ≤ T
  tree : k * g ≤ T
  coins : S.coins k * g ≤ T
  heights : ∀ c, ∀ h ≤ k, ∀ y < 2 ^ k, HasCirc (coinHeights S (k := k) c h y) T
  key : ∀ c, ∀ m ≤ k, ∀ y < 2 ^ k, HasCirc (permutedKey S G m c y) T

variable {S}

/-- The advantage against one punctured round, if that against the generator is `ε`. -/
def roundError (k coins : ℕ) (ε : ℝ) : ℝ := 4 * k * (2 * k + coins) * ε + 4 * k / 2 ^ k

/-- **One round.** -/
theorem fools_punctureRound (hG : Fools D (s + T + T + T) ε (law G) (unif _)) (hT : Affords S G g T) (low : h < k)
    (short : y + 1 < 2 ^ k) (inside : ¬ 2 * 2 ^ h ∣ y + 1) :
    Fools D s (roundError k (S.coins k) ε) (law (punctureRound S G false h y)) (law (punctureRound S G true h y)) := by
  let punctured (t : Fin (2 * k)) (root : Str k) := ggmPuncture G root fun _ : Fin 1 => bin k (hole y t)
  let coins (t : Fin (2 * k)) (root : Str k) := stretch G (S.coins k) (ggm G root (List.ofFn (bin k (hole y t))))
  have stretching : HasCirc (stretch G (S.coins k)) T := by
    unfold stretch
    simp only [orZero, dite_eq_left (show 0 < k by omega)]
    exact (IsProj.comp_circ (g := fun (v : (Fin _ → Str k) × Str k) t => v.1 t _) (by fun_prop)
      (hasCirc_copath hT.generator _)).mono hT.coins
  have tree (t) : Fools D (s + T) (2 * (k * ε) + S.coins k * ε) (law fun root => (punctured t root, coins t root))
      ((law (punctured t)).prod (unif _)) :=
    ((fools_leaf hG hT.generator hT.tree _).map
      ((IsProj.id.fst.hasCirc (s := 0)).prodMk (stretching.comp_proj IsProj.id.snd)) (by omega)).trans
      (.bind (law (punctured t)) fun key =>
        ((fools_stretch hG hT.generator (by omega) hT.coins).mono (by omega) le_rfl).map_proj
        ((IsProj.const key).prodMk .id))
  have trees := Fools.pi tree
  rw [← law_pi_eq_pi, Law.pi_prod] at trees
  have fresh (c) : Fools D s (Fintype.card (Fin (2 * k)) * (2 * (k * ε) + S.coins k * ε)) (law (punctureRound S G c h y))
      ((Law.pi fun t => law (punctured t)).prod (law (coinHeights S c h y))) := by
    unfold punctureRound
    simp only [heights_eq_coinHeights S low short]
    rw [← unif_pi] at trees
    exact trees.map (f := fun v => (fun t => (v t).1, coinHeights S c h y fun t => (v t).2))
      (.prodMk (s := 0) (IsProj.hasCirc (by fun_prop)) ((hT.heights c h low.le y (by omega)).comp_proj (by fun_prop)))
      (by omega)
  refine ((fresh false).trans ((Fools.of_close ((Close.refl _).prod (close_coinHeights S low inside))).trans
    (fresh true).symm)).mono le_rfl (le_of_eq ?_)
  rw [roundError, Fintype.card_fin]
  push_cast
  ring

/-- The round `j` makes a difference only if the two neighbors reach it together, and its own trees have no say in
that. -/
theorem fools_punctureAt {δ : ℝ} (nonneg : 0 ≤ δ) (le : m ≤ k) (lt : y + 1 < 2 ^ m)
    (round : ∀ h < k, ∀ y, y + 1 < 2 ^ k → ¬ 2 * 2 ^ h ∣ y + 1 →
      Fools D s δ (law (punctureRound S G false h y)) (law (punctureRound S G true h y))) (j : Fin k) :
    Fools D s δ (law (punctureAt S G m false y j))
      (law fun rounds => punctureAt S G m (j ≤ parting m (merges S G m rounds) y) y j rounds) := by
  rw [(isPart_update j).law_eq, (isPart_update j).law_eq fun rounds => punctureAt S G m (decide _) y j rounds]
  refine .bind _ fun rounds => ?_
  have earlier (roots) : ∀ i < j.val, merges S G m (update rounds j roots) i = merges S G m rounds i := fun i lt => by
    simp only [merges, orZero, update_apply, Fin.ext_iff, ite_eq_right lt.ne]
  simp only [le_parting_congr (earlier _)]
  by_cases reached : j ≤ parting m (merges S G m rounds) y
  swap
  · simpa only [reached, decide_false] using (Fools.refl _).mono le_rfl nonneg
  have valid := areMerges S G m rounds
  obtain ⟨next, early, inside⟩ := valid.together lt reached
  have others (roots) : (fun t : Fin k => if t.val = j then 0 else update rounds j roots t) =
      fun t : Fin k => if t.val = j then 0 else rounds t :=
    funext fun t => ite_congr rfl (fun _ => rfl) fun ne => update_of_ne (Fin.ne_of_val_ne ne) _ _
  simp only [reached, decide_true, punctureAt, place_congr (earlier _), others, orZero, dite_eq_left j.2, Fin.eta, update_self]
  exact (round _ (by omega) _ (next ▸ (valid.place_lt lt early.le).trans_le (Nat.pow_le_pow_right Nat.two_pos le))
    inside).map_proj (.prodMk (.const _) (.prodMk (.const _) (.prodMk (.const _) .id)))

/-- An exchange before the parting round changes nothing, so the advantage is a sum over the rounds that are reached. -/
theorem fools_rounds {δ : ℝ} (le : m ≤ k) (lt : y + 1 < 2 ^ m)
    (each : ∀ j : Fin k, Fools D s δ (law (punctureAt S G m false y j))
      (law fun rounds => punctureAt S G m (j ≤ parting m (merges S G m rounds) y) y j rounds)) :
    Fools D s (k * δ) (law (permutedKey S G m false y)) (law (permutedKey S G m true y)) := by
  intro f hf
  have split (φ : PermutedKey k → ℝ) (rounds) :
      φ (permutedKey S G m false y rounds) - φ (permutedKey S G m true y rounds) =
      ∑ j : Fin k, (φ (punctureAt S G m false y j rounds) -
        φ (punctureAt S G m (j ≤ parting m (merges S G m rounds) y) y j rounds)) := by
    have early := ((areMerges S G m rounds).together lt le_rfl).2.1
    rw [sum_eq_single ⟨_, early.trans_le le⟩ (fun j _ ne => ?_) (by simp)]
    · simp only [le_refl, decide_true, permutedKey]
    rcases (Fin.val_ne_of_ne ne).lt_or_gt with before | after
    · have same := reflect_of_not_parts (le_parting_iff.1 le_rfl j before).2
      unfold punctureAt punctureRound reflectIf
      rw [← merges, same]
      simp only [ite_self, sub_self]
    · rw [decide_eq_false (not_le.2 after), sub_self]
  rw [ex_law, ex_law, ← Law.ex_sub]
  simp only [split fun key => (D (f key)).pr (· = 1), Law.ex_sum]
  simp only [Law.ex_sub]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => each j f hf).trans (by simp))

/-- **The whole key.** -/
theorem fools_permutedKey (hG : Fools D (s + T + T + T) ε (law G) (unif _)) (hT : Affords S G g T) (nonneg : 0 ≤ ε)
    (le : m ≤ k) (lt : y + 1 < 2 ^ m) :
    Fools D s (4 * k ^ 2 * ε + k * roundError k (S.coins k) ε) (law fun key => permutedKey S G m false y (forest G key))
      (law fun key => permutedKey S G m true y (forest G key)) := by
  have uniform (c) := (fools_forest hG hT.generator hT.forest).map (s' := s)
    (hT.key c m le y ((Nat.lt_of_succ_lt lt).trans_le (Nat.pow_le_pow_right Nat.two_pos le))) (by omega)
  have ideal := fools_rounds le lt (fools_punctureAt (δ := roundError k (S.coins k) ε)
    (by unfold roundError; positivity) le lt
    fun _ low _ short inside => fools_punctureRound hG hT low short inside)
  exact ((uniform false).trans (ideal.trans (uniform true).symm)).mono le_rfl (by push_cast; linarith)

end LossyFunctions.Permutable
