import OneKey.Words
import OneKey.Ratio.PathLemma

/-!
# The ways to complete a computation

Every round applies the same permutation `P`, of which the entries `G` are known, and then its own `link`. A route from
`x` takes a known entry wherever it can, and otherwise a new one. We weigh a route as if the rounds were independent, so
that the path lemma applies to the total weight. Two facts make this useful. The true probability of a route whose new
entries fit together is at least its weight. And the inputs of the new entries, after the first, are independent and
uniform up to a constant factor.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset

variable {X : Type}

/-- The first `t` rounds. -/
def run (link : ℕ → Perm X) (P : Perm X) : ℕ → Perm X
  | 0 => 1
  | t + 1 => link t * P * run link P t

/-- A list of `m` independent uniform values. -/
def draw (X : Type) [Finite X] [Nonempty X] : ℕ → Law (List X)
  | 0 => Law.pure []
  | m + 1 => (unif X).bind fun u => (draw X m).map (u :: ·)

/-- The choices that a route makes: the inputs of its new entries, except the earliest, which is forced. -/
def choices (new : List (X × X)) : List X := new.dropLast.map Prod.fst

variable [DecidableEq X] (link : ℕ → Perm X) (G : Finset (X × X)) (x : X)

/-- The known ways through round `t`. -/
def layers (t : ℕ) : Finset (X × X) := linked G (link t)

/-- `Route link G x t y new`: the first `t` rounds take `x` to `y` with the entries `G` and the new entries `new`, the latest
first. The new entries may still contradict each other. -/
inductive Route : ℕ → X → List (X × X) → Prop
  | start : Route 0 x []
  | known {t u v l} : Route t u l → (u, v) ∈ G → Route (t + 1) (link t v) l
  | new {t u v l} : Route t u l → u ∉ inputs G → v ∉ outputs G → Route (t + 1) (link t v) ((u, v) :: l)

/-- The sum of `F new` over the routes from `x` to `y`, with a factor `1 / (N - #G)` for each new entry. -/
def routeSum [Fintype X] : ℕ → X → (List (X × X) → ℝ) → ℝ
  | 0, y, F => if y = x then F [] else 0
  | t + 1, y, F => ∑ u, chance G u ((link t).symm y) *
      routeSum t u fun l => F (if (u, (link t).symm y) ∈ G then l else (u, (link t).symm y) :: l)

variable {link G x} {t : ℕ} {y : X} {l : List (X × X)}

theorem isPartialPerm_layers (hG : IsPartialPerm G) (t : ℕ) : IsPartialPerm (layers link G t) := fun _ he _ he' =>
  (hG _ (mem_linked.1 he) _ (mem_linked.1 he')).trans (link t).symm.injective.eq_iff

theorem isPath_layers_mono {G' : Finset (X × X)} {i j : ℕ} {p : ℕ → X} (h : IsPath (layers link G) i j p) (sub : G ⊆ G') :
    IsPath (layers link G') i j p := fun t a b => mem_linked.2 (sub (mem_linked.1 (h t a b)))

theorem Route.isNew (route : Route link G x t y l) : ∀ f ∈ l, f.1 ∉ inputs G ∧ f.2 ∉ outputs G := by
  induction route with
  | start => simp
  | known _ _ ih => exact ih
  | new _ hu hv ih => exact List.forall_mem_cons.2 ⟨⟨hu, hv⟩, ih⟩

theorem Route.exists_path (route : Route link G x t y l) {G' : Finset (X × X)} (old : G ⊆ G') (new : ∀ f ∈ l, f ∈ G') :
    ∃ p, IsPath (layers link G') 0 t p ∧ p 0 = x ∧ p t = y := by
  induction route with
  | start => exact ⟨fun _ => x, fun _ _ h => by omega, rfl, rfl⟩
  | @known t u v l _ mem ih =>
    obtain ⟨p, hp, first, rfl⟩ := ih new
    exact ⟨_, hp.snoc (y := link t v) (mem_linked.2 (by simpa using old mem)), by simpa using first, by simp⟩
  | @new t u v l _ _ _ ih =>
    obtain ⟨p, hp, first, rfl⟩ := ih (List.forall_mem_cons.1 new).2
    exact ⟨_, hp.snoc (y := link t v) (mem_linked.2 (by simpa using (List.forall_mem_cons.1 new).1)),
      by simpa using first, by simp⟩

variable [Fintype X]

theorem chance_layers (t : ℕ) (u y : X) : chance (layers link G t) u y = chance G u ((link t).symm y) := by
  have hin : u ∈ inputs (linked G (link t)) ↔ u ∈ inputs G := by
    simp only [mem_inputs, mem_linked]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨link t v, by simpa using h⟩⟩
  have hout : y ∈ outputs (linked G (link t)) ↔ (link t).symm y ∈ outputs G := by simp only [mem_outputs, mem_linked]
  simp only [chance, layers, hin, hout, mem_linked, card_linked]

/-- The sum is linear, and the total weight is the quantity that the path lemma bounds. -/
theorem routeSum_affine (a b : ℝ) (F : List (X × X) → ℝ) :
    routeSum link G x t y (fun l => a + b * F l) = a * walk (layers link G) x t y + b * routeSum link G x t y F := by
  induction t generalizing y F with
  | zero =>
    simp only [routeSum, walk]
    split_ifs <;> simp
  | succ t ih =>
    simp only [routeSum, walk, ih, chance_layers, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring

theorem routeSum_mul (b : ℝ) (F : List (X × X) → ℝ) :
    routeSum link G x t y (fun l => b * F l) = b * routeSum link G x t y F := by
  simpa using routeSum_affine (link := link) (G := G) (x := x) (t := t) (y := y) 0 b F

theorem routeSum_mono (hG : IsPartialPerm G) {F F' : List (X × X) → ℝ} (h : ∀ l, Route link G x t y l → F l ≤ F' l) :
    routeSum link G x t y F ≤ routeSum link G x t y F' := by
  induction t generalizing y F F' with
  | zero =>
    simp only [routeSum]
    split_ifs with eq
    exacts [h _ (eq ▸ .start), le_rfl]
  | succ t ih =>
    obtain ⟨v, rfl⟩ := (link t).surjective y
    simp only [routeSum, symm_apply_apply]
    refine sum_le_sum fun u _ => ?_
    by_cases possible : (u, v) ∈ G ∨ u ∉ inputs G ∧ v ∉ outputs G
    · refine mul_le_mul_of_nonneg_left (ih fun l route => h _ ?_) (hG.chance_nonneg u v)
      split_ifs with mem
      exacts [route.known mem, route.new (possible.resolve_left mem).1 (possible.resolve_left mem).2]
    · rw [chance, ite_eq_right (not_or.1 possible).1, ite_eq_right (not_or.1 possible).2, zero_mul, zero_mul]

/-- A permutation follows at most one route. -/
theorem routeSum_le_pr (lt : #G < Fintype.card X) (R : Perm X → Prop) :
    (routeSum link G x t y fun l => (Fintype.card X - #G : ℝ) ^ l.length *
        (unif (Perm X)).pr fun P => Contains P (G ∪ l.toFinset) ∧ R P) ≤
      (unif (Perm X)).pr fun P => Contains P G ∧ run link P t x = y ∧ R P := by
  have pos : (0 : ℝ) < Fintype.card X - #G := sub_pos.2 (Nat.cast_lt.2 lt)
  induction t generalizing y R with
  | zero =>
    rw [routeSum]
    split_ifs with eq
    exacts [by simp [run, eq], Law.pr_nonneg _ _]
  | succ t ih =>
    obtain ⟨v, rfl⟩ := (link t).surjective y
    rw [Law.pr_eq_sum_fiber _ _ fun P => run link P t x, routeSum]
    refine sum_le_sum fun u _ => le_trans ?_ (Law.pr_mono _ (E := fun P => Contains P G ∧ run link P t x = u ∧ P u = v ∧ R P)
      fun P ⟨a, b, c, d⟩ => ⟨b, a, by simp [run, b, c], d⟩)
    rw [symm_apply_apply, chance]
    split_ifs with mem new
    · rw [one_mul]
      exact (ih R).trans (Law.pr_mono _ fun P ⟨a, b, c⟩ => ⟨a, b, a _ mem, c⟩)
    · refine le_trans (le_of_eq ?_) (ih fun P => P u = v ∧ R P)
      rw [one_div, inv_mul_eq_iff_eq_mul₀ pos.ne', ← routeSum_mul]
      simp only [List.toFinset_cons, union_insert, contains_insert, and_assoc, List.length_cons, pow_succ', mul_assoc]
    · rw [zero_mul]
      exact Law.pr_nonneg _ _

/-- New entries that fit together are at least as likely as their weight says. -/
theorem pr_contains_le_mul (lt : #G < Fintype.card X) (fit : IsPartialPerm (G ∪ l.toFinset)) :
    (unif (Perm X)).pr (Contains · G) ≤
      (Fintype.card X - #G : ℝ) ^ l.length * (unif (Perm X)).pr (Contains · (G ∪ l.toFinset)) := by
  have hG := fit.mono subset_union_left
  have falling (j : ℕ) : (Fintype.card X).descFactorial (#G + j) ≤
      (Fintype.card X - #G) ^ j * (Fintype.card X).descFactorial #G := by
    grw [← Nat.descFactorial_mul_descFactorial (Nat.le_add_right #G j), Nat.add_sub_cancel_left, Nat.descFactorial_le_pow _ j]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (card_le_card (subset_union_left (s₁ := G) (s₂ := l.toFinset)))
  have short : j ≤ l.length := by
    have := card_union_le G l.toFinset
    have := List.toFinset_card_le l
    omega
  rw [pr_contains fit, pr_contains hG, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hG.card_le))
    (Nat.cast_pos.2 (Nat.descFactorial_pos.2 fit.card_le)), one_mul, hj, ← Nat.cast_sub lt.le]
  exact_mod_cast (falling j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) short))

/-- Up to a constant factor, the choices of a route are independent and uniform. -/
theorem routeSum_choices_le [Nonempty X] (hG : IsPartialPerm G) (half : 2 * #G ≤ Fintype.card X) {F : List X → ℝ}
    (nonneg : ∀ l, 0 ≤ F l) :
    (routeSum link G x t y fun l => if l = [] then 0 else F (choices l)) ≤
      2 / Fintype.card X * ∑ m ∈ range t, 2 ^ m * (draw X m).ex F := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have half' : (2 * #G : ℝ) ≤ Fintype.card X := by exact_mod_cast half
  induction t generalizing y F with
  | zero => simp [routeSum]
  | succ t ih =>
    obtain ⟨v, rfl⟩ := (link t).surjective y
    simp only [routeSum, symm_apply_apply]
    by_cases hv : v ∈ outputs G
    · obtain ⟨u, mem⟩ := mem_outputs.1 hv
      simp only [hG.chance_of_mem mem, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mem]
      refine (ih nonneg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Law.ex_nonneg _ _ nonneg))
    · have each (u : X) : chance G u v * (routeSum link G x t u fun l => F (choices ((u, v) :: l))) ≤ 2 / Fintype.card X *
          (F [] * walk (layers link G) x t u +
            2 / Fintype.card X * ∑ m ∈ range t, 2 ^ m * (draw X m).ex fun l => F (u :: l)) := by
        refine mul_le_mul ?_ ?_ ?_ (by positivity)
        · rw [chance_of_notMem_outputs hv]
          split_ifs
          exacts [(div_le_div_iff₀ (by linarith) hN).2 (by linarith), by positivity]
        · refine (routeSum_mono hG (F' := fun l => F [] + 1 * if l = [] then 0 else F (u :: choices l)) ?_).trans ?_
          · rintro (_ | ⟨f, l⟩) - <;> simp [choices, nonneg]
          · rw [routeSum_affine, one_mul]
            exact add_le_add le_rfl (ih (F := fun l => F (u :: l)) fun _ => nonneg _)
        · refine le_trans ?_ (routeSum_mono hG (F := fun _ => 0 + 0 * 0) fun l _ => by simpa using nonneg _)
          rw [routeSum_affine]
          simp
      have absent (u : X) : (u, v) ∉ G := fun mem => hv (mem_outputs.2 ⟨u, mem⟩)
      simp only [absent, ite_false, reduceCtorEq]
      refine (sum_le_sum fun u _ => each u).trans_eq ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_walk (fun s _ => isPartialPerm_layers hG s), ← mul_sum, sum_comm,
        sum_range_succ', add_comm, mul_sum]
      simp only [draw, Law.ex_bind, Law.ex_map, Law.ex_pure, ex_unif, ← mul_sum, pow_zero, one_mul, mul_one]
      rw [mul_sum]
      congr 2
      exact sum_congr rfl fun m _ => by ring

end OneKey.OnePermutation
