import OneWayActions.Towers.Nested

/-!
# Towers from towers

Tuples, pairs and subsets of positions again have towers. This is how the linear tower is carried from vectors to matrices,
and then to the two-sided hash for the linear groups. In each case the work is to rule out false winners.
-/

noncomputable section
namespace OneWayActions
open Classical

variable {Ω Ω' Ω₁ Ω₂ : Type}

namespace RandomHash

/-! ## Tuples -/

section Tuples
variable {h coarse fine : RandomHash Ω} {sample : fine.Key → Law coarse.Key} {θ ε δ : ℝ}

/-- Hash each member of a tuple, with the same key. -/
@[reducible] def tuples (h : RandomHash Ω) (r : ℕ) : RandomHash (Fin r → Ω) :=
  ⟨h.Key, Fin r → h.Value, h.keys, fun ω z i => h.hash ω (z i)⟩

theorem Separates.tuples (separates : h.Separates ε) (r : ℕ) : (h.tuples r).Separates ε := by
  intro z z' ne
  obtain ⟨i, differs⟩ := Function.ne_iff.1 ne
  exact (Law.pr_mono _ fun ω same => congrFun same i).trans (separates _ _ differs)

theorem Refines.tuples (refines : coarse.Refines fine sample) (r : ℕ) : (coarse.tuples r).Refines (fine.tuples r) sample :=
  fun ω' ω mem _ _ same => funext fun i => refines ω' ω mem _ _ (congrFun same i)

/-- Lists for the first member and for the rest give a list for the tuples. -/
theorem HasShortLists.cons {r : ℕ} {L L' ε' : ℝ} (head : coarse.HasShortLists fine sample θ L ε)
    (tail : (coarse.tuples r).HasShortLists (fine.tuples r) sample θ L' ε') :
    (coarse.tuples (r + 1)).HasShortLists (fine.tuples (r + 1)) sample θ (L * L') (ε + ε') := by
  intro Φ
  let value (ω : coarse.Key) (u : Fin (r + 1) → Ω) := some ((coarse.tuples (r + 1)).hash ω u)
  obtain ⟨Λ, short, unlisted⟩ := head.piece (· 0) value Φ fun _ _ _ same => congrFun (Option.some.inj same) 0
  obtain ⟨Λ', short', unlisted'⟩ := tail.piece Fin.tail value Φ fun _ _ _ same =>
    funext fun i => congrFun (Option.some.inj same) i.succ
  refine ⟨(Λ ×ˢ Λ').image fun z => Fin.cons z.1 z.2, ?_, (Law.pr_le_add _ ?_).trans (add_le_add unlisted unlisted')⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul short short' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans short)
  · rintro ω' ⟨u, wins, new⟩
    refine (not_and_or.1 fun both => new ?_).imp (fun first => ⟨u, wins, first⟩) fun rest => ⟨u, wins, rest⟩
    obtain ⟨⟨z, mem, same⟩, z', mem', same'⟩ := both
    exact ⟨Fin.cons z z', Finset.mem_image.2 ⟨(z, z'), Finset.mem_product.2 ⟨mem, mem'⟩, rfl⟩,
      funext (Fin.cases same (congrFun same'))⟩

/-- **Lemma 7.3,** for pieces that are hashed with one key. Add the members of the tuple one at a time. After each step the
fair sample prunes the list back to the popular tuples, so the list never grows. -/
theorem NoFalseWinner.tuples (honest : coarse.NoFalseWinner fine sample θ (θ / 2) ε) (refines : coarse.Refines fine sample)
    (separates : coarse.Separates ((θ / 2) ^ 2 / 2)) (fair : IsFair coarse.keys fine.keys sample δ) (pos : 0 < θ) (r : ℕ) :
    (coarse.tuples r).NoFalseWinner (fine.tuples r) sample θ (θ / 2) (r * (ε + 64 * (δ / θ ^ 4)) + 4 * (δ / θ ^ 2)) := by
  induction r with
  | zero =>
    have lists : (coarse.tuples 0).HasShortLists (fine.tuples 0) sample θ 1 0 := fun Φ =>
      ⟨{Fin.elim0}, by simp, (Law.pr_eq_zero _ fun ω' ⟨u, _, new⟩ =>
        new ⟨_, Finset.mem_singleton_self _, funext fun i => i.elim0⟩).le⟩
    refine fun Φ => (lists.noFalseWinner (refines.tuples 0) fair pos Φ).trans_eq ?_
    push_cast
    field_simp
    ring
  | succ r ih =>
    have lists := (honest.hasShortLists separates (half_pos pos)).cons (ih.hasShortLists (separates.tuples r) (half_pos pos))
    refine fun Φ => (lists.noFalseWinner (refines.tuples _) fair pos Φ).trans_eq ?_
    push_cast
    field_simp
    ring

/-- So hashing `r` positions at once multiplies the loss by `O(r)`. -/
theorem Nested.tuples {j g loss : ℕ} (nested : coarse.Nested fine j g loss) (separates : coarse.Separates (1 / 2 ^ j))
    (r : ℕ) : (coarse.tuples r).Nested (fine.tuples r) j g (65 * (r + 1) * loss) := by
  obtain ⟨sample, refines, fair, honest⟩ := nested
  have le : loss ≤ 65 * (r + 1) * loss := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨sample, refines.tuples r, fair.mono (by gcongr), fun θ pos large => ?_⟩
  have rare : coarse.Separates ((θ / 2) ^ 2 / 2) := (separates.of_level large).mono (by linarith [sq_nonneg θ])
  refine ((honest θ pos large).tuples refines rare fair pos r).mono (by positivity) fun le_one => ?_
  have chebyshev := chebyshev_error_le loss g pos
  have start : (loss : ℝ) / 2 ^ (3 * g) / θ ^ 2 ≤ loss / 2 ^ (3 * g) / θ ^ 4 :=
    div_le_div_of_nonneg_left fair.nonneg (by positivity) (pow_le_pow_of_le_one pos.le le_one (by norm_num))
  have nonneg : (0 : ℝ) ≤ loss / (θ ^ 4 * 2 ^ g) := by positivity
  push_cast
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left chebyshev (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

end Tuples

/-! ## Pairs -/

section Pairs
variable {coarse₁ fine₁ : RandomHash Ω₁} {coarse₂ fine₂ : RandomHash Ω₂} {sample₁ : fine₁.Key → Law coarse₁.Key}
  {sample₂ : fine₂.Key → Law coarse₂.Key}

/-- Hash the two members of a pair, with independent keys. -/
@[reducible] def pair (h₁ : RandomHash Ω₁) (h₂ : RandomHash Ω₂) : RandomHash (Ω₁ × Ω₂) :=
  ⟨h₁.Key × h₂.Key, h₁.Value × h₂.Value, h₁.keys.prod h₂.keys, fun ω z => (h₁.hash ω.1 z.1, h₂.hash ω.2 z.2)⟩

theorem Separates.pair {ε : ℝ} (first : coarse₁.Separates ε) (second : coarse₂.Separates ε) :
    (coarse₁.pair coarse₂).Separates ε := by
  intro z z' ne
  rcases not_and_or.1 (mt Prod.ext_iff.2 ne) with differs | differs
  · exact (Law.pr_prod' _ _ _).trans_le <| Law.ex_le_const _ fun _ =>
      (Law.pr_mono _ fun _ same => congrArg Prod.fst same).trans (first _ _ differs)
  · exact (Law.pr_prod _ _ _).trans_le <| Law.ex_le_const _ fun _ =>
      (Law.pr_mono _ fun _ same => congrArg Prod.snd same).trans (second _ _ differs)

theorem Refines.pair (first : coarse₁.Refines fine₁ sample₁) (second : coarse₂.Refines fine₂ sample₂) :
    (coarse₁.pair coarse₂).Refines (fine₁.pair fine₂) fun ω' => (sample₁ ω'.1).prod (sample₂ ω'.2) :=
  fun _ _ mem _ _ same => Prod.ext (first _ _ (Law.mem_support_prod.1 mem).1 _ _ (congrArg Prod.fst same))
    (second _ _ (Law.mem_support_prod.1 mem).2 _ _ (congrArg Prod.snd same))

/-- Lists for each member, with the other member's key as an extra key, give a list for the pairs. -/
theorem HasShortLists.pair {θ L₁ L₂ ε₁ ε₂ : ℝ}
    (first : (coarse₁.withSide coarse₂.keys).HasShortLists (fine₁.withSide fine₂.keys)
      (fun ω' => (sample₂ ω'.1).prod (sample₁ ω'.2)) θ L₁ ε₁)
    (second : (coarse₂.withSide coarse₁.keys).HasShortLists (fine₂.withSide fine₁.keys)
      (fun ω' => (sample₁ ω'.1).prod (sample₂ ω'.2)) θ L₂ ε₂) :
    (coarse₁.pair coarse₂).HasShortLists (fine₁.pair fine₂) (fun ω' => (sample₁ ω'.1).prod (sample₂ ω'.2)) θ (L₁ * L₂)
      (ε₁ + ε₂) := by
  intro Φ
  let value (ω : coarse₁.Key × coarse₂.Key) (u : Ω₁ × Ω₂) := some ((coarse₁.pair coarse₂).hash ω u)
  obtain ⟨Λ₁, short₁, unlisted₁⟩ := first.piece Prod.fst (fun ω => value ω.swap) (fun ω => Φ ω.swap) fun _ _ _ same =>
    congrArg Prod.fst (Option.some.inj same)
  obtain ⟨Λ₂, short₂, unlisted₂⟩ := second.piece Prod.snd value Φ fun _ _ _ same => congrArg Prod.snd (Option.some.inj same)
  replace unlisted₁ : ((fine₁.keys.prod fine₂.keys).pr fun ω' => ∃ u : Ω₁ × Ω₂,
      θ ≤ (coarse₁.pair coarse₂).share Φ ((sample₁ ω'.1).prod (sample₂ ω'.2)) u ∧ ¬fine₁.Meets ω'.1 u.1 Λ₁) ≤ ε₁ := by
    simp only [share, Law.pr_prod', Law.ex_prod']
    exact unlisted₁
  refine ⟨Λ₁ ×ˢ Λ₂, ?_, (Law.pr_le_add _ ?_).trans (add_le_add unlisted₁ unlisted₂)⟩
  · rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul short₁ short₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans short₁)
  · rintro ω' ⟨u, wins, new⟩
    refine (not_and_or.1 fun both => new ?_).imp (fun left => ⟨u, wins, left⟩) fun right => ⟨u, wins, right⟩
    obtain ⟨⟨z₁, mem₁, same₁⟩, z₂, mem₂, same₂⟩ := both
    exact ⟨(z₁, z₂), Finset.mem_product.2 ⟨mem₁, mem₂⟩, Prod.ext same₁ same₂⟩

/-- The pair of two fair samples is fair. It prunes the list of pairs back to the popular ones. -/
theorem Nested.pair {j g loss₁ loss₂ : ℕ} (first : coarse₁.Nested fine₁ j g loss₁) (second : coarse₂.Nested fine₂ j g loss₂)
    (separates₁ : coarse₁.Separates (1 / 2 ^ j)) (separates₂ : coarse₂.Separates (1 / 2 ^ j)) :
    (coarse₁.pair coarse₂).Nested (fine₁.pair fine₂) j g (10000 * (loss₁ + loss₂)) := by
  obtain ⟨sample₁, refines₁, fair₁, honest₁⟩ := first
  obtain ⟨sample₂, refines₂, fair₂, honest₂⟩ := second
  have fair := (fair₁.mono (le_add_of_nonneg_right fair₂.nonneg)).prod (fair₂.mono (le_add_of_nonneg_left fair₁.nonneg))
  have split (x : ℝ) : ((10000 * (loss₁ + loss₂) : ℕ) : ℝ) / x = 10000 * (loss₁ / x + loss₂ / x) := by
    push_cast
    ring
  refine ⟨_, refines₁.pair refines₂, fair.mono (by rw [split]; linarith [fair₁.nonneg, fair₂.nonneg]), fun θ pos large => ?_⟩
  have lists := ((honest₁ θ pos large).hasShortLists_withSide (separates₁.of_level large) fair₂ pos).pair
    ((honest₂ θ pos large).hasShortLists_withSide (separates₂.of_level large) fair₁ pos)
  refine (lists.noFalseWinner (refines₁.pair refines₂) fair pos).mono (by positivity) fun _ => ?_
  have pruning (a b : ℝ) : 2 / (θ / 8) * (2 / (θ / 8)) * (4 * (a + b)) / (θ / 2) ^ 2 = 4096 * (a / θ ^ 4 + b / θ ^ 4) := by
    field_simp
    ring
  have nonneg (loss : ℕ) : (0 : ℝ) ≤ loss / (θ ^ 4 * 2 ^ g) := by positivity
  rw [pruning, split, mul_div_assoc 4096, mul_div_assoc 4096]
  linarith [chebyshev_error_le loss₁ g pos, chebyshev_error_le loss₂ g pos, nonneg loss₁, nonneg loss₂]

end Pairs

/-! ## Subsets -/

/-- Hash `z` as `f z` is hashed. -/
@[reducible] def comap (h : RandomHash Ω) (f : Ω' → Ω) : RandomHash Ω' :=
  ⟨h.Key, h.Value, h.keys, fun ω z => h.hash ω (f z)⟩

/-- Let the voters abstain unless their class meets the range of `f`. Then no position outside that range is popular. -/
theorem NoFalseWinner.comap {coarse fine : RandomHash Ω} {sample : fine.Key → Law coarse.Key} {θ θ' ε : ℝ}
    (honest : coarse.NoFalseWinner fine sample θ θ' ε) (f : Ω' → Ω)
    (far : ∀ z, (∀ z', f z' ≠ z) → (coarse.keys.pr fun ω => ∃ z', coarse.hash ω (f z') = coarse.hash ω z) < θ') :
    (coarse.comap f).NoFalseWinner (fine.comap f) sample θ θ' ε := by
  intro Φ
  let Ψ : coarse.Voter := fun ω => (Φ ω).map fun v => if ∃ z', some (coarse.hash ω (f z')) = v then v else none
  have votes (ω : coarse.Key) (z : Ω) : (Ψ ω).pr (· = some (coarse.hash ω z)) =
      (Φ ω).pr fun v => (∃ z', coarse.hash ω (f z') = coarse.hash ω z) ∧ v = some (coarse.hash ω z) :=
    (Φ ω).pr_congr fun v => by by_cases vote : v = some (coarse.hash ω z) <;> simp [vote]
  have inside (μ : Law coarse.Key) (z : Ω') : coarse.share Ψ μ (f z) = (coarse.comap f).share Φ μ z :=
    μ.ex_congr fun ω => (votes ω (f z)).trans (Law.pr_congr _ fun v => and_iff_right ⟨z, rfl⟩)
  have outside (z : Ω) (new : ∀ z', f z' ≠ z) : coarse.share Ψ coarse.keys z < θ' :=
    lt_of_le_of_lt (Law.ex_mono _ fun ω =>
      (votes ω z).trans_le ((Law.pr_mono _ fun _ both => both.1).trans_eq ((Φ ω).ex_const _))) (far z new)
  refine (Law.pr_mono _ fun ω' => mt fun genuine u wins => ?_).trans (honest Ψ)
  obtain ⟨z, same, popular⟩ := genuine (f u) (wins.trans_eq (inside _ u).symm)
  obtain ⟨z', rfl⟩ : ∃ z', f z' = z := by
    by_contra! new
    exact (outside z new).not_ge popular
  exact ⟨z', same, popular.trans_eq (inside _ z')⟩

/-- So two levels stay nested on the range of `f`, if the class of any other position rarely meets that range. -/
theorem Nested.comap {coarse fine : RandomHash Ω} {j g loss : ℕ} (nested : coarse.Nested fine j g loss) (f : Ω' → Ω)
    (far : ∀ z, (∀ z', f z' ≠ z) → (coarse.keys.pr fun ω => ∃ z', coarse.hash ω (f z') = coarse.hash ω z) ≤ 100 / 2 ^ j) :
    (coarse.comap f).Nested (fine.comap f) j g loss := by
  obtain ⟨sample, refines, fair, honest⟩ := nested
  refine ⟨sample, fun ω' ω mem z z' => refines ω' ω mem (f z) (f z'), fair, fun θ pos large => ?_⟩
  refine (honest θ pos large).comap f fun z new => ?_
  rcases le_or_gt θ 2 with small | big
  · have : 100 / 2 ^ j ≤ θ ^ 2 / 100 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith [far z new, mul_le_mul_of_nonneg_left small pos.le]
  · exact (Law.pr_le_one _ _).trans_lt (by linarith)

end RandomHash

/-! ## The resulting towers -/

/-- The tower on tuples of positions. The rows of a matrix are such a tuple. -/
@[reducible] def Tower.tuples (T : Tower Ω) (r : ℕ) : Tower (Fin r → Ω) where
  level j := (T.level j).tuples r
  height := T.height
  loss := 65 * (r + 1) * T.loss
  separates j low := (T.separates j low).tuples r
  nested j j' g gap apart low := (T.nested j j' g gap apart low).tuples (T.separates j (by omega)) r

/-- The product of two towers. -/
@[reducible] def Tower.pair (T₁ : Tower Ω₁) (T₂ : Tower Ω₂) : Tower (Ω₁ × Ω₂) where
  level j := (T₁.level j).pair (T₂.level j)
  height := min T₁.height T₂.height
  loss := 10000 * (T₁.loss + T₂.loss)
  separates j low := (T₁.separates j (by omega)).pair (T₂.separates j (by omega))
  nested j j' g gap apart low := (T₁.nested j j' g gap apart (by omega)).pair (T₂.nested j j' g gap apart (by omega))
    (T₁.separates j (by omega)) (T₂.separates j (by omega))

/-- A tower restricts to a subset of its positions, provided that the class of any other position rarely meets the subset. -/
@[reducible] def Tower.restrict (T : Tower Ω) (f : Ω' → Ω) (inj : f.Injective)
    (far : ∀ j ≤ T.height, ∀ z, (∀ z', f z' ≠ z) →
      ((T.level j).keys.pr fun ω => ∃ z', (T.level j).hash ω (f z') = (T.level j).hash ω z) ≤ 100 / 2 ^ j) : Tower Ω' where
  level j := (T.level j).comap f
  height := T.height
  loss := T.loss
  separates j low z z' ne := T.separates j low (f z) (f z') (inj.ne ne)
  nested j j' g gap apart low := (T.nested j j' g gap apart low).comap f (far j (by omega))

end OneWayActions
