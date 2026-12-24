import ShortCollisions.ShortMessages.Funnels
import ShortCollisions.ShortMessages.Predictions
import ShortCollisions.ShortMessages.Parlays

/-!
# A few runs cannot widen a funnel by much

Two runs have fewer than one pair of recent edges that meet, on average. So the predictions of `n ≈ 2 lg r` such pairs, in any two
runs, have total weight at most one. Once they are spoiled, `2 n k²` edges account for all the meetings among any `k` runs.
-/

noncomputable section
namespace ShortCollisions.MD.Short.Stage
open Fintype

variable {V Block α : Type} [Fintype V] {r T B : ℕ} {A : ℝ}

/-- What is left of the old edges after the earlier stages. It has no funnels. -/
structure OldGraph (st : Stage V Block α r T) (B : ℕ) (A : ℝ) where
  kept : (V × Block → V) → V × Block → Prop
  old : ∀ H x, kept H x → st.Old H x
  determined : ∀ H H', (∀ x, st.Old H x → H' x = H x) → kept H' = kept H
  few : ∀ H, FewAncestors H (kept H) B A

namespace OldGraph
variable {st : Stage V Block α r T} (G : st.OldGraph B A)

/-- The old graph together with the recent edges of the runs `Γ`, except those in `X`. -/
def add (X : V × Block → Prop) (Γ : Fin r → Prop) (H : V × Block → V) (x : V × Block) : Prop :=
  G.kept H x ∨ ¬st.Old H x ∧ ¬X x ∧ ∃ ρ, Γ ρ ∧ (st.runs ρ).Asks H T x

/-- A guess at one meeting in two runs: an earlier and a later position, and the old query whose answer is the common descendant,
or `none` if the two answers are equal. -/
abbrev Guess (r T : ℕ) : Type := (Bool → Fin 2 × Fin T) × Option (Fin r × Fin T)

/-- The targets of a guess, for its earlier (`false`) and its later (`true`) answer. Either both answers are ancestors of the answer to
the old query, or the earlier one is free and the later one equals it. -/
def meetingTarget (seq : Fin 2 → Fin r) (pos : Bool → Fin 2 × Fin T) (H : V × Block → V) (y : V) :
    Option (Fin r × Fin T) → Bool → Prop
  | some p, _ => p.1 < st.r' ∧ Reaches H (G.kept H) B y (H ((st.runs p.1).query H p.2))
  | none, false => True
  | none, true => toLex (pos false) < toLex (pos true) ∧ y = H (st.edgeAt seq H (pos false))

/-- Bounds on the sizes of those targets. -/
def meetingSize (N A : ℝ) : Option (Fin r × Fin T) → Bool → ℝ
  | some _, _ => A
  | none, false => N
  | none, true => 1

/-- The predictions of `n` meetings in two runs. -/
def meetings [Nonempty V] (n : ℕ) (j : (Fin 2 → Fin r) × (Fin n → Guess r T)) : st.Prediction 2 (Fin n × Bool) where
  seq := j.1
  pos i := (j.2 i.1).1 i.2
  target i H y := G.meetingTarget j.1 (j.2 i.1).1 H y (j.2 i.1).2 i.2
  size i := meetingSize (card V) A (j.2 i.1).2 i.2
  fair := by
    rintro ⟨i, b⟩ H H' agree
    have old (x) (h : st.Old H x) := agree x (.inl h)
    ext y
    dsimp only at agree ⊢
    rcases (j.2 i).2 with _ | p
    · cases b
      exacts [Iff.rfl, and_congr_right fun before => by rw [answer_eq agree before]]
    · exact and_congr_right fun h => by
        rw [G.determined H H' old, reaches_congr fun x hx => old x (G.old H x hx), old_answer_eq old h]
  small := by
    rintro ⟨i, b⟩ H
    dsimp only
    rcases (j.2 i).2 with _ | p
    · cases b
      exacts [count_le_card _, count_le_one fun y y' h h' => h.2.trans h'.2.symm]
    · exact (count_mono fun _ h => h.2).trans (G.few H _)

variable [Nonempty V]

/-- The guesses at one meeting have total weight at most one half, so `n` meetings pay for the `r²` choices of two runs. -/
theorem meetings_weight {n : ℕ} (birthday : 40 * (T : ℝ) ^ 2 ≤ card V) (sparse : 4 * (r * T) * A ^ 2 ≤ card V)
    (many : (r : ℝ) ^ 2 ≤ 2 ^ n) : ∑ j, (G.meetings n j).weight ≤ 1 := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  let one (g : Guess r T) : ℝ := ∏ b, 2 * (meetingSize (card V) A g.2 b / card V)
  have total : ∑ g, one g = 4 * (T ^ 2 / card V) * (4 + 4 * (r * T) * A ^ 2 / card V) := by
    simp only [one, sum_prod_type (f := fun g : Guess r T => _), sum_option, prod_bool, meetingSize, Finset.sum_const,
      Finset.card_univ, card_fun, card_prod, card_fin, card_bool, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have half : ∑ g, one g ≤ 1 / 2 := by
    have h₁ : (T : ℝ) ^ 2 / card V ≤ 1 / 40 := by rw [div_le_iff₀ pos]; linarith
    have h₂ := (div_le_one pos).2 sparse
    calc _ ≤ 4 * (1 / 40) * (4 + 1 : ℝ) := by rw [total]; gcongr
      _ = _ := by norm_num
  calc ∑ j, (G.meetings n j).weight = ∑ _seq : Fin 2 → Fin r, ∑ g : Fin n → Guess r T, ∏ i, one (g i) := by
        rw [sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun g _ => prod_prod_type _
    _ = r ^ 2 * (∑ g, one g) ^ n := by rw [← sum_pow one n]; simp
    _ ≤ 2 ^ n * (1 / 2) ^ n := by
        have : 0 ≤ ∑ g, one g := by rw [total]; positivity
        gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

variable {G} {H : V × Block → V} {X : V × Block → Prop} {n : ℕ}

omit [Nonempty V] in
/-- Every meeting can be guessed. -/
theorem exists_guess {seq : Fin 2 → Fin r} (e : Bool → V × Block) (meet : Meet H (G.kept H) B (e false) (e true))
    (recent : ∀ b, ¬st.Old H (e b)) (asks : ∀ b, ∃ j, (st.runs (seq j)).Asks H T (e b)) :
    ∃ g : Guess r T, g.1 false ≠ g.1 true ∧ ∀ b, (∃ b', st.edgeAt seq H (g.1 b) = e b') ∧
      ¬st.Seen seq H (g.1 b) (st.edgeAt seq H (g.1 b)) ∧ G.meetingTarget seq g.1 H (H (st.edgeAt seq H (g.1 b))) g.2 b := by
  -- Take the first queries to the two edges, and put them in order.
  obtain ⟨pos, before, meet, spec⟩ : ∃ pos : Bool → Fin 2 × Fin T, toLex (pos false) < toLex (pos true) ∧
      Meet H (G.kept H) B (st.edgeAt seq H (pos false)) (st.edgeAt seq H (pos true)) ∧
      ∀ b, (∃ b', st.edgeAt seq H (pos b) = e b') ∧ ¬st.Seen seq H (pos b) (st.edgeAt seq H (pos b)) := by
    choose pos edge first using fun b => exists_first (seq := seq) (recent b) (asks b).choose_spec
    have spec (b) : (∃ b', st.edgeAt seq H (pos b) = e b') ∧ ¬st.Seen seq H (pos b) (st.edgeAt seq H (pos b)) :=
      ⟨⟨b, edge b⟩, (edge b).symm ▸ first b⟩
    rw [← edge, ← edge] at meet
    rcases (toLex.injective.ne fun h : pos false = pos true => meet.1 (by rw [h])).lt_or_gt with before | before
    exacts [⟨pos, before, meet, spec⟩, ⟨fun b => pos !b, before, meet.symm, fun b => spec !b⟩]
  obtain ⟨ne, v, reach, reach'⟩ := meet
  have distinct : pos false ≠ pos true := fun h => ne (by rw [h])
  -- The common descendant is the head of an old edge, or else it is the head of both edges.
  by_cases head : ∃ x, G.kept H x ∧ H x = v
  · obtain ⟨x, kept, rfl⟩ := head
    obtain ⟨ρ, old, t, lt, rfl⟩ := G.old H x kept
    exact ⟨(pos, some (ρ, ⟨t, lt⟩)), distinct, fun b => ⟨(spec b).1, (spec b).2, old, by cases b <;> assumption⟩⟩
  · refine ⟨(pos, none), distinct, fun b => ⟨(spec b).1, (spec b).2, ?_⟩⟩
    cases b
    exacts [trivial, ⟨before, (reach'.eq_or_head.resolve_right head).trans (reach.eq_or_head.resolve_right head).symm⟩]

variable [Fintype Block]

/-- Once the predictions are spoiled, `2 n` edges account for all the meetings in two runs. -/
theorem exists_cover (hits : Hits (G.meetings n) H X) (seq : Fin 2 → Fin r) : ∃ Y : V × Block → Prop, count Y ≤ 2 * n ∧
    ∀ e : Bool → V × Block, Meet H (G.kept H) B (e false) (e true) →
      (∀ b, ¬st.Old H (e b) ∧ ¬X (e b) ∧ ∃ j, (st.runs (seq j)).Asks H T (e b)) → ∃ b, Y (e b) := by
  -- Take the edges of a maximal family of disjoint pairs that meet.
  obtain ⟨pairs, good, disjoint, maximal⟩ := exists_maximal_packing (fun e : Bool → V × Block =>
    Meet H (G.kept H) B (e false) (e true) ∧ ∀ b, ¬st.Old H (e b) ∧ ¬X (e b) ∧ ∃ j, (st.runs (seq j)).Asks H T (e b)) fun e => e
  -- With `n` such pairs we would have a correct prediction that `X` misses.
  have few : pairs.card ≤ n := not_lt.1 fun many => by
    obtain ⟨pick⟩ : Nonempty (Fin n ↪ pairs) := Function.Embedding.nonempty_of_card_le (by simpa using many.le)
    choose g distinct spec using fun i => exists_guess (G := G) (seq := seq) (pick i).1 (good _ (pick i).2).1
      (fun b => ((good _ (pick i).2).2 b).1) fun b => ((good _ (pick i).2).2 b).2.2
    have inj : Function.Injective fun i : Fin n × Bool => (g i.1).1 i.2 := by
      rintro ⟨i, b⟩ ⟨i', b'⟩ (same : (g i).1 b = (g i').1 b')
      obtain ⟨c, e⟩ := (spec i b).1
      obtain ⟨c', e'⟩ := (spec i' b').1
      obtain rfl := pick.injective (Subtype.ext (disjoint _ (pick i).2 _ (pick i').2 c c' (by rw [← e, ← e', same])))
      cases b <;> cases b'
      exacts [rfl, (distinct i same).elim, (distinct i same.symm).elim, rfl]
    obtain ⟨⟨i, b⟩, deleted⟩ := hits (seq, g) ⟨inj, fun i => (spec i.1 i.2).2.1, fun i => (spec i.1 i.2).2.2⟩
    obtain ⟨c, e⟩ := (spec i b).1
    exact ((good _ (pick i).2).2 c).2.1 (e ▸ deleted)
  refine ⟨fun x => ∃ e ∈ pairs, ∃ b, x = e b, ?_, fun e meet h => ?_⟩
  · refine (count_le_mul (q := (· ∈ pairs)) (fun _ h => h) fun e _ => count_le_card_of_surj e fun _ h => h).trans ?_
    rw [count_mem, card_bool]
    exact_mod_cast (by omega : pairs.card * 2 ≤ 2 * n)
  · obtain ⟨e', mem, b, b', same⟩ := maximal e ⟨meet, h⟩
    exact ⟨b, e', mem, b', same⟩

/-- **Any `k` runs multiply the number of ancestors by at most `(1 + 2 n k²) (B + 1)`.** -/
theorem few_runs (hits : Hits (G.meetings n) H X) {k : ℕ} (Γ : Fin r → Prop) (small : count Γ ≤ k) :
    FewAncestors H (G.add X Γ H) B ((1 + 2 * n * k ^ 2) * ((B + 1) * A)) := by
  choose cover size covers using fun ρ ρ' : Fin r => exists_cover hits ![ρ, ρ']
  let Y (x : V × Block) : Prop := ∃ ρ, Γ ρ ∧ ∃ ρ', Γ ρ' ∧ cover ρ ρ' x
  have hA : 0 ≤ A := (count_nonneg _).trans (G.few H (Classical.arbitrary V))
  have total : count Y ≤ 2 * n * k ^ 2 :=
    calc count Y ≤ count Γ * (count Γ * (2 * n)) :=
          count_le_mul (fun _ h => h) fun ρ _ => count_le_mul (fun _ h => h) fun ρ' _ => size ρ ρ'
      _ ≤ k * (k * (2 * n)) := by have := count_nonneg Γ; gcongr
      _ = _ := by ring
  -- Without the edges `Y` nothing meets. Then put those edges back.
  have rest : FewAncestors H (fun x => G.add X Γ H x ∧ ¬Y x) B ((B + 1) * A) := (G.few H).of_no_meeting fun e e' h h' meet => by
    obtain ⟨recent, undeleted, ρ, hρ, asks⟩ := h.1.1.resolve_left h.2
    obtain ⟨recent', undeleted', ρ', hρ', asks'⟩ := h'.1.1.resolve_left h'.2
    obtain ⟨_ | _, covered⟩ := covers ρ ρ' (fun b => bif b then e' else e) meet
      (Bool.forall_bool.2 ⟨⟨recent, undeleted, 0, asks⟩, recent', undeleted', 1, asks'⟩)
    exacts [h.1.2 ⟨ρ, hρ, ρ', hρ', covered⟩, h'.1.2 ⟨ρ, hρ, ρ', hρ', covered⟩]
  exact (rest.add_edges (G := G.add X Γ H) (Y := Y) fun x h => or_iff_not_imp_right.2 fun h' => ⟨h, h'⟩).mono (fun _ h => h)
    (by gcongr)

end OldGraph
end ShortCollisions.MD.Short.Stage
