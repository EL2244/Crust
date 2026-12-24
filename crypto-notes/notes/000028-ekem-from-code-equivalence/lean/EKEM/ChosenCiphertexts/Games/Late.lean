import EKEM.ChosenCiphertexts.Games.Ideal

/-! # Programming a page only when its challenge is used (Step 1)

Each challenge gets a page of its own, which is written into the hash function at the pair of its message. It makes
little difference if that happens only once the challenge is requested, because until then the attacker can guess
neither its message nor its tag. -/

noncomputable section
namespace EKEM

attribute [local irreducible] first

set_option exponentiation.threshold 2000

theorem pr_message_le {E : Message → Prop} (unique : ∀ K K', E K → E K' → K' = K) :
    (unif Message).pr E ≤ 1 / 2 ^ 515 := by
  by_cases h : ∃ K, E K
  · obtain ⟨K, hK⟩ := h
    refine (Law.pr_mono _ fun K' => unique K K' hK).trans ?_
    rw [pr_unif_eq, Fintype.card_fun, card_F, Fintype.card_fin, κ_eq]
    norm_num
  · rw [Law.pr_eq_zero _ (not_exists.1 h)]
    positivity

theorem pr_messages_collide {U : ℕ} (hU : U ≤ 2 ^ 32) :
    (unif (Index U → Draw)).pr (fun d => ¬ Function.Injective fun c => (d c).1) ≤ 1 / 2 ^ 336 := by
  have messages : law (fun (d : Index U → Draw) c => (d c).1) = unif _ := by
    rw [law_pi_eq_pi fun _ (d : Draw) => d.1, law_fst fun K : Message => K, law_id, ← unif_pi]
  refine (pr_unif_comp messages (¬ Function.Injective ·)).trans_le (pr_not_injective.trans ?_)
  rw [Fintype.card_fun, card_F, Fintype.card_fin, κ_eq]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (card_index hU) 2) (by positivity)).trans ?_
  norm_num

namespace Keys
variable {U Q : ℕ} (k : Keys U) (A : Attacker Q) (b : Bool) (T : Pair → Page) (ω : Index U → Draw × Page)

/-- The pages `T`, with those of the challenges in `S` written in. -/
def programmed (S : Index U → Prop) (p : Pair) : Page :=
  (solution fun P => ∃ c, S c ∧ k.pair c.1 (ω c).1.1 = p ∧ (ω c).2 = P).getD (T p)

/-- The game in which all the challenges are programmed from the start. -/
def earlyGame : World :=
  gameWorld (fun _ => withPages k.base (k.programmed T ω fun _ => True)) (fun c => k.challenge b c.1 (ω c).1 (ω c).2)
    (k.decaps always (fun c => (ω c).1.1) (k.programmed T ω fun _ => True))

/-- The game in which only the used ones are. Decapsulation never reads their pages. -/
def lateGame : World :=
  gameWorld (fun s => withPages k.base (k.programmed T ω s.Used)) (fun c => k.challenge b c.1 (ω c).1 (ω c).2)
    (k.decaps always (fun c => (ω c).1.1) T)

theorem programmed_cases (S : Index U → Prop) (p : Pair) :
    (∃ c, S c ∧ k.pair c.1 (ω c).1.1 = p ∧ (ω c).2 = k.programmed T ω S p) ∨
      (∀ c, S c → k.pair c.1 (ω c).1.1 ≠ p) ∧ k.programmed T ω S p = T p := by
  unfold programmed
  cases h : solution fun P => ∃ c, S c ∧ k.pair c.1 (ω c).1.1 = p ∧ (ω c).2 = P with
  | none => exact .inr ⟨fun c hc eq => solution_eq_none.1 h _ ⟨c, hc, eq, rfl⟩, rfl⟩
  | some P => exact .inl (solution_spec (a := P) h)

theorem ex_game_eq_early {d : Index U → Draw} (inj : Function.Injective fun c => (d c).1) :
    (unif (Pair → Page)).ex (fun T => A.prob (k.game b always d T)) =
      (unif (Pair → Page)).ex fun T => (unif (Index U → Page)).ex fun P =>
        A.prob (k.earlyGame b T fun c => (d c, P c)) := by
  have pairs : Function.Injective fun c : Index U => k.pair c.1 (d c).1 := fun _ _ h => inj (PublicKey.pair_inj h).2
  rw [← ex_unif_comp (law_extend pairs), ex_unif_pair]
  refine Law.ex_congr _ fun T => Law.ex_congr _ fun P => ?_
  have same : k.programmed T (fun c => (d c, P c)) (fun _ => True) =
      Function.extend (fun c => k.pair c.1 (d c).1) P T := by
    funext p
    obtain ⟨c, -, rfl, eq⟩ | ⟨none, eq⟩ := k.programmed_cases T (fun c => (d c, P c)) (fun _ => True) p
    · exact eq.symm.trans (pairs.extend_apply P T c).symm
    · exact eq.trans (Function.extend_apply' _ _ _ fun ⟨c, h⟩ => none c trivial h).symm
  simp only [earlyGame, game, same, fun c => show Function.extend _ P T (k.pair c.1 (d c).1) =
    _ from pairs.extend_apply P T c]

/-- The question `x` contains the message or the tag of the challenge `e` under key `i`, or the tag that its page
replaces. -/
def Guesses (x : List Bool) (i : Fin U) (e : Draw × Page) : Prop :=
  (k.pair i e.1.1 = pairAt x ∨ (T (k.pair i e.1.1)).tag.1 = headOf (x.drop 32)) ∨ e.2.tag.1 = headOf (x.drop 32)

/-- The questions that guess an unused challenge. -/
def guesses : Marks := fun s _ x => ∃ c, ¬ s.Used c ∧ k.Guesses T x c.1 (ω c)

theorem early_agree_late : (k.earlyGame b T ω).AgreeOff (k.lateGame b T ω) (k.guesses T ω) := by
  refine fun s kind x unmarked => gameWorld_response (fun _ => withPages_congr _ ?_) (fun _ _ _ => rfl) fun _ i _ => ?_
  · refine congrArg (fun P => (solution P).getD _) (funext fun P => propext (exists_congr fun c => ?_))
    exact and_congr_left fun h => iff_of_true trivial (by_contra fun unused => unmarked ⟨c, unused, .inl (.inl h.1)⟩)
  refine congrArg solution (funext fun key => propext (exists_congr fun K => and_congr_right fun fresh => ?_))
  obtain ⟨c, -, pair, page⟩ | ⟨-, same⟩ := k.programmed_cases T ω (fun _ => True) (k.pair i K)
  · obtain rfl := k.distinct (PublicKey.pair_inj pair).1
    obtain rfl := (PublicKey.pair_inj pair).2
    have unused : ¬ s.Used c := fun used => fresh c.2 used rfl
    exact iff_of_false (fun h => unmarked ⟨c, unused, .inr (page ▸ (k.honest _).headOf_eq h.1)⟩)
      fun h => unmarked ⟨c, unused, .inl (.inr ((k.honest _).headOf_eq h.1))⟩
  · rw [same]

theorem lateGame_known (s : Record) (kind : Option Query) (x : List Bool) (ω) (ω')
    (h : ω' ∈ ((s.next kind x).redraw ω).support) :
    (k.lateGame b T ω').response s kind x = (k.lateGame b T ω).response s kind x := by
  have same {c} (used : s.Used c) : ω' c = ω c := Record.eq_of_mem_redraw h (used.next kind x)
  refine gameWorld_response (fun _ => withPages_congr _ ?_) ?_ fun _ i _ => ?_
  · exact congrArg (fun P => (solution P).getD _) <| funext fun P => propext <|
      exists_congr fun c => and_congr_right fun used => by rw [same used]
  · rintro rfl c asked
    rw [Record.eq_of_mem_redraw h ((Record.used_next asked).2 (.inl rfl))]
  · simp +contextual only [decaps, same]

variable {T}

theorem pr_guesses_le (distinct : ∀ id, DistinctTags T id) (x : List Bool) (i : Fin U) :
    (unif (Draw × Page)).pr (k.Guesses T x i) ≤ 1 / 2 ^ 513 := by
  have message (E : Message → Prop) : (unif (Draw × Page)).pr (E ·.1.1) = (unif Message).pr E :=
    (pr_unif_fst fun d : Draw => E d.1).trans (pr_unif_fst E)
  have head (E : Chunk 1648 → Prop) : (unif (Draw × Page)).pr (E ·.2.tag.1) = (unif (Chunk 1648)).pr E :=
    (pr_unif_snd fun P : Page => E P.tag.1).trans <| (pr_unif_snd fun P : Tag × _ => E P.1.1).trans <|
      (pr_unif_fst fun t : Tag => E t.1).trans (pr_unif_fst E)
  calc _ ≤ (1 / 2 ^ 515 + 1 / 2 ^ 515 + 1 / 2 ^ 1648 : ℝ) := by
        refine (Law.pr_or_le ..).trans (add_le_add ((Law.pr_or_le ..).trans (add_le_add ?_ ?_)) ?_)
        · exact (message (k.pair i · = _)).trans_le (pr_message_le fun _ _ h h' =>
            (PublicKey.pair_inj (h'.trans h.symm)).2)
        · exact (message fun K => (T (k.pair i K)).tag.1 = _).trans_le
            (pr_message_le fun _ _ h h' => (distinct _).message_eq (h'.trans h.symm))
        · exact ((head (· = _)).trans (Chunk.pr_eq _)).le
    _ ≤ _ := by norm_num

theorem close_early_late (hU : U ≤ 2 ^ 32) (distinct : ∀ id, DistinctTags T id) :
    |(unif _).ex (fun ω => A.prob (k.earlyGame b T ω)) - (unif _).ex fun ω => A.prob (k.lateGame b T ω)| ≤
      Q / 2 ^ 199 := by
  have rare (s : Record) (kind x ω) : (s.redraw ω).pr (k.guesses T · s kind x) ≤ 1 / 2 ^ 449 := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ 513) fun c => ?_).trans ?_
    · by_cases used : s.Used c
      · rw [Law.pr_eq_zero _ fun _ h => h.1 used]
        positivity
      · exact (Law.pr_mono _ fun _ h => h.2).trans ((Record.ex_redraw used _).trans_le (k.pr_guesses_le distinct x c.1))
    · exact (mul_le_mul_of_nonneg_right (card_index hU) (by positivity)).trans (by norm_num)
  have light := A.tree.ex_weight_le (Z := noMarks) [] Record.redraw (by positivity) Record.redraw_bind
    (k.lateGame_known b T) rare A.asks default A.start
  rw [Record.redraw_nil, A.normSq_start, mul_one] at light
  refine (A.close _ (k.lateGame b T) (k.guesses T) (fun ω _ => ⟨k.early_agree_late b T ω, fun _ _ _ _ => rfl⟩) light
    (l := 1 / 2 ^ 200) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (by norm_num) Q.cast_nonneg).trans_eq (mul_one_div ..)

theorem close_late (hU : U ≤ 2 ^ 32) :
    |(unif _).ex (fun d => (unif _).ex fun T => A.prob (k.game b always d T)) -
      (unif _).ex fun T => (unif _).ex fun ω => A.prob (k.lateGame b T ω)| ≤
        1 / 2 ^ 336 + (Q / 2 ^ 199 + 1 / 2 ^ 336) := by
  have mem {α : Type} (μ : Law α) (W : α → World) := ex_mem_unit μ fun a => A.prob_mem (W a)
  refine (abs_sub_le _ ((unif _).ex fun T => (unif _).ex fun ω => A.prob (k.earlyGame b T ω)) _).trans
    (add_le_add ?_ ?_)
  · have split (T) := (ex_unif_equiv (Equiv.arrowProdEquivProdArrow (Index U) (fun _ => Draw) fun _ => Page).symm
      fun ω => A.prob (k.earlyGame b T ω)).symm.trans (ex_unif_pair _)
    simp only [split]
    rw [Law.ex_comm (unif (Pair → Page))]
    refine (abs_ex_sub_le_add_pr _ (fun _ => mem ..) (fun _ => ex_mem_unit _ fun _ => mem ..) le_rfl fun d inj =>
      abs_nonpos_iff.2 (sub_eq_zero.2 (k.ex_game_eq_early A b inj))).trans ?_
    rw [zero_add]
    exact pr_messages_collide hU
  · exact (abs_ex_sub_le_add_pr _ (fun _ => mem ..) (fun _ => mem ..) (by positivity)
      fun T => k.close_early_late A b hU).trans (add_le_add le_rfl pr_not_allDistinct)

end Keys

end EKEM
