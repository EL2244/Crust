import EKEX.Run.Simulations
import EKEX.Run.HybridRules

/-! # The rounds show nothing but the values

In the *ideal* rounds Alice always commits afresh and Bob follows a script that is independent of his coin (in eKEX he only
adds), but the values are those of the real rounds. No observer
can tell the difference, even one who is given the opening of the last commitment.

Because that opening is shown, the proof is a plain induction. If the rounds so far look ideal, the observer can play the next
round herself. So we may suppose that it starts from a fresh commitment, and it is enough to treat one round: first Bob's
mask, then Alice's. -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
variable {S : Schedule} {r : ℕ} {p : ℕ} [Modulus p] {O : Observers} {T τ ε : ℝ}

variable (S r O T τ ε) in
/-- Bob's mask in round `r` hides whether he applied `M` or `M'` to the value. -/
def HidesTurn (M M' : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) : Prop :=
  O.Indist T τ ε (S.turnedPair r M) (S.turnedPair r M')

theorem roundLaw_eq : S.roundLaw r p = (randomCode p _ (S.hullDim r)).map (ofHull (S.excess r)) := by
  simp only [roundLaw, codeLaw, Fintype.card_sum, Fintype.card_fin]; rfl

/-- A masked code looks like a new one, even to an observer who knows both openings. -/
theorem Sized.mask_hides (sized : S.Sized r) (hides : O.HidesOrigin p T τ ε (S.length r) (S.hullDim r) S.marked) (w w') :
    O.Indist (T - overhead) τ ε (S.maskedPair r p w w') ((S.roundLaw r p).prod (S.roundLaw r p)) := by
  have := prepared (hides (S.Coord r) (Finset.univ.disjSum ∅) (by simp [length]) (by simp))
    (sized.cheap_flips (signsAfter _ w) (signsAfter _ w')) (sub_add_cancel T _).le
  refine (congrArg₂ (O.Indist _ τ ε) ?_ ?_).mp this
  · rw [maskedPair_eq, roundLaw_eq]
    simp -implicitDefEqProofs only [Law.bind_bind, Law.map_bind, ofHull_restrict, Law.bind_pure_comp, Law.bind_map, Law.map_map]
  · refine Eq.trans ?_ (congrArg₂ Law.prod (codeLaw_flip (signsAfter _ w)) (codeLaw_flip (signsAfter _ w')))
    rw [show codeLaw p (S.Coord r) _ = _ from roundLaw_eq]; rfl

/-- The wide code after Bob's mask is uniform, and determines the one before. -/
theorem wideLaw_masked {X : Type} {M : Matrix _ _ (ZMod p)} (permutes : ∃ t, S.wideTurn r M = signed t) (g : Signed (S.Wide r))
    (f : Code p (S.Wide r) → Code p (S.Wide r) → X) : ∃ G : Signed (S.Wide r),
      ((S.wideLaw r p).map fun Y => f Y (push (S.wideTurn r M) (push (signed g) Y))) =
        (S.wideLaw r p).map fun Y => f ((Run.flip G.2 Y).restrict G.1.symm) Y := by
  obtain ⟨G, both⟩ : ∃ G, S.wideTurn r M ∘ₗ signed g = signed G :=
    have ⟨t, e⟩ := permutes
    ⟨(g.1 * t.1, fun i => t.2 i ^^ g.2 (t.1 i)), LinearMap.ext fun z => by ext; simp [e, sign_xor, mul_assoc]⟩
  refine ⟨G, ?_⟩
  conv_rhs => rw [wideLaw, ← codeLaw_flip G.2, ← codeLaw_restrict G.1]
  simp only [push_push, both]
  simp -implicitDefEqProofs only [Law.map_map, Run.flip_flip, restrict_symm, push_signed, wideLaw]

/-- If the wide code was drawn backwards from `C`, then `C` is the code that Alice masks. -/
theorem Steps.relayed_tell (steps : S.Steps r) {C : Code p (S.Coord (r + 1))} {Y} (drawn : Y ∈ (S.unrelay r C).support)
    (z) (v c : Fin S.marked → ZMod p) (w Y₀) :
    S.relayed r c (steps.tell z (opening v w) Y₀ Y).2 = S.remask (r + 1) (C, opening (v + c) w) := by
  obtain ⟨Z, hZ, hY⟩ := Law.mem_support_bind.1 drawn
  have code : (push (S.merge r) Y).restrict Sum.inr = C := by
    obtain ⟨ω, rfl⟩ := mem_support_law.1 hY
    rw [restrict_push_merge, reduce_lift, restrict_unpuncture hZ]
  exact congrArg (S.remask (r + 1)) (Prod.ext code (funext (Sum.rec (fun _ => rfl) fun _ => add_zero _)))

section round
variable (valid : S.Valid) (lt : r < S.last)
include valid lt

/-- **Bob's mask.** He might as well have reached the same value with another turn. -/
theorem Valid.bob_mask {M M'} (hides : S.HidesTurn r O T τ ε M M') {v c δ : Fin S.marked → ZMod p} (same : M *ᵥ v + c = M' *ᵥ v + δ) (w) :
    O.Indist (T - overhead) (τ + 8 * slip) ε (S.shown r M c (opening v w)) (S.shown r M' δ (opening v w)) := by
  have close := (valid.2.2 r lt).close_shown (p := p) (valid.2.1 r lt.le)
  refine nearby ?_ (close M c v w) (close M' δ v w)
  rw [same, Steps.shownFrom_eq, Steps.shownFrom_eq]
  exact wired _ fun w' _ => prepared hides (valid.cheap_tell lt ..) (sub_add_cancel T _).le

/-- Alice's mask, in a round that is drawn backwards from her code. -/
theorem Valid.relay_hides (hides : O.HidesOrigin p T τ ε (S.length (r + 1)) (S.hullDim (r + 1)) S.marked)
    (tell : Code p (S.Wide r) → S.Shown r p) (c v : Fin S.marked → ZMod p) (w)
    (relays : ∀ C, ∀ Y ∈ (S.unrelay r C).support, S.relayed r c (tell Y).2 = S.remask (r + 1) (C, opening v w))
    (cheap : ∀ y : S.Coord (r + 1) → ZMod p,
      Cheap fun x : Code p (S.Coord (r + 1)) × Code p (S.Coord (r + 1)) => (S.unrelay r x.1).map fun Y => (tell Y, x.2, y)) :
    O.Indist (T - 2 * overhead) τ ε
      ((((S.roundLaw (r + 1) p).bind (S.unrelay r)).map tell).bind fun t => (S.relayed r c t.2).map fun o => (t, o))
      ((((S.roundLaw (r + 1) p).bind (S.unrelay r)).map tell).bind fun t => (S.freshOpened (r + 1) v).map fun o => (t, o)) := by
  have := wired (unif _) fun w' _ =>
    prepared (T' := T - 2 * overhead) ((valid.2.1 _ lt).mask_hides hides w w') (cheap (opening v w')) (by linarith)
  refine (congrArg₂ (O.Indist _ τ ε) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp this
  · simp -implicitDefEqProofs only [maskedPair, Law.ex_bind, Law.ex_map, ex_law]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun C => ?_
    simp only [Law.ex_comm (unif _) (S.unrelay r C)]
    refine Law.ex_congr_support _ fun Y hY => ?_
    rw [relays C Y hY, remask_opening]
    simp -implicitDefEqProofs only [Law.ex_bind, ex_law]
  · simp -implicitDefEqProofs only [freshOpened, Law.ex_bind, Law.ex_map, Law.ex_prod]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun C => ?_
    simp only [Law.ex_comm (S.roundLaw (r + 1) p) (S.unrelay r C), Law.ex_comm (unif _) (S.unrelay r C)]

/-- **Alice's mask.** She might as well have committed afresh. -/
theorem Valid.alice_mask (hides : O.HidesOrigin p T τ ε (S.length (r + 1)) (S.hullDim (r + 1)) S.marked)
    {M : Matrix _ _ (ZMod p)} (permutes : ∃ t, S.wideTurn r M = signed t) (v δ c : Fin S.marked → ZMod p) (w) :
    O.Indist (T - 2 * overhead) (τ + 24 * slip) ε
      ((S.shown r M δ (opening v w)).bind fun t => (S.relayed r c t.2).map fun o => (t, o))
      ((S.shown r M δ (opening v w)).prod (S.freshOpened (r + 1) (M *ᵥ v + δ + c))) := by
  have steps := valid.2.2 r lt
  have close := steps.close_shown (valid.2.1 r lt.le) M δ v w
  rw [Law.prod]
  refine weaken (nearby (τ := τ + 8 * (slip + slip)) ?_ (close.bind_left _) (close.bind_left _)) le_rfl (by linarith) le_rfl
  rw [Steps.shownFrom, Law.bind_bind, Law.bind_bind]
  refine wired _ fun g _ => ?_
  -- With Bob's mask wired in, the masked wide code is uniform, and it can be drawn backwards from Alice's code.
  obtain ⟨w₁, signs⟩ : ∃ w₁, g.apply (opening (M *ᵥ v + δ) (S.keptSigns r w)) = opening (M *ᵥ v + δ) w₁ :=
    ⟨fun i => g.2 i ^^ S.keptSigns r w (g.1 i), by ext (_ | _) <;> simp [Mask.apply, opening, sign_xor]⟩
  obtain ⟨G, masked⟩ := wideLaw_masked permutes (S.wideMask r g) (steps.tell (opening v w) (opening (M *ᵥ v + δ) w₁))
  have back := steps.close_unrelay (p := p) (valid.2.1 _ lt)
  rw [signs, masked]
  exact nearby
    (valid.relay_hides lt hides _ c _ w₁ (fun _ _ drawn => steps.relayed_tell drawn ..) fun y => valid.cheap_unrelay lt _ _ y G)
    ((back.map _).symm.bind_left _) ((back.map _).symm.bind_left _)

end round

/-- What must be hidden for the scripts `σ`. Each bound is a pair (τ, ε), and is zero if there is nothing to hide. -/
structure Hidden (O : Observers) (T : ℝ) (σ : S.Scripts p) (ideal : BobScript p S.marked) (first : ℝ × ℝ) (his hers : ℕ → ℝ × ℝ) : Prop where
  blank : if σ.1.relays 0 then S.excess 0 < 0 ∧ O.HidesBlank p T first.1 first.2 S.marked (S.n 0) (S.hullDim 0) else first = 0
  bob : ∀ r < S.last, S.HidesTurn r O T (his r).1 (his r).2 (σ.2.turn r) (ideal.turn r)
  alice : ∀ r < S.last, if σ.1.relays (r + 1) then
    O.HidesOrigin p T (hers r).1 (hers r).2 (S.length (r + 1)) (S.hullDim (r + 1)) S.marked else hers r = 0

variable (S) (x : ℕ → Fin S.marked → ZMod p) (ideal : BobScript p S.marked)

def idealPast : ∀ r, Law (S.Past p r)
  | 0 => .pure ()
  | r + 1 => (idealPast r).bind fun past => (unif _).bind fun w =>
    (S.shown r (ideal.turn r) (ideal.shift r) (opening (x r) w)).bind (S.appendRound r past)

/-- The ideal rounds: the last commitment is independent of all before it. -/
def idealStage (r : ℕ) : Law (S.Stage r p) :=
  (S.idealPast x ideal r).bind fun past => (S.freshOpened r (x r)).bind (S.withBody r past)

variable {S x ideal} {σ : S.Scripts p} {blank : ℝ × ℝ} {bob alice : ℕ → ℝ × ℝ}
  (valid : S.Valid) (tells : Tells σ x ideal) (hidden : Hidden O T σ ideal blank bob alice)
include valid tells hidden

/-- **One round** after ideal ones looks ideal. -/
theorem Valid.round_hides (lt : r < S.last) :
    O.Indist (T - 3 * overhead) ((bob r + alice r).1 + 40 * slip) (bob r + alice r).2
      ((S.idealStage x ideal r).bind (S.advance r σ)) (S.idealStage x ideal (r + 1)) := by
  have := slip_pos
  simp -implicitDefEqProofs only [idealStage, idealPast, Law.bind_bind]
  refine wired _ fun past _ => ?_
  rw [freshOpened, Law.bind_bind]
  refine wired _ fun w _ => ?_
  have first := prepared (T' := T - 2 * overhead) (valid.bob_mask lt (hidden.bob r lt) (tells.changed r lt) w)
    (valid.cheap_next lt σ.1) (by linarith)
  have second : O.Indist (T - 2 * overhead) ((alice r).1 + 24 * slip) (alice r).2
      ((S.shown r (ideal.turn r) (ideal.shift r) (opening (x r) w)).bind fun t => (S.next r σ.1 t.2).map fun o => (t, o))
      ((S.shown r (ideal.turn r) (ideal.shift r) (opening (x r) w)).prod (S.freshOpened (r + 1) (x (r + 1)))) := by
    have hides := hidden.alice r lt
    unfold next
    split_ifs at hides ⊢ with relays
    · exact tells.relayed r lt relays ▸ valid.alice_mask lt hides (tells.permutes r) (x r) (ideal.shift r) (σ.1.value (r + 1)) w
    · rw [tells.fresh _ lt relays, hides]
      exact weaken (of_eq rfl) le_rfl (by simp [this.le]) le_rfl
  have both := prepared (T' := T - 3 * overhead) (chain first second) (valid.cheap_appendRound lt past) (by linarith)
  have close := Close.bind ((S.roundLaw r p).bind fun C => S.withBody r past (C, opening (x r) w))
    ((valid.2.1 _ lt).close_advance σ)
  have sum : 4 * slip + ((bob r).1 + 8 * slip + ((alice r).1 + 24 * slip)) ≤ (bob r).1 + (alice r).1 + 40 * slip := by linarith only [slip_pos]
  refine weaken (chain (of_close close) ((congrArg₂ (O.Indist _ _ _) (Law.ext' fun φ => ?_) ?_).mp both)) le_rfl sum (zero_add _).le
  swap
  · rw [Law.prod_bind]
    exact Law.bind_congr _ fun t => Law.bind_comm _ (S.appendRound r past t) fun o past' => S.withBody (r + 1) past' o
  simp -implicitDefEqProofs only [shown, appendRound, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun C => ?_
  simp only [Law.ex_comm (S.next r σ.1 _) (S.withBody r past _), Law.ex_comm (S.answer r _ _ _) (S.withBody r past _)]; rfl

/-- **The blank box** passes for a commitment to `x 0`. -/
theorem Valid.first_hides (lt : 0 < S.last) :
    O.Indist (T - 2 * overhead) (4 * slip + blank.1) (0 + blank.2) (S.alone σ 1) ((S.idealStage x ideal 0).bind (S.advance 0 σ)) := by
  have sized := valid.2.1 0 lt.le
  refine chain (of_close ((sized.close_complete σ.1 ()).bind_left (S.advance 0 σ))) ?_
  have hides := hidden.blank
  split_ifs at hides with relays
  swap
  · rw [hides, freshOpened_eq relays, tells.fresh 0 lt.le relays]
    exact of_eq rfl
  have := prepared (T' := T - 2 * overhead) (prepared hides.2 (sized.cheap_blank (Sum.elim (x 0) 0)) (sub_add_cancel T _).le)
    (valid.cheap_advance lt σ) (by linarith)
  have same (m C) (z : S.Coord 0 → ZMod p) :
      S.advance 0 σ (m, C, echelon C *ᵥ z + Sum.elim (x 0) 0) = S.advance 0 σ (m, C, z + Sum.elim (x 0) 0) :=
    advance_congr (tells.blank relays) m (by simp [commit, mulVec_add])
  have shift (w) : opening (0 : Fin S.marked → ZMod p) w + Sum.elim (x 0) (0 : Fin (S.n 0) → ZMod p) = opening (x 0) w := by
    ext (_ | _) <;> simp [opening]
  have low : S.roundLaw 0 p = randomCode p _ (S.hullDim 0) :=
    roundLaw_eq.trans ((Law.map_congr _ fun _ => ite_eq_left hides.1).trans (Law.map_id _))
  refine (congrArg₂ (O.Indist _ _ _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp (backwards this)
  · simp -implicitDefEqProofs only [Law.ex_bind, Law.ex_prod, ex_law, withBody, Law.ex_map, commit, same, low, newOpening, ite_eq_left relays]
    exact Law.ex_congr _ fun C => ex_unif_comp (law_add_right _) fun z => (S.bodyOf 0 C).ex fun β => (S.advance 0 σ (((), β), C, z)).ex φ
  · simp -implicitDefEqProofs only [Law.ex_bind, ex_law, withBody, Law.ex_map, commit, same, shift, idealStage, idealPast, freshOpened, low]
    exact Law.ex_comm ..

/-- **The rounds show nothing but the values.** -/
theorem Valid.rounds_hide (lt : r < S.last) :
    let total := blank + ∑ t ∈ Finset.range (r + 1), (bob t + alice t)
    O.Indist (T - (r + 3) * overhead) (total.1 + 44 * (r + 1) * slip) total.2 (S.alone σ (r + 1)) (S.idealStage x ideal (r + 1)) := by
  have := slip_pos
  have := overhead_pos
  induction r with
  | zero =>
    refine weaken (chain (weaken (valid.first_hides tells hidden lt) (by linarith) le_rfl le_rfl)
      (valid.round_hides tells hidden lt)) (by simp) ?_ (by simp)
    simp only [zero_add, Finset.sum_range_one, Prod.fst_add, Nat.cast_zero]; linarith
  | succ r ih =>
    have before := prepared (T' := T - (r + 4) * overhead) (ih (by omega)) (valid.cheap_advance lt σ) (by linarith)
    have last := weaken (T' := T - (r + 4) * overhead) (valid.round_hides tells hidden lt)
      (by linarith [mul_nonneg r.cast_nonneg this.le]) le_rfl le_rfl
    refine weaken (chain before last) ?_ ?_ ?_ <;>
      simp only [Finset.sum_range_succ _ (r + 1), Prod.fst_add, Prod.snd_add, Nat.cast_succ] <;> linarith

end EKEX.Schedule
