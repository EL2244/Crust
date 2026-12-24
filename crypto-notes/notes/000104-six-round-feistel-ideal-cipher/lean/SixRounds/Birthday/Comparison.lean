import SixRounds.Birthday.Worlds.Matching

/-!
# Comparing the two worlds

Fix an output `b`. We show by induction on the distinguisher that, at every state of the game, the weight of "the output is `b`"
in the ideal world and the weight of "the output is not `b`" in the real world add up to at least `1 - risk - slack`. At the first
state the weights are probabilities, so this bounds the advantage.

This takes the place of the paper's Lemma 18.3 and Proposition 19.8, which sum over the transcripts of the game. Here the game is
never run as a random experiment. Its chance of failure is bounded by a potential, the `risk`, and the sum over transcripts is
taken one move at a time.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography State Finset

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} [Fintype K] [Fintype X] [Finite Tag] [Fintype W]
  {s : State net} {j : ℕ}

namespace Setting
variable [Nonempty W] [Nonempty X] {S : Setting net} {H : (Point r Tag W → W) → Prop}

variable (S) in
/-- In the ideal world the distinguisher outputs `b`, and the simulator makes few distinct queries, counting those in `log`. -/
def Outputs (D : QueryAlg (K × Bool × X ⊕ Point r Tag W) (X ⊕ W) Bool) (b : Bool) (E : K × Bool × X → X) (M : Memory r Tag W)
    (log : List (K × Bool × X)) : Prop :=
  (net.simulator (net.size S.q)).run E D M = b ∧
    (log ++ askedBy (net.simulator (net.size S.q)) E D M).toFinset.card ≤ 6 * S.t * net.size S.q

variable (S) in
/-- The same event, when the simulator has yet to run its cascade and answer the round query `z`. -/
def Responds (D : X ⊕ W → QueryAlg (K × Bool × X ⊕ Point r Tag W) (X ⊕ W) Bool) (z : Point r Tag W) (b : Bool)
    (E : K × Bool × X → X) (M : Memory r Tag W) (log : List (K × Bool × X)) : Prop :=
  letI A := net.cascade (r * net.size S.q - M.1.length) M
  S.Outputs (D (.inr (net.answer (A.run E).1 z))) b E (A.run E) (log ++ A.asked E)

omit [Fintype K] [Fintype X] [Finite Tag] [Nonempty X] in
theorem outputs_round {D z b E M log} : S.Outputs (.ask (.inr z) D) b E M log ↔
    S.Responds D z b E (if z ∈ net.points M.1 then M else draw M z) log := by
  let M' := if z ∈ net.points M.1 then M else draw M z
  let A : QueryAlg _ _ (W × Memory r Tag W) :=
    (net.cascade (r * net.size S.q - M'.1.length) M').bind fun M => .ret (net.answer M.1 z, M)
  have step : S.Outputs (.ask (.inr z) D) b E M log ↔ S.Outputs (D (.inr (A.run E).1)) b E (A.run E).2 (log ++ A.asked E) :=
    and_congr_right' (by rw [List.append_assoc]; rfl)
  simpa [A, M', Responds] using step

/-- When the distinguisher stops, one of the two worlds supplies nearly all the weight. -/
theorem Covered.ret (I : s.Invariant j) (le : j ≤ S.q) (rest : s.AtRest) {a b : Bool}
    (real : ∀ F ∈ S.primitive.support, s.Explains F → a ≠ b → H F) : S.Covered s (s.AnyLog (S.Outputs (.ret a) b)) H := by
  refine .of_good fun good n _ => ?_
  have size := I.count_le good le
  have checks := card_checked_le I.sound good size (I.links.trans le)
  have fits := I.sound.pr_fits size (I.links.trans le) checks
  have explains := rest.pr_explains I.sound S.describes size (I.links.trans le)
  obtain ⟨δ, δ', _, _, slack, fits, explains⟩ : ∃ δ δ' : ℝ, 0 ≤ δ ∧ 0 ≤ δ' ∧ S.slack = δ + δ' ∧
      1 - δ ≤ Nat.card X ^ s.known.card * (idealCipher K X).pr s.Fits ∧
        1 - δ' ≤ Nat.card W ^ s.fixedWords * S.primitive.pr s.Explains := by
    refine ⟨_, _, ?_, ?_, ?_, fits, explains⟩
    exacts [by positivity, by positivity, by rw [slack, Network.loss]; push_cast; ring]
  have := s.risk_nonneg S.q S.t
  by_cases same : a = b
  · refine (S.need_le.trans (by linarith)).trans (fits.trans (Law.const_le_ex _ fun ρ =>
      mul_le_mul_of_nonneg_left (Law.pr_mono _ fun E h => ⟨h, fun log asked => ⟨same, ?_⟩⟩) (by positivity)))
    refine le_trans (card_le_card fun x hx => ?_) ((card_image_le (f := fun p => queryAt p.1 p.2)).trans checks)
    obtain ⟨d, σ, check, e⟩ := asked x (by simpa [askedBy] using hx)
    exact mem_image.2 ⟨(d, σ), mem_filter.2 ⟨mem_univ _, check⟩, e⟩
  · have : _ ≤ S.realWeight s H := explains.trans
      (mul_le_mul_of_nonneg_left (Law.pr_mono_support _ fun F hF h => ⟨h, real F hF h same⟩) (by positivity))
    exact le_trans (by rw [need]; linarith) idealWeight_nonneg

/-- **The induction on the distinguisher.** -/
theorem covered {D : QueryAlg (K × Bool × X ⊕ Point r Tag W) (X ⊕ W) Bool} {b : Bool} {left : ℕ} (hD : D.AtMost left)
    (I : s.Invariant j) (le : j + left ≤ S.q) (rest : s.AtRest)
    (real : ∀ F ∈ S.primitive.support, s.Explains F → D.run (Sum.map (S.construction F) F) ≠ b → H F) :
    S.Covered s (s.AnyLog (S.Outputs D b)) H := by
  induction D generalizing s j left with
  | ret a => exact .ret I (by omega) rest real
  | ask query D ih =>
  obtain _ | left := left
  · exact hD.elim
  have le' : j ≤ S.q := by omega
  refine .of_good fun good => ?_
  obtain ⟨k, d, x⟩ | z := query
  · -- A cipher query. Both worlds give the known value, if there is one.
    have answered {s' : State net} {j' l} (I' : s'.Invariant j') (le : j' + left ≤ S.q) (rest : s'.AtRest) (later : s.Precedes s')
        (hl : s'.Known l) (e : l d = start r k d x) : S.Covered s' (s.AnyLog (S.Outputs (.ask (.inl (k, d, x)) D) b)) H := by
      refine (ih (.inl (l !d).2.2) (hD _) I' le rest fun F hF h out => real F hF (later.explains h) ?_).mono fun E ρ fits h => ?_
      · have := hl.elim (h.2 l · d) fun a => S.describes.run_of_joins hF h.1 a.1 a.2 d
        rwa [QueryAlg.run_ask, Sum.map_inl, S.describes.cipher F hF, ← e, this]
      · rw [← fits.known l hl d, e] at h
        exact later.anyLog h
    by_cases known : ∃ l, s.Known l ∧ l d = start r k d x
    · obtain ⟨l, hl, e⟩ := known
      exact answered I (by omega) rest (.refl s) hl e
    intro n hn
    rw [idealWeight_cases (k, d, x)]
    refine S.need_link I.sound (I.links.trans_lt (by omega)) (I.count_le good le') k d x
      (fun _ => mul_nonneg (by positivity) idealWeight_nonneg) fun y free => ?_
    have e : Link.of r k d x y d = start r k d x := by simp [Link.of]
    have e' : Link.of r k d x y (!d) = start r k (!d) y := by simp [Link.of]
    rw [← e'] at free
    obtain ⟨I', rest'⟩ := I.link (l := .of r k d x y) rest (fun _ => ahead_start ..) (fun _ => rfl)
      (fun l hl a => known ⟨l, hl, a.trans e⟩) free
    have later := precedes_link I'.sound fun o => free (.inl o.2)
    have hl := (known_link (s := s) (l := .of r k d x y)).2 (.inr rfl)
    refine (answered I' (by omega) rest' later hl e n hn).trans (later.idealWeight_le_new hl (fun _ => known_link.1) d ?_)
    rw [e, e']
    exact fun _ _ => And.intro
  · -- A round query. After the cascade, the table's answer is that of the real world.
    have answered {s' : State net} {j'} (I' : s'.Invariant j') (le : j' + left ≤ S.q) (roomy : s'.Roomy) (later : s.Precedes s')
        (hz : z ∈ net.points s'.table) : S.Covered s' (s'.AnyLog (S.Responds D z b)) H :=
      Covered.cascade (P := fun E M => S.Outputs (D (.inr (net.answer M.1 z))) b E M) (k := r * net.size S.q - s'.table.length)
        I' (by omega) roomy (.inr (by omega)) fun s'' I'' rest later' =>
        (ih (.inr (net.answer s''.table z)) (hD _) I'' le rest fun F hF h out => real F hF ((later.trans later').explains h) (by
          rwa [QueryAlg.run_ask, Sum.map_inr, S.describes.answer hF h.1 (later'.points hz)])).mono fun _ _ _ => id
    by_cases hz : z ∈ net.points s.table
    · refine (answered I (by omega) rest.roomy (.refl s) hz).mono fun E ρ _ h log asked => ?_
      exact outputs_round.2 (by simpa only [hz, ite_true] using h log asked)
    refine (Covered.draw (G := s.AnyLog (S.Responds D z b)) I le' good hz (I.count_lt good (by omega) _) fun y lucky => ?_).mono
      fun E ρ _ h log asked => outputs_round.2 (by simpa only [hz, ite_false] using h log asked)
    obtain ⟨I', short⟩ := I.draw_query rest hz lucky
    exact ⟨I'.sound, known_of_short I'.sound short, fun later =>
      (answered I' (by omega) (rest.roomy.of_short short) later (by simp [points_singleton])).mono fun _ _ _ => later.anyLog⟩

variable (S) in
/-- **The simulator convinces every distinguisher,** up to the risk of the first state and the slack. -/
theorem convinces : Convinces (net.simulator (net.size S.q)) S.construction S.primitive (idealCipher K X) S.q
    (6 * S.t * net.size S.q) (({} : State net).risk S.q S.t + S.slack) := fun D hD b => by
  have main := covered (S := S) (b := b) (H := fun F => ¬D.run (Sum.map (S.construction F) F) = b) hD invariant_initial
    (by omega) atRest_initial (fun _ _ _ => id) (r * net.size S.q + r) (by omega)
  have real : S.realWeight {} (fun F => ¬D.run (Sum.map (S.construction F) F) = b) =
      1 - S.primitive.pr fun F => D.run (Sum.map (S.construction F) F) = b := by
    rw [← Law.pr_not]; simp [realWeight, fixedWords, Explains]
  refine le_trans (by rw [need, real]; linarith) (main.trans ?_)
  simp only [idealWeight, known_initial, card_empty, pow_zero, one_mul, words_eq_law, ex_law, Law.pr]
  rw [Law.ex_comm]
  exact Law.ex_mono _ fun E => Law.pr_mono (unif _) fun ρ h => (h.2 [] nofun).imp_right fun k => le_of_eq_of_le (by congr!) k

end Setting
end SixRounds.Birthday
