import NikeParties.Attack.Invent

/-!
# Eve runs her own Bob (Section 6.5)

Steps 3 and 4 together. The Bob who makes up the hidden secrets never shows the oracle a personal key, so Eve can run
him on a first phase that she has invented.
-/

noncomputable section

namespace NikeParties

open Cryptography (Agrees)
open Cryptography.QueryAlg

variable {k m N t l : ℕ} {P : OracleProtocol m} {μ : Law Table} {fixed : View} {ε δ η : ℝ} {i j : Fin m} {T' : Table}

namespace OracleProtocol

/-- The first phase of the trusted party and of party `i`. -/
def announce (P : OracleProtocol m) (i : Fin m) (tapes : Word × Word) : Alg (Word × Word × Word) :=
  (P.setup tapes.1).bind fun crs => (P.gen i crs tapes.2).map (crs, ·)

/-- Rehearse, simulate party `i` from the state and the first phase in `u`, and output key number `l` of its list. -/
def imitate (P : OracleProtocol m) (fixed : View) (i : Fin m) (l : ℕ) (T' : Table) (rehearsals : Fin t → Fin m → Word)
    (τ : Transcript m) (u : Word × View) : Alg Word :=
  (record (P.learn τ rehearsals)).bind fun learned =>
    (simulate u.2 T' (fixed ++ learned) (byPoints (P.derive i u.1 τ))).map (·.getD l [])

/-- The execution as a conversation between party `i` and the rest. The game is won if the imitation of party `i` finds
a key on the list of party `j`. -/
def game (P : OracleProtocol m) (t : ℕ) (fixed : View) (i j : Fin m) (l : ℕ) (T' : Table) :
    Game (Word × Word) ((Fin m → Word) × (Fin t → Fin m → Word)) (Word × Word) (Word × View) where
  coinsA := (randomWord P.coins).prod (randomWord P.coins)
  coinsB := P.genTapes.prod (P.genTapes.iid (Fin t))
  A tapes := (P.announce i tapes).bind fun (crs, msg, state) =>
    (record (P.announce i tapes)).map fun own => ((crs, msg), (state, own))
  play := fun (tapes, rehearsals) (crs, msg) u => (P.others i crs msg tapes).bind fun (τ, lists) =>
    (P.imitate fixed i l T' rehearsals τ u).map (· ∈ lists j)

/-- The probability that `Eve` finds a key on the list of party `j`, when the oracle is `T`. -/
def hitRate (P : OracleProtocol m) (j : Fin m) (Eve : Transcript m → Alg Word) (T : Table) : ℝ :=
  (P.withTable T).success fun τ => .pure (j, (Eve τ).run T.answer)

theorem AsksAtMost.imitate (h : P.AsksAtMost N) (rehearsals : Fin t → Fin m → Word) (τ u) :
    (P.imitate fixed i l T' rehearsals τ u).AtMost (2 * (m * (t * N)) + N * 2) :=
  (atMost_record (h.learn ..)).bind fun _ => (atMost_simulate (atMost_byPoints (h.derive ..))).map _

theorem message_game (ω : P.Tapes t) (T : Table) :
    (P.game t fixed i j l T').message (ω.setup, ω.gen i) T = (ω.crs T, (ω.first T i).1) := by
  simp [Game.message, game, announce, Tapes.first, Tapes.crs]

theorem realView_game (ω : P.Tapes t) (T : Table) : (P.game t fixed i j l T').realView (ω.setup, ω.gen i) T =
    ((ω.first T i).2, viewOf (P.announce i (ω.setup, ω.gen i)) T) := by
  simp [Game.realView, game, announce, Tapes.first, Tapes.crs, viewOf]

/-- The game is the execution, in a different order. -/
theorem winning_game (hij : i ≠ j) (u : Word × Word → Table → Word × View) :
    (P.game t fixed i j l T').winning μ u = (P.randomTapes t).ex fun ω => μ.pr fun T =>
      (P.imitate fixed i l T' ω.rehearsals (ω.transcript T) (u (ω.setup, ω.gen i) T)).run T.answer ∈ ω.list T j := by
  rw [Game.winning, Law.ex_comm, P.randomTapes_eq i, Law.ex_bind]
  refine Law.ex_congr _ fun a => ?_
  rw [Law.ex_map]
  refine Law.ex_congr _ fun b => μ.pr_congr fun T => ?_
  let ω : P.Tapes t := ⟨a.1, Function.update b.1 i a.2, b.2⟩
  have message : (P.game t fixed i j l T').message (ω.setup, ω.gen i) T = _ := message_game ω T
  have rest := ω.run_others T i
  simp only [ω, Function.update_self, others_update] at message rest
  rw [message]
  simp only [game, run_bind, rest, run_map, ite_eq_right hij.symm, Function.update_self]

/-- Step 3 provides what step 4 asks for. -/
theorem neverChecks_game (agrees : ∀ T ∈ μ.support, Agrees T fixed) :
    (P.game t fixed i j l T').NeverChecks μ fixed := by
  intro a b u T hT p own free
  simp only [game, Game.realView, imitate, reads_bind, reads_map, reads_record, run_bind, run_map, Finset.mem_union,
    or_self] at own ⊢
  refine Or.imp_right fun read => .inl (not_not.1 fun new => simulate_avoids
    (Cryptography.agrees_append.2 ⟨agrees T hT, agrees_viewOf _ T⟩) ?_ ?_ (read.resolve_left new))
  · exact (Set.ext_iff.1 (dom_viewOf _ T) p).2 own
  · rw [dom_append, dom_viewOf]
    exact not_or.2 ⟨free, new⟩

/-- Lemma 6.8 in terms of probabilities, with the made-up secrets fixed to their best values. -/
theorem exists_secrets [NeZero m] (hμ : IsIdeal k μ fixed ε) (hij : i ≠ j)
    (intersect : ∀ T, (P.randomTapes t).pr (·.Intersect T) ≤ δ)
    (guess : ∀ ω : P.Tapes t, μ.pr (ω.Guess k fixed i) ≤ δ) :
    ∃ T', madeUpSuccess P t k μ fixed i j l - 2 * δ ≤
      (P.game t fixed i j l T').winning μ (P.game t fixed i j l T').realView := by
  let wins (ω : P.Tapes t) (T T' : Table) := (P.imitate fixed i l T' ω.rehearsals (ω.transcript T)
    ((ω.first T i).2, viewOf (P.announce i (ω.setup, ω.gen i)) T)).run T.answer ∈ ω.list T j
  have same (ω : P.Tapes t) : (μ.ex fun T => μ.pr fun T' => (ω.list (ω.madeUp k fixed T T') i).getD l [] ∈ ω.list T j) ≤
      (μ.ex fun T' => μ.pr (wins ω · T')) + μ.pr fun T => ω.Intersect T ∨ ω.Guess k fixed i T := by
    have resample (E : Table → Prop) : μ.pr E = μ.ex fun T => μ.pr fun T' => E (ω.madeUp k fixed T T') :=
      hμ.product.resample Tapes.isStoppingSet_compl_hidden _
    rw [resample fun T => ω.Intersect T ∨ _, ← Law.pr_prod' μ μ fun w => wins ω w.1 w.2, Law.pr_prod, ← Law.ex_add]
    refine μ.ex_mono_support fun T hT => le_trans (μ.pr_mono_support fun T' hT' hit => ?_) (μ.pr_or_le ..)
    refine or_iff_not_imp_right.2 fun good => ?_
    rw [← Tapes.run_simulate (hμ.agrees T hT) (agrees_viewOf (P.announce i (ω.setup, ω.gen i)) T)
      (by simp [dom_viewOf, announce, Tapes.own, Tapes.crs])
      (fun Y h => (hμ.blank T' hT' Y h).trans (hμ.blank T hT Y h).symm) (not_or.1 good).1 (not_or.1 good).2] at hit
    simp only [wins, imitate, run_bind, run_map]
    exact hit
  obtain ⟨T', best⟩ := μ.exists_ex_le fun T' => (P.randomTapes t).ex fun ω => μ.pr (wins ω · T')
  have total := (P.randomTapes t).ex_mono fun ω => (same ω).trans (add_le_add le_rfl (μ.pr_or_le ..))
  rw [Law.ex_add, Law.ex_add, ← madeUpSuccess, Law.ex_comm] at total
  have h₁ : ((P.randomTapes t).ex fun ω => μ.pr ω.Intersect) ≤ δ := (Law.ex_comm ..).trans_le (μ.ex_le_const intersect)
  refine ⟨T', ?_⟩
  simp only [winning_game hij, realView_game]
  linarith [(P.randomTapes t).ex_le_const guess]

/-- **Steps 3 and 4.** Eve does nearly as well as the party who makes up the hidden secrets. She holds `t` rehearsals of
the protocol against each message, and `r` rehearsals of her attack. -/
theorem exists_imitator [NeZero m] {r : ℕ} (hμ : IsIdeal k μ fixed ε) (hP : P.AsksAtMost N) (hij : i ≠ j) (l : ℕ)
    (intersect : ∀ T, (P.randomTapes t).pr (·.Intersect T) ≤ δ) (guess : ∀ ω : P.Tapes t, μ.pr (ω.Guess k fixed i) ≤ δ)
    (enough : (N * 2 : ℕ) < r * η) :
    ∃ Eve : Transcript m → Alg Word, (∀ τ, (Eve τ).AtMost ((2 * r + 1) * ((2 * m * t + 3) * N))) ∧
      madeUpSuccess P t k μ fixed i j l - 2 * δ - 2 * η ≤ μ.ex (P.hitRate j Eve) := by
  obtain ⟨T', real⟩ := exists_secrets (l := l) hμ hij intersect guess
  obtain ⟨invent, cheap, invented⟩ := Game.exists_invented_view (G := P.game t fixed i j l T') hμ.product hμ.agrees
    (neverChecks_game hμ.agrees)
    (fun tapes T => by
      obtain ⟨a, b, total, setup, gen, -⟩ := hP.party i
      simp only [game, reads_bind, reads_map, reads_record, Finset.union_self]
      exact card_reads_le (((setup _).bind fun _ => (gen ..).map _).mono total) T)
    (fun _ _ _ => (hP.others ..).bind fun _ => (hP.imitate ..).map _) enough
  let Eve (rehearsals : Fin t → Fin m → Word) (τ : Transcript m) :=
    (invent (τ.1, τ.2 i)).bind (P.imitate fixed i l T' rehearsals τ)
  obtain ⟨rehearsals, best⟩ :=
    (P.genTapes.iid (Fin t)).exists_ex_le fun rehearsals => μ.ex (P.hitRate j (Eve rehearsals))
  refine ⟨Eve rehearsals, fun τ => ((cheap _).bind fun _ => hP.imitate ..).mono (Nat.le.intro (k := N) (by ring)), ?_⟩
  refine ((sub_le_sub_right real _).trans invented).trans (Eq.trans_le ?_ best)
  have rate (E) : μ.ex (P.hitRate j E) =
      (P.randomTapes t).ex fun ω => μ.pr fun T => (E (ω.transcript T)).run T.answer ∈ ω.list T j := by
    unfold hitRate Protocol.success
    simp only [P.execution_withTable t, Law.ex_map]
    exact Law.ex_comm ..
  simp only [winning_game hij, message_game, rate, Eve, run_bind]
  simp only [randomTapes, Law.ex_bind, Law.ex_map, Tapes.list, Tapes.second, Tapes.transcript, Tapes.first, Tapes.crs,
    Law.ex_const, Law.ex_comm _ (P.genTapes.iid (Fin t))]

end OracleProtocol
end NikeParties
