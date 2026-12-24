import OneWayHelp.Protocol.Falsifiable
import OneWayHelp.Remarks.Statements
import OneWayHelp.Separation.Relative
import OneWayHelp.Separation.FullyBlackBox

/-!
# Why the helper's security has to be a game

Remark 7.7. In place of a PSPACE-complete oracle we use one that solves every puzzle built from it. It is defined by
recursion on the security parameter, and has the helper's syntax only so that `Puzzle` applies.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Shared Filter

/-- The most likely solution solves a puzzle. -/
theorem exists_solves {n : ℕ} (μ : Law (Str n × Str n)) : ∃ g, Solves 0 μ g := by
  choose g best using fun y : Str n => Finite.exists_max fun k : Str n => μ.mass (y, k)
  refine ⟨g, ?_, fun g' => ?_⟩
  · rw [sub_zero]
    refine (Law.pr_true μ).ge.trans (μ.pr_mono_support fun p hp _ => ?_)
    exact Law.mem_support.2 ((Law.mem_support.1 hp |> fun h => lt_of_le_of_ne (μ.mass_nonneg p) (Ne.symm h)).trans_le
      (best p.1 p.2)).ne'
  · have fiber (f : Str n → Str n) (y : Str n) : (μ.pr fun p => p.1 = y ∧ f p.1 = p.2) = μ.mass (y, f y) :=
      congrArg μ.pr (funext fun p => propext ⟨fun h => Prod.ext h.1 (h.1 ▸ h.2.symm), by rintro rfl; exact ⟨rfl, rfl⟩⟩)
    have le := pr_le_of_fibers μ Prod.fst (E := fun p => g' p.1 = p.2) (F := fun p => g p.1 = p.2) fun y => by
      rw [fiber, fiber]
      exact best y _
    linarith [μ.pr_nonneg fun p => g p.1 = p.2]

/-- The adversary that asks for the solution of the puzzle with the number `r`. -/
def Puzzle.askFor (P : Puzzle) (r : ℕ) (K : ℕ → Param) (Z : ∀ κ, Helper κ) (ℓ : ℕ) : P.Y ℓ → P.K ℓ :=
  throughCodes (P.blank ℓ) fun m => ((Z (K ℓ)).dec (padCode _ (r, ℓ), 0, m)).getD 0

theorem Puzzle.askFor_efficient (P : Puzzle) (r : ℕ) {K : ℕ → Param} (hK : PTime enc K) (blank : PTime enc P.blank)
    (presentable : Presentable fun ℓ => P.Y ℓ → P.K ℓ) : BlackBoxPPT fun Z ℓ => Law.pure (P.askFor r K Z ℓ) := by
  have recognized : Recognized enc P.K := presentable.answer
  have number : PTime (ext enc P.Y) fun p => (r, p.1) := (PTime.const r).pair PTime.self.weaken
  have question : PTime (ext enc P.Y) fun p =>
      ((padCode _ (r, p.1), 0, padCode _ p.2) : KeyA (K p.1) × PublicKey (K p.1) × Reply (K p.1)) := by polytime
  have answer : PTime (ext enc fun ℓ => Option (KeyB (K ℓ))) fun p => unpadCode (P.blank p.1) (p.2.getD 0) := by
    polytime
  let e (p : (∀ κ, Helper κ) × ℕ) : Tree := enc p.2
  have layer := ((shortAnswers_helper.offers e Prod.fst).apply (hK.pull Prod.snd .self)).weaken fun p => P.Y p.2
  have offers : Offers e (fun p => P.askFor r K p.1 p.2) fun p => ask p.1 :=
    (layer.dec (question.pull (fun q : Σ p : (∀ κ, Helper κ) × ℕ, P.Y p.2 => ⟨q.1.2, q.2⟩) .self)).apply
      (fun q b => unpadCode (P.blank q.1.2) (b.getD 0))
      (answer.pull (fun r : Σ q : Σ p : (∀ κ, Helper κ) × ℕ, P.Y p.2, Option (KeyB (K q.1.2)) => ⟨r.1.1.2, r.2⟩)
        (PTree.self.fst.fst.node PTree.self.snd))
  exact shortAnswers_helper.blackBoxPPT presentable (.pure offers)

/-- There is an oracle that gives away the solutions of countably many puzzles, at all lengths. -/
theorem exists_telling_oracle {I : Type} [Countable I] [Nonempty I] (P : I → Puzzle) :
    ∃ Z, ∀ i d, ∃ (r : ℕ) (K : ℕ → Param), PTime enc K ∧
      ∀ᶠ ℓ : ℕ in atTop, Solves (1 / (ℓ : ℝ) ^ d) ((P i).draw Z ℓ) ((P i).askFor r K Z ℓ) := by
  obtain ⟨number, onto⟩ := exists_surjective_nat I
  choose best solves using @exists_solves
  let step (κ : Param) (Z : ∀ κ, Helper κ) : Helper κ := { Insecure.implementation κ with
    dec := fun q =>
      let j : ℕ × ℕ := unpadCode (0, 0) q.1
      some (best ((P (number j.1)).padded Z j.2 (κ.val ^ 5)) q.2.2) }
  let F (κ : Param) (earlier : ∀ κ' : Param, κ'.val < κ.val → Helper κ') : Helper κ :=
    step κ fun κ' => if h : κ'.val < κ.val then earlier κ' h else Insecure.implementation κ'
  have wf : WellFounded fun κ' κ : Param => κ'.val < κ.val := InvImage.wf Subtype.val Nat.lt_wfRel.wf
  refine ⟨wf.fix F, fun i d => ?_⟩
  obtain ⟨r, rfl⟩ := onto i
  obtain ⟨b, budget⟩ := (P (number r)).exists_budget d
  refine ⟨r, fun ℓ => .ceil (b ℓ + 2 * r + 2 * ℓ + 3), ptime_ceil (by have := budget.time; polytime),
    (eventually_gt_atTop 0).mono fun ℓ pos => ?_⟩
  have beyond := Param.le_ceil (b ℓ + 2 * r + 2 * ℓ + 3)
  rw [Puzzle.askFor]
  generalize Param.ceil (b ℓ + 2 * r + 2 * ℓ + 3) = κ at beyond
  have fifth : κ.val ≤ κ.val ^ 5 := Nat.le_self_pow (by omega) _
  have tenth : κ.val ≤ κ.val ^ 10 := Nat.le_self_pow (by omega) _
  have fits : (enc (r, ℓ)).size ≤ κ.val ^ 10 + κ.val ^ 9 + 4 * κ.val.log2 := by
    change (enc r).size + (enc ℓ).size + 1 ≤ _
    rw [size_enc_nat, size_enc_nat]
    omega
  refine budget.solves pos (by omega) ?_
  have puzzle := (budget.size ℓ (κ.val ^ 5)).congr (Z := wf.fix F)
    (Z' := fun κ' => if κ'.val < κ.val then wf.fix F κ' else Insecure.implementation κ')
    fun κ' le => ite_eq_left (by omega)
  rw [wf.fix_eq F κ]
  simp only [F, step, unpadCode_padCode _ fits, Option.getD_some, dite_eq_ite, puzzle]
  exact (solves _).mono (by positivity)

/-- Every oracle is an implementation. An adversary breaks it by being a function that is one-way relative to it. -/
abbrev noFunction (s : Security) : Primitive where
  Candidate := ∀ κ, Helper κ
  Implements _ := True
  Adversary ℓ := Str ℓ → Str ℓ
  Breaks Z A _ := ∃ f, (∀ ℓ, A ℓ = .pure (f ℓ)) ∧ (OWF s).SecureRelativeTo Z f

/-- It is never secure beside a one-way function. -/
theorem noFunction_never_both (s : Security) (x : ((OWF s).joint (noFunction s)).Candidate) :
    ¬((OWF s).joint (noFunction s)).SecureRelativeTo x x := by
  intro secure
  have pairs := shortAnswers_functions.prod_id shortAnswers_helper
  have presentable : Presentable ((OWF s).joint (noFunction s)).Adversary :=
    ⟨⟨0, Sum.inl (0 : Str 0)⟩, .nat, presentable_functions.answer.sum presentable_functions.answer⟩
  have hx := pairs.offers (fun p : _ × ℕ => enc p.2) Prod.fst
  have shows := OffersRandom.pure (hx.fst.apply (i := Prod.snd) PTree.self)
  have oneWay : (OWF s).SecureRelativeTo x.2 x.1 := fun A hA d breaks =>
    secure _ (pairs.blackBoxPPT presentable (S := fun O n => (A O.2 n).prod (.pure (O.1 n)))
      ((hA.offersRandom (i := Prod.snd) hx.snd PTree.self).prod shows)) d
      (.inl (by simpa only [Law.prod_map_fst] using breaks))
  exact secure _ (pairs.blackBoxPPT presentable (S := fun O n => (Law.pure (O.1 n)).prod (.pure (O.1 n)))
    (shows.prod shows)) 0 (.inr ⟨x.1, fun _ => Law.prod_map_snd .., oneWay⟩)

/-- **Remark 7.7.** -/
theorem arbitraryPrimitivesHelpVacuously : ArbitraryPrimitivesHelpVacuously := by
  intro s ε range
  refine ⟨noFunction s, helperIsFalsifiablePrimitive.2.imp fun _ h => ⟨trivial, h.2⟩, noFunction_never_both s,
    ⟨fun _ _ => ⟨0, 0, ⟨fun _ => [], fun _ => []⟩, ⟨fun _ => [], fun _ => []⟩⟩, ⟨?_, fun _ _ ℓ => ?_⟩,
      fun x _ secure => absurd secure (noFunction_never_both s x)⟩, fun reduction => ?_⟩
  · exact (shortAnswers_functions.prod_id shortAnswers_helper).blackBox presentable_exchanges
      (.exchange (.const (0, 0)) PTime.nil.oTime PTime.nil.oTime PTime.nil.oTime PTime.nil.oTime)
  · refine ((range.imperfect ℓ).trans (sub_le_self _ (by positivity))).trans_eq ?_
    rw [Exchange.agreement, Exchange.execution, pr_law]
    exact (Law.pr_eq_one _ fun _ => rfl).symm
  have := countable_blackBox (Ω := ∀ κ, Helper κ) (Ω' := ∀ ℓ, Str ℓ → Str ℓ)
    (ask_injective_family fun _ => Function.injective_id)
  have := countable_blackBox (Ω := ∀ κ, Helper κ) (Ω' := ℕ → Exchange)
    (ask_injective_family fun _ => ask_injective_exchange)
  have hZ := shortAnswers_helper.offers (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) Prod.fst
  have : Nonempty {C : (∀ κ, Helper κ) → ∀ ℓ, Str ℓ → Str ℓ // BlackBox C} :=
    ⟨fun _ _ v => v, shortAnswers_helper.blackBox presentable_functions (offers_function.2 PTime.var.oTime)⟩
  obtain ⟨Z, solved⟩ := exists_telling_oracle <| Sum.elim
    (fun C : {C : (∀ κ, Helper κ) → ∀ ℓ, Str ℓ → Str ℓ // BlackBox C} => Puzzle.inversion C.2)
    fun C : {C : (∀ κ, Helper κ) → ℕ → Exchange // BlackBox C} => Puzzle.eavesdropping C.2
  obtain ⟨C, efficient, agree, preserves⟩ := reduction Z trivial
  have secure : (noFunction s).SecureRelativeTo Z Z := by
    rintro A ⟨coins, F, few, time, draws⟩ - ⟨f, same, oneWay⟩
    have hn : PTime (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) fun p => p.2 := PTree.self
    have zero : PTime (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) fun p => (0 : Str (coins p.2)) := by
      have := few.call hn
      ptime
    have fixed : BlackBox fun O ℓ => F O ℓ 0 :=
      shortAnswers_helper.blackBox presentable_functions (((time.offers hZ).apply hn).apply zero)
    obtain rfl : (fun ℓ => F Z ℓ 0) = f := funext fun ℓ => Finset.mem_singleton.1 <| by
      rw [← Law.support_pure, ← same, draws]
      exact mem_support_law.2 ⟨0, rfl⟩
    obtain ⟨r, K, time, solves⟩ := solved (.inl ⟨_, fixed⟩) 1
    exact oneWay _ ((Puzzle.inversion fixed).askFor_efficient r time (by dsimp only; polytime)
      presentable_functions) 1 <| s.violated_of_eventually <| (solves.and eventually_inverts).mono fun _ h => h.2 h.1
  obtain ⟨d, guessed⟩ := range.eventually_guessed
  obtain ⟨r, K, time, solves⟩ := solved (.inr ⟨C, efficient⟩) d
  exact preserves secure _ ((Puzzle.eavesdropping efficient).askFor_efficient r time (.const [])
    presentable_eavesdroppers) d <| s.violated_of_eventually <| (solves.and guessed).mono fun ℓ h => h.2 (agree ℓ) h.1

end OneWayHelp
