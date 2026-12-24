import NikeParties.Attack.Simulate

/-!
# Step 4: so invented keys will do (Lemma 6.9)

Someone runs `A`, announces a message, and keeps a view. Then a game is played, in which the view is of help but is
never checked against the oracle. Eve does about as well with a view that she invents. She rehearses the game until it
rarely reads anything new of what `A` read, and takes the view that fits best with the answers she has seen.

The paper compares the invented view with the real one by their mutual information with the rest. Here one comparison
serves for both views: unless the game reads a new point of `A`, it runs the same with an oracle drawn afresh outside
Eve's knowledge, and against that oracle no view beats hers. So only the number of queries matters, and not their
length.
-/

noncomputable section

namespace NikeParties

open Cryptography (Agrees)
open Cryptography.QueryAlg

variable {μ : Law Table} {fixed : View}

/-- An algorithm that depends on the values on `J` does not notice if those outside `H` are drawn again, unless it reads
one of them. -/
theorem abs_sub_fresh_le (hμ : IsProduct μ) (agrees : ∀ T ∈ μ.support, Agrees T fixed) {J H : Table → Set Point}
    {G : Table → Alg Prop} (hJ : IsStoppingSet J) (hH : Determines J H) (hG : Determines J G) (sub : ∀ T, H T ⊆ J T) :
    |(μ.pr fun T => (G T).run T.answer) - μ.ex fun T => μ.pr fun T' => (G T).run (Table.answer (splice (H T) T T'))| ≤
      μ.pr fun T => ∃ p ∈ reads (G T) T, p ∈ J T ∧ p ∉ H T ∧ p ∉ dom fixed := by
  rw [hμ.pr_resample hJ hG fun G T => G.run (Table.answer T),
    hμ.pr_resample hJ (hG.pair (hJ.pair hH)) fun a T => ∃ p ∈ reads a.1 T, p ∈ a.2.1 ∧ p ∉ a.2.2 ∧ p ∉ dom fixed,
    ← Law.ex_sub]
  refine (μ.abs_ex_le _).trans (μ.ex_mono_support fun T hT => ?_)
  rw [Law.pr, Law.pr, ← Law.ex_sub]
  refine (μ.abs_ex_le _).trans (μ.ex_mono_support fun T' hT' => ?_)
  by_cases bad : ∃ p ∈ reads (G T) (splice (J T) T T'), p ∈ J T ∧ p ∉ H T ∧ p ∉ dom fixed
  · rw [ite_eq_left bad]
    split_ifs <;> norm_num
  have same : (G T).run (Table.answer (splice (H T) T T')) = (G T).run (Table.answer (splice (J T) T T')) :=
    run_of_reads fun p read => by
      by_cases inH : p ∈ H T
      · simp [inH, sub T inH]
      by_cases inJ : p ∈ J T
      · obtain ⟨w, hw⟩ : p ∈ dom fixed := not_not.1 fun free => bad ⟨p, read, inJ, inH, free⟩
        simpa [inH, inJ] using (agrees T' hT' _ hw).trans (agrees T hT _ hw).symm
      · simp [inH, inJ]
  rw [ite_eq_right bad, same, sub_self, abs_zero]

/-- The setting of Lemma 6.9. With coins from `coinsA`, the algorithm `A` outputs a message and a view. With coins from
`coinsB`, the algorithm `play` is run on the message and on some view, and says whether the game is won. -/
structure Game (ΩA ΩB M U : Type) where
  coinsA : Law ΩA
  coinsB : Law ΩB
  A : ΩA → Alg (M × U)
  play : ΩB → M → U → Alg Prop

namespace Game
variable {ΩA ΩB M U : Type} (G : Game ΩA ΩB M U)

def message (a : ΩA) (T : Table) : M := ((G.A a).run T.answer).1

def realView (a : ΩA) (T : Table) : U := ((G.A a).run T.answer).2

/-- The probability of winning with the view `u`. -/
def winning (μ : Law Table) (u : ΩA → Table → U) : ℝ :=
  G.coinsB.ex fun b => G.coinsA.ex fun a => μ.pr fun T => (G.play b (G.message a T) (u a T)).run T.answer

/-- A point of `A` that the game reads with the real view, it reads with every view. -/
def NeverChecks (μ : Law Table) (fixed : View) : Prop :=
  ∀ a b u, ∀ T ∈ μ.support, ∀ p ∈ reads (G.A a) T, p ∉ dom fixed →
    p ∈ reads (G.play b (G.message a T) (G.realView a T)) T → p ∈ reads (G.play b (G.message a T) u) T

/-- Given the message, the algorithm `Λ` outputs exactly what it has read. -/
def IsLearner (Λ : M → Alg View) : Prop :=
  ∀ msg (T : Table), Agrees T ((Λ msg).run T.answer) ∧ dom ((Λ msg).run T.answer) = reads (Λ msg) T

/-- The expected number of points that `A` has read and the learner has not. -/
def unknown (μ : Law Table) (Λ : M → Alg View) : ℝ :=
  G.coinsA.ex fun a => μ.ex fun T => (reads (G.A a) T \ reads (Λ (G.message a T)) T).card

/-- The probability that the game, played with the view `u`, reads one of those points. -/
def surprise (μ : Law Table) (fixed : View) (Λ : M → Alg View) (u : ΩA → Table → U) : ℝ :=
  G.coinsB.ex fun b => G.coinsA.ex fun a => μ.pr fun T => ∃ p ∈ reads (G.play b (G.message a T) (u a T)) T,
    p ∈ reads (G.A a) T ∧ p ∉ reads (Λ (G.message a T)) T ∧ p ∉ dom fixed

/-- The probability that the view `u` wins if the oracle is drawn afresh outside `seen`. Eve can compute it without
queries. -/
def fit (μ : Law Table) (msg : M) (seen : View) (u : U) : ℝ :=
  G.coinsB.ex fun b => μ.pr fun T' => (G.play b msg u).run (patch seen T').answer

variable {G} {Λ : M → Alg View}

/-- A view wins about as often as it fits. It may depend on the output of `A` and on what the learner has seen. -/
theorem abs_winning_sub_fit_le (hμ : IsProduct μ) (agrees : ∀ T ∈ μ.support, Agrees T fixed) (hΛ : IsLearner Λ)
    (choose : M × U → View → U) :
    let seen a (T : Table) := (Λ (G.message a T)).run T.answer
    let u a (T : Table) := choose ((G.A a).run T.answer) (seen a T)
    |G.winning μ u - G.coinsA.ex fun a => μ.ex fun T => G.fit μ (G.message a T) (seen a T) (u a T)| ≤
      G.surprise μ fixed Λ u := by
  intro seen u
  simp only [fit, μ.ex_comm G.coinsB, G.coinsA.ex_comm G.coinsB]
  refine Law.abs_ex_sub_le _ fun b => Law.abs_ex_sub_le _ fun a => ?_
  let both := (G.A a).bind fun out => (Λ out.1).map (out, ·)
  have reads_both (T) : reads both T = reads (G.A a) T ∪ reads (Λ (G.message a T)) T := by simp [both, message]
  have outputs : Determines (fun T => (reads both T : Set Point)) fun T : Table => ((G.A a).run T.answer, seen a T) :=
    fun T T' same => by simpa only [both, run_bind, run_map, seen, message] using run_of_reads same
  have close := abs_sub_fresh_le hμ agrees (H := fun T => (reads (Λ (G.message a T)) T : Set Point))
    (isStoppingSet_reads both)
    (fun T T' same => by
      have message : G.message a T' = G.message a T := congrArg (·.1.1) (outputs same)
      simp only [message, reads_of_reads fun p hp => same p (by rw [reads_both]; exact Finset.mem_union_right _ hp)])
    (outputs.comp fun x => G.play b x.1.1 (choose x.1 x.2)) fun T => by simp [reads_both]
  simp only [seen, patch_eq_splice (hΛ _ _).1, (hΛ _ _).2]
  refine close.trans (μ.pr_mono fun T ⟨p, read, known, new, free⟩ => ⟨p, read, ?_, new, free⟩)
  exact (Finset.mem_union.1 (reads_both T ▸ known)).resolve_right new

/-- The view that fits best is as good as the real one, unless the game with it is likely to read something new. -/
theorem exists_inventor (hμ : IsProduct μ) (agrees : ∀ T ∈ μ.support, Agrees T fixed)
    (unchecked : G.NeverChecks μ fixed) :
    ∃ invent : M → View → U, ∀ Λ, IsLearner Λ →
      let u a (T : Table) := invent (G.message a T) ((Λ (G.message a T)).run T.answer)
      G.winning μ G.realView ≤ G.winning μ u + 2 * G.surprise μ fixed Λ u := by
  choose best _ fits using fun msg seen => (G.coinsA.prod μ).support.exists_max_image
    (fun w => G.fit μ msg seen (G.realView w.1 w.2)) (Law.support_nonempty _)
  let invent (msg seen) := G.realView (best msg seen).1 (best msg seen).2
  refine ⟨invent, fun Λ hΛ => ?_⟩
  intro u
  let fitting (u : ΩA → Table → U) :=
    G.coinsA.ex fun a => μ.ex fun T => G.fit μ (G.message a T) ((Λ (G.message a T)).run T.answer) (u a T)
  have real : |G.winning μ G.realView - fitting G.realView| ≤ G.surprise μ fixed Λ G.realView :=
    abs_winning_sub_fit_le hμ agrees hΛ fun out _ => out.2
  have invented : |G.winning μ u - fitting u| ≤ G.surprise μ fixed Λ u :=
    abs_winning_sub_fit_le hμ agrees hΛ fun out => invent out.1
  have better : fitting G.realView ≤ fitting u := Law.ex_mono_support _ fun a ha => μ.ex_mono_support fun T hT =>
    fits _ _ (a, T) (Law.mem_support_prod.2 ⟨ha, hT⟩)
  have quieter : G.surprise μ fixed Λ G.realView ≤ G.surprise μ fixed Λ u :=
    Law.ex_mono _ fun b => Law.ex_mono _ fun a => μ.pr_mono_support fun T hT ⟨p, read, own, new, free⟩ =>
      ⟨p, unchecked a b _ T hT p own free read, own, new, free⟩
  linarith [(abs_le.1 real).2, (abs_le.1 invented).1]

/-- If the game is likely to read something new, then Eve learns something by rehearsing it once more. -/
theorem exists_rehearsal {Q n : ℕ} (few : ∀ b msg u, (G.play b msg u).AtMost Q) (hΛ : IsLearner Λ)
    (spent : ∀ msg, (Λ msg).AtMost n) (invent : M → View → U) :
    ∃ Λ', IsLearner Λ' ∧ (∀ msg, (Λ' msg).AtMost (n + 2 * Q)) ∧ G.unknown μ Λ' +
      G.surprise μ fixed Λ (fun a T => invent (G.message a T) ((Λ (G.message a T)).run T.answer)) ≤ G.unknown μ Λ := by
  obtain ⟨b, hb⟩ :
      ∃ b, G.surprise μ fixed Λ (fun a T => invent (G.message a T) ((Λ (G.message a T)).run T.answer)) ≤ _ :=
    G.coinsB.exists_ex_le _
  refine ⟨fun msg => (Λ msg).bind fun seen => (record (G.play b msg (invent msg seen))).map (seen ++ ·),
    fun msg T => ?_, fun msg => (spent msg).bind fun _ => (atMost_record (few ..)).map _,
    (add_le_add le_rfl hb).trans ?_⟩
  · simp only [run_bind, run_map, reads_bind, reads_map, reads_record, dom_append, Finset.coe_union]
    exact ⟨Cryptography.agrees_append.2 ⟨(hΛ msg T).1, agrees_viewOf _ T⟩, congrArg₂ _ (hΛ msg T).2 (dom_viewOf _ T)⟩
  simp only [unknown, Law.pr, ← Law.ex_add, reads_bind, reads_map, reads_record]
  refine Law.ex_mono _ fun a => μ.ex_mono fun T => ?_
  have less (X Y Z : Finset Point) : X \ (Y ∪ Z) ⊆ X \ Y := Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left
  split_ifs with h
  · obtain ⟨p, read, own, new, -⟩ := h
    exact_mod_cast Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (less ..)).2 ⟨p, by simp [own, new], by simp [read]⟩)
  · exact (add_zero _).trans_le (Nat.cast_le.2 (Finset.card_le_card (less ..)))

/-- **Lemma 6.9.** From the message alone, and with `t` rehearsals, Eve invents a view that is nearly as good as the
real one. Indeed, each rehearsal before which she still falls short uncovers `η` of the `N` points of `A`, on
average. -/
theorem exists_invented_view {N Q t : ℕ} {η : ℝ} (hμ : IsProduct μ) (agrees : ∀ T ∈ μ.support, Agrees T fixed)
    (unchecked : G.NeverChecks μ fixed) (small : ∀ a T, (reads (G.A a) T).card ≤ N)
    (few : ∀ b msg u, (G.play b msg u).AtMost Q) (enough : N < t * η) :
    ∃ invent : M → Alg U, (∀ msg, (invent msg).AtMost (t * (2 * Q))) ∧
      G.winning μ G.realView - 2 * η ≤ G.winning μ fun a T => (invent (G.message a T)).run T.answer := by
  by_contra! fails
  obtain ⟨invent, good⟩ := exists_inventor hμ agrees unchecked
  have progress (r) (hr : r ≤ t) :
      ∃ Λ, IsLearner Λ ∧ (∀ msg, (Λ msg).AtMost (r * (2 * Q))) ∧ G.unknown μ Λ ≤ N - r * η := by
    induction r with
    | zero =>
      refine ⟨fun _ => ret [], fun _ _ => by simp [dom], fun _ => atMost_ret _, ?_⟩
      exact Law.ex_le_const _ fun a => μ.ex_le_const fun T => by simpa using small a T
    | succ r ih =>
      obtain ⟨Λ, hΛ, spent, left⟩ := ih (by omega)
      obtain ⟨Λ', hΛ', spent', learns⟩ := exists_rehearsal (μ := μ) (fixed := fixed) few hΛ spent invent
      have short := fails (fun msg => (Λ msg).map (invent msg)) fun msg =>
        ((spent msg).map _).mono (Nat.mul_le_mul_right _ (by omega))
      simp only [run_map] at short
      exact ⟨Λ', hΛ', by rwa [Nat.succ_mul], by push_cast; linarith [good Λ hΛ]⟩
  obtain ⟨Λ, -, -, left⟩ := progress t le_rfl
  have : 0 ≤ G.unknown μ Λ := Law.ex_nonneg _ _ fun _ => μ.ex_nonneg _ fun _ => Nat.cast_nonneg _
  linarith

end Game
end NikeParties
