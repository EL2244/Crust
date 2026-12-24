import EKEX.Sanity.Admissible
import EKEX.Definitions.Program
import EKEX.Run.Numbers

/-! # The bits are hidden only from an Eve whose gates are counted

Whatever two parties agree on in a conversation, a table of all conversations knows as well. So security cannot come from messages that say
too little. -/

noncomputable section
namespace EKEX
open Complexity

/-- The pairs of coins with one conversation form a rectangle. So some coins of Alice that fit the conversation do as well as her own. -/
theorem exists_impostor {X Y Z : Type} [Finite X] [Finite Y] [Finite Z] [Nonempty X] [Nonempty Y] {T : X × Y → Z}
    (rectangle : ∀ a b a' b', T (a, b) = T (a', b') → T (a', b) = T (a, b)) (ψ : X × Y → ℝ) :
    ∃ pick : Z → X, (∀ c, T (pick (T c), c.2) = T c) ∧ ((unif (X × Y)).ex fun c => ψ (pick (T c), c.2)) ≤ (unif (X × Y)).ex ψ := by
  classical
  letI := Fintype.ofFinite X; letI := Fintype.ofFinite Y; letI := Fintype.ofFinite Z
  let u (z : Z) (a : X) : ℝ := ∑ b, if ∃ a₀, T (a₀, b) = z then ψ (a, b) else 0
  have best (z : Z) : ∃ a : X, ∀ a₀ b₀, T (a₀, b₀) = z → (∃ b, T (a, b) = z) ∧ u z a ≤ u z a₀ := by
    by_cases h : ∃ a b, T (a, b) = z
    · obtain ⟨a, mem, least⟩ := Finset.exists_min_image (Finset.univ.filter fun a => ∃ b, T (a, b) = z) (u z) (by simpa [Finset.Nonempty] using h)
      exact ⟨a, fun a₀ b₀ e => ⟨by simpa using mem, least a₀ (by simpa using ⟨b₀, e⟩)⟩⟩
    · exact ⟨Classical.arbitrary X, fun a₀ b₀ e => (h ⟨a₀, b₀, e⟩).elim⟩
  choose pick best using best
  refine ⟨pick, fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨b', e⟩ := (best _ a b rfl).1
    exact rectangle a b _ b' e.symm
  rw [ex_unif, ex_unif]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have split (f : Z → X × Y → ℝ) : ∑ c, f (T c) c = ∑ a, ∑ z, ∑ b, if T (a, b) = z then f z (a, b) else 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]; simp
  rw [split fun z c => ψ (pick z, c.2), split fun _ c => ψ c]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ => ?_
  by_cases h : ∃ b₀, T (a, b₀) = z
  · obtain ⟨b₀, e⟩ := h
    have same (b) : T (a, b) = z ↔ ∃ a₀, T (a₀, b) = z := ⟨fun h => ⟨a, h⟩, fun ⟨a₀, h⟩ => (rectangle a₀ b a b₀ (h.trans e.symm)).trans h⟩
    simpa only [same] using (best z a b₀ e).2
  · simp [not_exists.1 h]

/-- **A conversation hides nothing from an unbounded Eve.** From the bits that were sent she computes a string that is as close to Bob's as
Alice's is. -/
theorem Implementation.TwoParty.exists_guess {P : Protocol} {I : Implementation P} {turns s : ℕ} (h : I.TwoParty turns s) (l : Fin 8)
    (Far : (kept alice bob : Fin P.runs → Bool) → Prop) : ∃ guess : (Fin I.length → Bool) → Fin P.runs → Bool,
    ((law I.play).pr fun x => ∃ B, x.1 l = .completed B ∧ Far B.kept (guess (I.encode B.messages)) B.bob) ≤
      (law I.play).pr fun x => ∃ B, x.1 l = .completed B ∧ Far B.kept B.alice B.bob := by
  classical
  obtain ⟨turn, h⟩ := h
  obtain ⟨speak, ⟨hers, -, her⟩, ⟨his, -, him⟩, -⟩ := h l
  set T : Coins × Coins → Fin I.length → Bool := fun c => I.sent ((I.play c).1 l) with hT
  have all (c) : (fun i => (decide ((turn i).val < turns) && T c i)) = T c := funext fun i => by simp
  have rectangle (a b a' b') (e : T (a, b) = T (a', b')) : T (a', b) = T (a, b) := by
    rw [← all, ← all (a, b)]
    suffices ∀ t ≤ turns, (fun i => (decide ((turn i).val < t) && T (a', b) i)) = fun i => (decide ((turn i).val < t) && T (a, b) i) from this _ le_rfl
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro lt
      obtain ⟨circuit, -, tells⟩ := speak t lt
      have ih := ih (by omega)
      by_cases even : t % 2 = 0
      · simp only [even, ite_true] at tells
        refine (tells (a', b)).symm.trans (Eq.trans ?_ ((tells (a', b')).trans ?_))
        · exact congrArg (fun w => circuit (a', w)) (ih.trans (by rw [e]))
        · change (fun i => (decide ((turn i).val < t + 1) && T (a', b') i)) = _
          rw [e]
      · simp only [even, ite_false] at tells
        exact (tells (a', b)).symm.trans ((congrArg (fun w => circuit (b, w)) ih).trans (tells (a, b)))
  obtain ⟨pick, fits, better⟩ := exists_impostor rectangle fun c =>
    if ∃ B, (I.play c).1 l = .completed B ∧ Far B.kept B.alice B.bob then 1 else 0
  refine ⟨fun z => ((hers (pick z, z)).getD default).2, ?_⟩
  rw [pr_law, pr_law]
  refine le_trans (Law.pr_mono _ fun c ⟨B, completed, far⟩ => ?_) better
  have sent : T c = I.encode B.messages := by simp only [hT, completed, Implementation.sent]
  have bob := (him (pick (T c), c.2)).symm.trans ((congrArg (fun w => his (c.2, w)) (((all _).trans (fits c)).trans (all c).symm)).trans (him c))
  have alice := (congrArg (fun w => hers (pick (T c), w)) ((all _).trans (fits c))).symm.trans (her (pick (T c), c.2))
  dsimp only at bob alice far
  rw [completed] at bob
  cases e : (I.play (pick (T c), c.2)).1 l with
  | stopped _ => rw [e] at bob; cases bob
  | completed B' =>
    rw [e] at bob alice
    obtain ⟨kept, bob⟩ := Prod.mk.inj (Option.some.inj bob)
    refine ⟨B', rfl, ?_⟩
    rw [← sent, alice] at far
    rw [kept, bob]
    exact far

/-- **The messages of eKEX determine Bob's string,** up to the four bits that Alice also has to search for, in every program that two
parties can run. -/
theorem messages_determine_bits (swap : Bool) (I : Implementation (eKEX.protocol swap)) (admissible : I.Admissible) {turns s : ℕ}
    (h : I.TwoParty turns s) (l : Fin 8) : ∃ guess : (Fin I.length → Bool) → Fin _ → Bool,
    0.996 ≤ (law I.play).pr fun x => ∃ B, x.1 l = .completed B ∧ 269 ≤ B.keptCount ∧
      hammingDist B.bobString (fun i => B.kept i && guess (I.encode B.messages) i) ≤ 4 := by
  classical
  obtain ⟨guess, close⟩ := h.exists_guess l fun kept alice bob =>
    ¬(269 ≤ (Finset.univ.filter fun i => kept i).card ∧ hammingDist (fun i => kept i && bob i) (fun i => kept i && alice i) ≤ 4)
  refine ⟨guess, ?_⟩
  have far := close.trans (Law.pr_mono _ (E' := fun x => ∃ B, x.1 l = .completed B ∧ ¬(eKEX.protocol swap).Accepts B)
    fun _ ⟨B, e, h⟩ => ⟨B, e, fun a => h ⟨a.1, a.2.2⟩⟩)
  have rare := (abs_le.1 (admissible.plays l fun B => ¬(eKEX.protocol swap).Accepts B)).2
  have done := (abs_le.1 (admissible.plays l fun _ => True)).1
  have fails : ((eKEX.protocol swap).batch.pr fun B => ¬(eKEX.protocol swap).Accepts B) ≤ 0.0038 := (eKEX_hasNumbers swap).failure
  let Near (B : Batch _ _) := 269 ≤ B.keptCount ∧ hammingDist B.bobString (fun i => B.kept i && guess (I.encode B.messages) i) ≤ 4
  have either := (Law.pr_mono (law I.play) (E := fun x => ∃ B, x.1 l = .completed B ∧ True)
    (E' := fun x => (∃ B, x.1 l = .completed B ∧ Near B) ∨ ∃ B, x.1 l = .completed B ∧ ¬Near B)
    fun x ⟨B, e, _⟩ => (em (Near B)).imp (⟨B, e, ·⟩) (⟨B, e, ·⟩)).trans (Law.pr_or_le _ _ _)
  rw [Law.pr_true] at done
  have small : (1 / 2 ^ 70 + 1 / 2 ^ 256 : ℝ) ≤ 0.0001 := by norm_num
  have far : ((law I.play).pr fun x => ∃ B, x.1 l = .completed B ∧ ¬Near B) ≤ _ := far
  change _ ≤ (law I.play).pr fun x => ∃ B, x.1 l = .completed B ∧ Near B
  linarith

end EKEX
