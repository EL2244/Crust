import RangeAvoidance.FindRoot.Efficient

/-!
# Finding a root label (Lemma 8.13)

If a word is compressible, and Merlin has a short description of the encoding of its labels, then the oracle finds the
root label. The algorithm starts with any table that passes the local test nearly everywhere, corrects it row by row from
the leaves up, and reads the top row. The oracle may steer every guess on the way, but each row ends exactly right.

The row `d` holds the labels at the depth `d`, and `t` is the number of iterations that are left for it.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {T : α → Task Ω}

namespace Task

/-- The candidate `τ` encodes a labeling with the property `P`. -/
def Guesses (T : Task Ω) (ω : Ω) (τ : Str T.N) (P : Labeling T.N T.h → Prop) : Prop :=
  ∃ c, T.scheme.DecodesTo (T.table ω τ) c ∧ P c

/-- `best` is the canonical labeling, and some candidate describes its encoding. -/
def Honest (T : Task Ω) (ω : Ω) (best : Labeling T.N T.h) : Prop :=
  IsCanonical (T.G ω) (T.word ω) best ∧ ∃ τ, T.table ω τ = T.scheme.encode best

namespace Efficient

/-- **The first guess** is any candidate that passes the local test nearly everywhere. -/
theorem first_guess (hT : Efficient e T K) :
    Finds e K.merlin fun a ω τ => ∀ best, (T a).Honest ω best → (T a).Guesses ω τ fun _ => True := by
  have := hT.G.inputs
  refine (hT.search (fun _ _ _ _ => True) (.of_ptime (.const true) fun _ _ => by simp)).map
    (fun _ o => o.getD fun _ => 0) (by ptime) ?_
  rintro a ω (_ | τ) found best ⟨-, τ', honest⟩
  · have := found τ'
    rw [honest, Scheme.meanCost_encode] at this
    norm_num at this
  · obtain ⟨c, decodes, -⟩ := Scheme.of_meanCost_le found
    exact ⟨c, decodes, trivial⟩

/-- **One iteration.** Ask Merlin for a better guess, and keep the old one if he has none. Either way the bound falls. -/
theorem improve {d t : α → ℕ} {τ : ∀ a, Str (T a).N} (hT : Efficient e T K) (hd : PTime e d) (ht : PTime e t)
    (hτ : PTime e τ) (le : ∀ a, d a ≤ (T a).h) : Finds e K.merlin fun a ω τ' => ∀ best, (T a).Honest ω best →
      (T a).Guesses ω (τ a) (Within ((T a).G ω) ((T a).word ω) best (d a) (t a + 1)) →
      (T a).Guesses ω τ' (Within ((T a).G ω) ((T a).word ω) best (d a) (t a)) := by
  refine (hT.search (fun a ω => (T a).scheme.Beats ((T a).G ω) ((T a).word ω) (d a) (t a) ((T a).table ω (τ a)))
    (hT.decides_beats hd ht hτ)).map (fun a o => o.getD (τ a)) (by ptime) ?_
  rintro a ω (_ | τ') found best ⟨canonical, τ₀, honest⟩ ⟨c, decodes, old⟩
  · exact ⟨c, decodes, Scheme.within_of_expensive canonical (le a) decodes old (honest ▸ found τ₀)⟩
  · exact Scheme.within_of_cheap canonical (le a) decodes old found

/-- **One phase.** If the views at the depth `d + 1` are right, then polynomially many iterations make those at `d` right. -/
theorem correct_row {d : α → ℕ} {τ : ∀ a, Str (T a).N} (hT : Efficient e T K) (hd : PTime e d) (hτ : PTime e τ)
    (le : ∀ a, d a ≤ (T a).h) : Finds e K.merlin fun a ω τ' => ∀ best, (T a).Honest ω best →
      (T a).Guesses ω (τ a) (·.view (d a + 1) = best.view (d a + 1)) → (T a).Guesses ω τ' (·.view (d a) = best.view (d a)) := by
  have := hT.G.inputs
  have := hT.h
  have hn : PTime e fun a => iterations (T a).N (T a).h := by unfold iterations; ptime
  refine (Finds.loop (fun a ω i τ => ∀ best, (T a).Honest ω best →
    (T a).Guesses ω τ (Within ((T a).G ω) ((T a).word ω) best (d a) (iterations (T a).N (T a).h - i))) (by ptime) hn hτ
    ?_).mono fun a ω τ' h best honest ⟨c, decodes, below⟩ => ?_
  · have hT' := (hT.weaken (ι := fun _ => ℕ)).weaken (ι := fun p => Str (T p.1).N)
    have step := hT'.improve (d := fun p => d p.1.1) (t := fun p => iterations (T p.1.1).N (T p.1.1).h - (p.1.2 + 1))
      (τ := fun p => p.2) (by ptime) (by ptime) .var fun p => le p.1.1
    refine step.mono fun p ω τ' h lt old best honest => h best honest ?_
    rw [show iterations (T p.1.1).N (T p.1.1).h - (p.1.2 + 1) + 1 = iterations (T p.1.1).N (T p.1.1).h - p.1.2 by omega]
    exact old best honest
  · obtain ⟨c', decodes', within⟩ :=
      h (fun best' honest' => ⟨c, decodes, within_start (honest.1.unique honest'.1 ▸ below)⟩) best honest
    rw [Nat.sub_self] at within
    exact ⟨c', decodes', within.exact⟩

/-- **All phases,** from the leaves up. -/
theorem correct_all (hT : Efficient e T K) :
    Finds e K.merlin fun a ω τ => ∀ best, (T a).Honest ω best → (T a).Guesses ω τ (·.view 0 = best.view 0) := by
  have := hT.G.inputs
  have := hT.h
  refine hT.first_guess.bind ((Finds.loop (n := fun p => (T p.1).h + 1) (fun p ω i τ => ∀ best, (T p.1).Honest ω best →
    (T p.1).Guesses ω τ (·.view ((T p.1).h + 1 - i) = best.view ((T p.1).h + 1 - i))) (by ptime) (by ptime) .var ?_).mono
    fun p ω τ h start => ?_)
  · have hT' := ((hT.weaken (ι := fun a => Str (T a).N)).weaken (ι := fun _ => ℕ)).weaken (ι := fun p => Str (T p.1.1).N)
    have step := hT'.correct_row (d := fun p => (T p.1.1.1).h - p.1.2) (τ := fun p => p.2) (by ptime) .var
      fun _ => Nat.sub_le _ _
    refine step.mono fun p ω τ h lt old best honest => ?_
    rw [Nat.add_sub_add_right]
    refine h best honest ?_
    rw [← Nat.sub_add_comm (Nat.le_of_lt_succ lt)]
    exact old best honest
  · simpa only [Nat.sub_self] using h fun best honest =>
      let ⟨c, decodes, _⟩ := start best honest
      ⟨c, decodes, c.view_below best⟩

/-- **Reading the top row.** A label that the table shows at most positions is found by one more search. (The paper asks
for it bit by bit.) -/
theorem read_top {τ : ∀ a, Str (T a).N} (hT : Efficient e T K) (hτ : PTime e τ) :
    Finds e K.merlin fun a ω x => ∀ x', (T a).Guesses ω (τ a) (∀ pos, ·.row 0 pos = x') → x = x' := by
  have := hT.G.inputs
  have := hT.scheme.code.read
  refine (Finds.cheap (M := fun _ => 10)
    (fun a ω x pos => if ((T a).scheme.code.read ((T a).table ω (τ a) pos)).1 ≠ x then 10 else 0)
    (((hT.weaken (ι := fun a => Str (T a).N × Str (T a).h)).entry hτ.weaken PTime.var.snd).apply
      (fun p v => if ((T p.1).scheme.code.read v).1 ≠ p.2.1 then 10 else 0) (by ptime))
    hT.G.inputs hT.h (.const 10) fun _ _ _ _ => by split <;> omega).map (fun _ o => o.getD fun _ => 0) (by ptime) ?_
  rintro a ω o found x' ⟨c, decodes, top⟩
  have rare : (unif _).pr (fun pos => ((T a).scheme.code.read ((T a).table ω (τ a) pos)).1 ≠ x') ≤ 1 / 100 :=
    (Law.pr_mono _ fun pos => mt fun eq => (congrArg Prod.fst eq).trans (top pos)).trans decodes
  simp only [Nat.cast_ite, Law.ex_ite, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero] at found
  cases o with
  | none => linarith [found x']
  | some x =>
    rw [Option.elim_some] at found
    obtain ⟨pos, -, good⟩ := Law.exists_not_of_pr_lt_one _ ((Law.pr_or_le (unif _)
      (fun pos => ((T a).scheme.code.read ((T a).table ω (τ a) pos)).1 ≠ x)
      fun pos => ((T a).scheme.code.read ((T a).table ω (τ a) pos)).1 ≠ x').trans_lt (by linarith))
    rw [not_or, not_not, not_not] at good
    exact good.1.symm.trans good.2

/-- **Lemma 8.13.** If the word has a root label, and some candidate describes the encoding of its labels, then the root
label is found, whatever the answers to the borderline questions. -/
theorem find_root (hT : Efficient e T K) (room : ∀ a, (T a).N * 2 ≤ (T a).B) :
    Finds e K.merlin fun a ω x => ∀ root, IsRoot ((T a).G ω) (T a).h ((T a).word ω) root →
      (∃ τ, (T a).table ω τ = (T a).scheme.encode (expansion ((T a).G ω) (T a).h root)) → x = root :=
  hT.correct_all.bind <| (hT.weaken.read_top .var).mono fun p ω _ read corrected root isRoot honest =>
    let ⟨c, decodes, top⟩ := corrected _ ⟨isRoot.isCanonical (room p.1), honest⟩
    read root ⟨c, decodes, fun pos =>
      (congrArg Prod.fst (congrFun top pos)).trans (row_expansion ((T p.1).G ω) root (Nat.zero_le _) pos)⟩

end Efficient

end Task

end RangeAvoidance
