import OneWayActions.Tables.Luck

/-!
# One random string is as good as another

Copy the entries that an algorithm has read to other places in a fresh table. Unless the algorithm has guessed an encoding,
the result is again a fresh table. This is step (3) in the proof of Lemma 5.5, and it also gives the coupling of Lemma 5.3.
-/

noncomputable section
namespace OneWayActions
open Cryptography Classical

variable {I α : Type}

/-- The table `G`, overwritten with `F i` at `π i` for every `i` in `K`. -/
def paste (π : I → I) (K : Set I) (F G : Table I) : Table I := Function.extend (K.domRestrict π) (K.domRestrict F) G

theorem paste_apply {π : I → I} {K : Set I} (inj : Set.InjOn π K) (F G : Table I) {i : I} (mem : i ∈ K) :
    paste π K F G (π i) = F i :=
  inj.injective.extend_apply (K.domRestrict F) G ⟨i, mem⟩

theorem paste_of_forall_ne {π : I → I} {K : Set I} (F G : Table I) {u : I} (h : ∀ i ∈ K, π i ≠ u) :
    paste π K F G u = G u :=
  Function.extend_apply' _ _ _ fun ⟨i, eq⟩ => h i.1 i.2 eq

theorem paste_congr {π : I → I} {K : Set I} {F G G' : Table I} {u : I} (h : (∀ i ∈ K, π i ≠ u) → G u = G' u) :
    paste π K F G u = paste π K F G' u := by
  simp only [paste, Function.extend_def]
  split_ifs with pasted
  · rfl
  · exact h fun i mem eq => pasted ⟨⟨i, mem⟩, eq⟩

variable [Entries I]

/-- Without guesses, an algorithm learns only what it reads. So its runs on two tables can part ways only at an entry that
both runs read. -/
theorem asked_eq_of_no_guess {F F' : Table I} (M : TableAlg I α)
    (unread : ∀ i, F i ≠ F' i → .read i ∈ M.asked F.reply → .read i ∉ M.asked F'.reply)
    (noGuess : ∀ i, F i ≠ F' i → IsEncoding i →
      ¬Guesses (M.asked F.reply) i (F i) ∧ ¬Guesses (M.asked F'.reply) i (F' i)) : M.asked F.reply = M.asked F'.reply := by
  induction M with
  | ret a => rfl
  | ask x next ih =>
    simp only [QueryAlg.asked_ask, List.mem_cons, guesses_cons] at unread noGuess ⊢
    have other (i : I) (differs : F i ≠ F' i) : x ≠ .read i := fun eq => unread i differs (.inl eq.symm) (.inl eq.symm)
    have same : F.reply x = F'.reply x := reply_eq_iff.2 fun i hits => by
      by_contra differs
      cases x with
      | read j => exact other i differs (congrArg Lookup.read (hits.elim Eq.symm Eq.symm))
      | invert y =>
        rcases hits with ⟨encoding, rfl⟩ | ⟨encoding, rfl⟩
        · exact (noGuess i differs encoding).1 (.inl rfl)
        · exact (noGuess i differs encoding).2 (.inl rfl)
    rw [same] at unread noGuess ⊢
    refine congrArg _ (ih _ (fun i differs mem mem' => unread i differs (.inr mem) (.inr mem')) fun i differs encoding => ?_)
    exact (noGuess i differs encoding).imp (mt fun guess => .inr ⟨other i differs, guess⟩)
      (mt fun guess => .inr ⟨other i differs, guess⟩)

/-- The entries of `U` that `M` reads. -/
def readSet (U : Finset I) (M : TableAlg I α) (F : Table I) : Set I := {i | i ∈ U ∧ .read i ∈ M.asked F.reply}

variable {π : I → I} {U U' : Finset I} {F₀ G₀ F G F' G' : Table I} {M : TableAlg I α}

/-- The pasted table shows which entries were read, since one can run the algorithm again on the pasted strings. -/
theorem readSet_eq_of_paste_eq (mem : F ∈ (redraw U F₀).support) (mem' : F' ∈ (redraw U F₀).support)
    (unlucky : ¬Lucky U F (M.asked F.reply)) (unlucky' : ¬Lucky U F' (M.asked F'.reply))
    (inj : Set.InjOn π (readSet U M F)) (inj' : Set.InjOn π (readSet U M F'))
    (same : paste π (readSet U M F) F G = paste π (readSet U M F') F' G') : readSet U M F = readSet U M F' := by
  have drawn (i : I) (differs : F i ≠ F' i) : i ∈ U := by
    by_contra fixed
    exact differs (((mem_support_redraw.1 mem).2 i fixed).trans ((mem_support_redraw.1 mem').2 i fixed).symm)
  rw [readSet, readSet, asked_eq_of_no_guess (F := F) (F' := F') M]
  · refine fun i differs read read' => differs ?_
    rw [← paste_apply inj F G ⟨drawn i differs, read⟩, same, paste_apply inj' F' G' ⟨drawn i differs, read'⟩]
  · exact fun i differs encoding => ⟨fun guess => unlucky ⟨i, drawn i differs, encoding, guess⟩,
      fun guess => unlucky' ⟨i, drawn i differs, encoding, guess⟩⟩

/-- For a fixed set `K`, a table is exactly as likely to come from pasting as from a fresh draw. -/
theorem mass_paste (sameWidth : ∀ i, width (π i) = width i) {K : Finset I} (sub : K ⊆ U) (inj : Set.InjOn π K)
    (fresh : K.image π ⊆ U') (memF : F ∈ (redraw U F₀).support) (memG : G ∈ (redraw U' G₀).support) :
    (redraw U' G₀).mass (paste π K F G) = ((redraw U F₀).pr fun F' => ∀ i ∈ K, F' i = F i) *
      (redraw U' G₀).pr fun G' => ∀ u ∈ U' \ K.image π, G' u = G u := by
  obtain ⟨lengthsF, -⟩ := mem_support_redraw.1 memF
  obtain ⟨lengthsG, fixed⟩ := mem_support_redraw.1 memG
  have possible : paste π K F G ∈ (redraw U' G₀).support := by
    refine mem_support_redraw.2 ⟨fun u mem => ?_, fun u notMem => ?_⟩
    · by_cases pasted : ∃ i ∈ K, π i = u
      · obtain ⟨i, hi, rfl⟩ := pasted
        rw [paste_apply inj F G hi, sameWidth, lengthsF i (sub hi)]
      · rw [paste_of_forall_ne F G fun i hi eq => pasted ⟨i, hi, eq⟩, lengthsG u mem]
    · rw [paste_of_forall_ne F G fun i hi eq => notMem (fresh (Finset.mem_image.2 ⟨i, hi, eq⟩)), fixed u notMem]
  rw [mass_redraw possible, pr_redraw_agree sub fun i mem => lengthsF i (sub mem),
    pr_redraw_agree Finset.sdiff_subset fun u mem => lengthsG u (Finset.sdiff_subset mem),
    ← Finset.prod_sdiff fresh, Finset.prod_image inj, mul_comm]
  simp only [sameWidth]

/-- **Pasting keeps the law.** As long as the algorithm has no luck and the entries that it reads go to distinct fresh
entries, no event is likelier for the pasted table than for a fresh one. -/
theorem pr_paste_le (sameWidth : ∀ i, width (π i) = width i) (U U' : Finset I) (F₀ G₀ : Table I)
    (M : TableAlg I α) (E : Table I → Prop) :
    ((redraw U F₀).ex fun F => (redraw U' G₀).pr fun G =>
      ¬Lucky U F (M.asked F.reply) ∧ Set.InjOn π (readSet U M F) ∧ (∀ i ∈ readSet U M F, π i ∈ U') ∧
        E (paste π (readSet U M F) F G)) ≤ (redraw U' G₀).pr E := by
  let good (F : Table I) := ¬Lucky U F (M.asked F.reply) ∧ Set.InjOn π (readSet U M F) ∧ ∀ i ∈ readSet U M F, π i ∈ U'
  suffices (((redraw U F₀).prod (redraw U' G₀)).pr fun x => good x.1 ∧ E (paste π (readSet U M x.1) x.1 x.2)) ≤
      (redraw U' G₀).pr E by simpa only [Law.pr_prod, good, and_assoc] using this
  refine pr_and_comp_le (good := fun x : Table I × Table I => good x.1)
    (f := fun x => paste π (readSet U M x.1) x.1 x.2) ?_ E
  rintro ⟨F, G⟩ mem ⟨unlucky, inj, fresh⟩
  obtain ⟨memF, memG⟩ := Law.mem_support_prod.1 mem
  obtain ⟨K, sub, hK⟩ : ∃ K ⊆ U, readSet U M F = K :=
    ⟨U.filter fun i => .read i ∈ M.asked F.reply, Finset.filter_subset _ _, by simp [readSet]⟩
  have injK : Set.InjOn π K := hK ▸ inj
  have freshK : K.image π ⊆ U' := Finset.image_subset_iff.2 fun i hi => fresh i (hK.symm.subset hi)
  dsimp only
  rw [hK, mass_paste sameWidth sub injK freshK memF memG, ← Law.pr_prod_and]
  -- Any other pair with the same pasted table has the same set `K`.
  refine Law.pr_mono_support _ ?_
  rintro ⟨F', G'⟩ mem' ⟨⟨unlucky', inj', -⟩, same⟩
  dsimp only at same
  rw [readSet_eq_of_paste_eq (G := G') (G' := G) (Law.mem_support_prod.1 mem').1 memF unlucky' unlucky inj' inj
    (same.trans (by rw [hK])), hK] at same
  refine ⟨fun i hi => ?_, fun u hu => ?_⟩
  · simpa only [paste_apply injK _ _ hi] using congrFun same (π i)
  · have missed (i : I) (hi : i ∈ (K : Set I)) : π i ≠ u := fun eq =>
      (Finset.mem_sdiff.1 hu).2 (Finset.mem_image.2 ⟨i, hi, eq⟩)
    simpa only [paste_of_forall_ne _ _ missed] using congrFun same u

end OneWayActions
