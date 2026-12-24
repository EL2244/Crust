import SemiHonest.Vote.Secrets

/-!
# The vote is impossible without an oracle

This is Theorem 7.1(ii). Stop the conversation at the moment when Bob's no begins to show. Given that prefix and a key, decode
a document by asking, for each position, how Bob would be voting if he had that key. The right key decodes most of the
document. Until then the vote might still be yes, so the same happens when the key was drawn at random. But then the
conversation must hide the document, and there are too few keys for one of them to decode it by chance.
-/

noncomputable section
namespace SemiHonest
namespace Vote
open Classical Finset

variable {κ : ℕ} {M : Type} {ε : ℝ}

/-! ## There are too few keys -/

/-- The two documents differ in at most a tenth of their bits. -/
def Near (c m : Document κ) : Prop := 5 * hammingDist c m ≤ 2 * κ

/-- A Chernoff bound for the volume of a Hamming ball. -/
theorem pr_near_le (c : Document κ) : (unif (Document κ)).pr (Near c) ≤ (3 / 13) ^ κ :=
  calc _ ≤ (unif (Document κ)).ex fun m => (3 / 2) ^ (2 * κ) * ∏ i, if c i ≠ m i then (2 / 3 : ℝ) ^ 5 else 1 := by
        simp only [← prod_filter, prod_const, ← pow_mul]
        refine Law.pr_le_ex _ (fun _ => by positivity) fun m near => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) near) (by positivity))
        rw [← mul_pow]
        norm_num
    _ = ((3 / 2) ^ 2 * ((1 + (2 / 3) ^ 5) / 2) ^ 4) ^ κ := by
        have bit (i) : ((unif Bool).ex fun b => if c i ≠ b then (2 / 3 : ℝ) ^ 5 else 1) = (1 + (2 / 3) ^ 5) / 2 := by
          cases c i <;> simp [ex_unif_bool, add_comm]
        rw [Law.ex_const_mul, ex_unif_prod fun i b => if c i ≠ b then (2 / 3 : ℝ) ^ 5 else 1]
        simp only [bit, prod_const, card_univ, Fintype.card_fin, mul_pow, pow_mul]
    _ ≤ _ := by gcongr ?_ ^ _; norm_num

/-- **Shannon's argument.** However the keys are turned into documents, a random document is unlikely to be near one. -/
theorem pr_some_key_near (large : 32 ≤ κ) (c : Key κ → Document κ) :
    ((unif (Document κ)).pr fun m => ∃ z, Near (c z) m) ≤ 1 / 12 :=
  calc _ ≤ Fintype.card (Key κ) * (3 / 13 : ℝ) ^ κ := Law.pr_exists_le_card_mul_const _ fun z => pr_near_le (c z)
    _ = (4 * (3 / 13)) ^ κ := by simp [pow_mul, mul_pow]
    _ ≤ (4 * (3 / 13)) ^ 32 := pow_le_pow_of_le_one (by norm_num) (by norm_num) large
    _ ≤ 1 / 12 := by norm_num

/-! ## The conversation encrypts the document -/

section
variable (T : Transcripts (Proposal κ) (Ballot κ) M)

/-- Bob's no begins to show: he is four times as likely to send these messages with a no as with a yes. -/
def NoShows (w : List M) : Prop := 4 * T.β (.inl true) w ≤ T.β (.inl false) w

/-- Bit `i` is 0 if a Bob who names the key `z` and the position `i` might well send these messages of a no. -/
def decode (w : List M) (z : Key κ) : Document κ := fun i => T.β (.inr (z, i)) w < T.β (.inl false) w / 2

/-- Bob's no begins to show in the transcript `t`, and the messages up to that moment satisfy `E`. -/
abbrev WhenNoShows (E : List M → Prop) : List M → Prop := Reaches fun w => Shortest (NoShows T) w ∧ E w

/-- Some key decodes most of the document `m` from `w`. -/
def Encrypts (m : Document κ) (w : List M) : Prop := ∃ z, Near (decode T w z) m

/-- Alice supplies a uniformly random key. -/
def randomKey (m : Document κ) : Law (Proposal κ) := (unif (Key κ)).map fun z => (m, some z)

/-- Alice is less than half as likely to send these messages with a drawn key as with a supplied one. -/
def KindShows (m : Document κ) (w : List M) : Prop := 2 * T.mixed.α (.pure (m, none)) w < T.mixed.α (randomKey m) w

/-- The no begins to show with a message of Bob, and the kind of key with a message of Alice. -/
theorem not_both_shortest {m : Document κ} {w : List M} (no : Shortest (NoShows T) w) (kind : Shortest (KindShows T m) w) :
    False := by
  obtain rfl | ⟨w, last, rfl⟩ := w.eq_nil_or_concat'
  · exact absurd no.1 (by norm_num [NoShows, T.β_nil])
  rcases T.mixed.one_sender w last with same | same
  · simpa using kind.2 w (List.prefix_append _ _) (by simpa only [KindShows, same] using kind.1)
  · have same : ∀ y, T.β y (w ++ [last]) = T.β y w := same
    simpa using no.2 w (List.prefix_append _ _) (by simpa only [NoShows, same] using no.1)

end

namespace KeepsSecrets
variable [Finite M] {T : Transcripts (Proposal κ) (Ballot κ) M} (h : KeepsSecrets T ε) (m : Document κ) (z : Key κ)
include h

/-- Bob's no has to show at some time. -/
theorem no_shows : (T.law (m, some z) (.inl false)).pr (¬NoShows T ·) ≤ 8 * ε := by
  obtain ⟨E, far⟩ := h.shows_vote m z
  have inside : ((T.law (m, some z) (.inl false)).pr fun t => E t ∧ ¬NoShows T t) ≤
      4 * (T.law (m, some z) (.inl true)).pr fun t => E t ∧ ¬NoShows T t :=
    T.pr_le_mul fun t ht => by nlinarith [not_le.1 ht.2, T.α_nonneg (m, some z) t]
  have split := (T.law (m, some z) (.inl false)).pr_le_add (E := (¬NoShows T ·)) (F := (¬E ·))
    (G := fun t => E t ∧ ¬NoShows T t) fun t => by tauto
  linarith [(T.law (m, some z) (.inl true)).pr_mono (E := fun t => E t ∧ ¬NoShows T t) fun _ => And.left,
    (T.law (m, some z) (.inl false)).pr_nonneg (¬E ·)]

/-- The right key decodes each bit, or else Alice could tell that Bob was not voting outright. -/
theorem decodes_bit (i : Fin (4 * κ)) :
    (T.law (m, some z) (.inl false)).pr (WhenNoShows T fun w => decode T w z i ≠ m i) ≤ 4 * (2 * ε) := by
  have close := h.ballot m z i
  cases bit : m i <;> rw [bit] at close
  · refine T.pr_reaches_le_of_close ((isFrontier_shortest _).and _) close.symm (by norm_num) fun w hw => ?_
    have : T.β (.inr (z, i)) w < T.β (.inl false) w / 2 := by simpa [decode] using hw.2
    nlinarith [T.α_nonneg (m, some z) w, T.β_nonneg (.inl false) w]
  · refine T.pr_reaches_le_of_close ((isFrontier_shortest _).and _) close (by norm_num) fun w hw => ?_
    have : T.β (.inl false) w / 2 ≤ T.β (.inr (z, i)) w := by simpa [decode] using hw.2
    have shows : 4 * T.β (.inl true) w ≤ T.β (.inl false) w := hw.1.1
    nlinarith [T.α_nonneg (m, some z) w]

/-- So by Markov's inequality it decodes most of the document. -/
theorem decodes (pos : 0 < κ) :
    (T.law (m, some z) (.inl false)).pr (WhenNoShows T fun w => ¬Near (decode T w z) m) ≤ 80 * ε := by
  let wrong (t : List M) := univ.filter fun i => WhenNoShows T (fun w => decode T w z i ≠ m i) t
  have κ_pos : (0 : ℝ) < κ := by exact_mod_cast pos
  have mean : ((T.law (m, some z) (.inl false)).ex fun t => (#(wrong t) : ℝ)) ≤ 4 * κ * (4 * (2 * ε)) := by
    rw [Law.ex_card_filter]
    exact (sum_le_sum fun i _ => h.decodes_bit m z i).trans (by simp)
  calc _ ≤ (T.law (m, some z) (.inl false)).pr fun t => 2 * κ / 5 ≤ (#(wrong t) : ℝ) := by
        refine Law.pr_mono _ fun t ⟨w, ⟨first, far⟩, p⟩ => ?_
        have : hammingDist (decode T w z) m ≤ #(wrong t) :=
          card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, w, ⟨first, (mem_filter.1 hi).2⟩, p⟩
        have : 2 * κ ≤ 5 * #(wrong t) := by unfold Near at far; omega
        have : (2 * κ : ℝ) ≤ 5 * #(wrong t) := by exact_mod_cast this
        linarith
    _ ≤ _ := (Law.pr_ge_le _ (fun _ => by positivity) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 (by linarith))

/-- Until the no shows, the vote may still be yes, and so Alice must treat both kinds of key alike. -/
theorem kind_hidden : (T.mixed.law (randomKey m) (.inl false)).pr (WhenNoShows T (KindShows T m)) ≤ 8 * (2 * ε) :=
  calc _ ≤ (T.mixed.law (randomKey m) (.inl false)).pr (Reaches fun w => Shortest (KindShows T m) w ∧ ¬NoShows T w) := by
        refine Law.pr_mono _ fun t ⟨w, ⟨first, kind⟩, p⟩ => ?_
        obtain ⟨w', first', p'⟩ := reaches_shortest kind
        exact ⟨w', ⟨first', fun no => not_both_shortest T first (first.2 w' p' no ▸ first')⟩, p'.trans p⟩
    _ ≤ _ := by
        refine T.mixed.pr_reaches_le_of_close (x₂ := randomKey m) (x₃ := .pure (m, none)) (y₂ := .inl true) (y₃ := .inl true)
          ((isFrontier_shortest _).and _) (h.kind m) (by norm_num) fun w hw => ?_
        have kind : 2 * T.mixed.α (.pure (m, none)) w < T.mixed.α (randomKey m) w := hw.1.1
        have no : T.mixed.β (.inl false) w < 4 * T.mixed.β (.inl true) w := not_le.1 hw.2
        nlinarith [T.mixed.α_nonneg (randomKey m) w, T.mixed.β_nonneg (.inl true) w]

/-- Even when the key is drawn and Bob votes no outright, the conversation often encrypts the document. -/
theorem encrypts (pos : 0 < κ) : 1 / 2 - 52 * ε ≤ (T.law (m, none) (.inl false)).pr (WhenNoShows T (Encrypts T m)) := by
  have supplied : 1 - 88 * ε ≤ (T.mixed.law (randomKey m) (.inl false)).pr (WhenNoShows T (Encrypts T m)) := by
    refine (unif (Key κ)).const_le_ex (φ := fun z => (T.law (m, some z) (.inl false)).pr _) fun z => ?_
    have := (T.law (m, some z) (.inl false)).pr_le_add (E := NoShows T) (F := WhenNoShows T (Encrypts T m))
      (G := WhenNoShows T fun w => ¬Near (decode T w z) m) fun t no =>
        let ⟨w, first, p⟩ := reaches_shortest no
        (Classical.em (Near (decode T w z) m)).imp (fun near => ⟨w, ⟨first, z, near⟩, p⟩) fun far => ⟨w, ⟨first, far⟩, p⟩
    linarith [h.no_shows m z, h.decodes m z pos, (T.law (m, some z) (.inl false)).pr_not (NoShows T)]
  let Both := WhenNoShows T fun w => Encrypts T m w ∧ ¬KindShows T m w
  have split := (T.mixed.law (randomKey m) (.inl false)).pr_le_add (E := WhenNoShows T (Encrypts T m))
    (F := WhenNoShows T (KindShows T m)) (G := Both) fun t ⟨w, ⟨first, e⟩, p⟩ =>
      (Classical.em (KindShows T m w)).imp (fun k => ⟨w, ⟨first, k⟩, p⟩) fun k => ⟨w, ⟨first, e, k⟩, p⟩
  have drawn : (T.mixed.law (randomKey m) (.inl false)).pr Both ≤ 2 * (T.law (m, none) (.inl false)).pr Both :=
    T.mixed.pr_reaches_le_mul (x₂ := .pure (m, none)) (y₂ := .inl false) ((isFrontier_shortest _).and _) fun w hw => by
      nlinarith [not_lt.1 hw.2.2, T.mixed.β_nonneg (.inl false) w]
  have weaken := (T.law (m, none) (.inl false)).pr_mono (E := Both) (E' := WhenNoShows T (Encrypts T m))
    fun t ⟨w, ⟨first, e, _⟩, p⟩ => ⟨w, ⟨first, e⟩, p⟩
  linarith [h.kind_hidden m]

/-- But then the conversation says nothing about the document. -/
theorem error_large (large : 32 ≤ κ) : 1 / 128 < ε := by
  obtain ⟨ν, hides⟩ := h.document
  have often : 1 / 2 - 53 * ε ≤ (unif (Document κ)).ex fun m => ν.pr (WhenNoShows T (Encrypts T m)) :=
    Law.const_le_ex _ fun m => by linarith [h.encrypts m (by omega), (hides m).pr_le (WhenNoShows T (Encrypts T m))]
  have seldom : ((unif (Document κ)).ex fun m => ν.pr (WhenNoShows T (Encrypts T m))) ≤ 1 / 12 := by
    refine (Law.ex_comm _ ν _).trans_le (ν.ex_le_const (φ := fun t => (unif _).pr fun m => WhenNoShows T (Encrypts T m) t)
      fun t => ?_)
    by_cases stops : Reaches (Shortest (NoShows T)) t
    · obtain ⟨w, first, p⟩ := stops
      refine le_trans (Law.pr_mono _ fun m ⟨w', ⟨first', e⟩, p'⟩ => ?_) (pr_some_key_near large (decode T w))
      exact (isFrontier_shortest _).unique first' first p' p ▸ e
    · rw [Law.pr_eq_zero _ fun m ⟨w, ⟨first, _⟩, p⟩ => stops ⟨w, first, p⟩]
      norm_num
  linarith

end KeepsSecrets
end Vote

/-- **Theorem 7.1(ii).** -/
theorem vote_without_oracle : VoteWithoutOracle := fun _ large _ no secure =>
  lt_irrefl _ ((Vote.keepsSecrets_of_secure no secure).error_large large)

end SemiHonest
