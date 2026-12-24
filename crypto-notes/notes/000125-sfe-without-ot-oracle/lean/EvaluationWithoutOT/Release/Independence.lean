import EvaluationWithoutOT.Release.Eavesdropper
import EvaluationWithoutOT.Release.Tiles
import EvaluationWithoutOT.Learner

/-!
# Gradual release leaves the views independent (Lemmas 7.5 and 7.6, Theorem 7.4)

Every answer that involves both parties' secrets is known to Eve. It consists of a verdict on each party's tags, and
perhaps a tile. Since the tile is a rectangle, these are facts about one party at a time. So if two sessions look alike
to Eve, then we may combine Alice's part of the first with Bob's part of the second, and nobody notices.
-/

noncomputable section
namespace EvaluationWithoutOT.Release
open Shared
variable {Z : Type} {E : Release Z} {d : ℕ} {st : Status} {x y : Word → ℕ}

/-- This is the only use of the absence of an embedded OR. -/
theorem verdict_mixed (rect : Rectangular E.tile) {r r' s : Role → Option ℕ} (same : E.verdict r = E.verdict r')
    (each : ∀ j, s j = r j ∨ s j = r' j) : E.verdict r = E.verdict s := by
  have cross {a b a' b' : Option ℕ}
      (h : Reply.verdict a.isSome b.isSome (Option.map₂ E.tile a b) =
        .verdict a'.isSome b'.isSome (Option.map₂ E.tile a' b')) :
      Reply.verdict a.isSome b.isSome (Option.map₂ E.tile a b) =
        .verdict a.isSome b'.isSome (Option.map₂ E.tile a b') := by
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp [Option.map₂] at h ⊢
    exact (rect _ _ _ _ h).symm
  unfold verdict at *
  rcases each false with e | e <;> rcases each true with e' | e' <;> rw [e, e']
  exacts [cross same, same.trans (cross same.symm), same]

/-- The cells that a party may have read in private: all those of a key that only it has, and those of a known key at
the words that it has presented. -/
def privateCells (E : Release Z) (d : ℕ) (st : Status) (b : Dealings Request (Reply Z)) : Set Word :=
  {u | turn u.length ∈ b.has ∧ (turn u.length ∈ st.known → u ∈ (E.analysis d).presented b)}

open Classical in
theorem LookAlike.piecewise (rect : Rectangular E.tile) (h : E.LookAlike d st x y) (b : Dealings Request (Reply Z)) :
    E.LookAlike d st x ((E.privateCells d st b).piecewise y x) := by
  have tags (u : Word) (wanted : E.Wanted d st (.tag u)) (known : turn u.length ∈ st.known) :
      x u = (E.privateCells d st b).piecewise y x u := by simp [Set.piecewise, h.tag u wanted known]
  refine ⟨tags, fun w hw => verdict_mixed rect (h.eval w hw) fun j => ?_⟩
  by_cases known : j ∈ st.known
  · exact .inl (E.report_congr fun u pre short role => (tags u ⟨short, .inr ⟨w, hw, pre⟩⟩ (role ▸ known)).symm)
  by_cases his : j ∈ b.has
  · exact .inr (E.report_congr fun u _ _ role => by simp [Set.piecewise, privateCells, role, his, known])
  · exact .inl (E.report_congr fun u _ _ role => by simp [Set.piecewise, privateCells, role, his])

/-- **The product property** (Lemma 7.5). -/
theorem separates (rect : Rectangular E.tile) {ν : Law (Word → ℕ)} (indep : IndepCells ν) (st : Status) :
    (E.analysis d).Separates ν st := by
  classical
  intro a b ha hb keys words _ P isPublic seen
  let T := E.privateCells d st b
  -- Give the session `x` Bob's private cells from `y`. The result looks the same to Eve, still explains Alice's answers
  -- in `x`, and explains Bob's answers in `y`.
  have recombine (x y) (hx : P x) (hy : P y) : P (T.piecewise y x) ∧
      ((E.analysis d).Explains a x → (E.analysis d).Explains a (T.piecewise y x)) ∧
      ((E.analysis d).Explains b y → (E.analysis d).Explains b (T.piecewise y x)) := by
    have alike : E.LookAlike d st x y := observe_eq_iff.1 (seen x y hx hy)
    have mixed := alike.piecewise rect b
    refine ⟨mixed.of_isPublic isPublic hx, mixed.explains ha fun u hu short role => ?_,
      (alike.symm.trans mixed).explains hb fun u hu _ role => (T.piecewise_eq_of_mem y x ⟨role, fun _ => hu⟩).symm⟩
    by_cases shared : u ∈ T
    · have known := keys ⟨role, shared.1⟩
      exact mixed.tag u ⟨short, .inl (words ⟨hu, shared.2 known⟩)⟩ known
    · exact (T.piecewise_eq_of_notMem y x shared).symm
  -- Exchanging these cells between two independent sessions preserves their law, and undoes itself.
  have back (x y : Word → ℕ) : T.piecewise (T.piecewise x y) (T.piecewise y x) = x :=
    funext fun u => by by_cases hu : u ∈ T <;> simp [hu]
  rw [← Law.pr_prod_and, ← Law.pr_prod_and, Law.pr_eq, Law.pr_eq, Law.ex_prod, Law.ex_prod, ← indep.ex_swap T]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨⟨hz, alice, bob⟩, hz'⟩
    have first := recombine _ _ hz hz'
    have second := recombine _ _ hz' hz
    simp only [back] at first second
    exact ⟨⟨first.1, first.2.1 alice⟩, second.1, second.2.2 bob⟩
  · rintro ⟨⟨hx, alice⟩, hy, bob⟩
    have := recombine x y hx hy
    exact ⟨⟨this.1, this.2.1 alice, this.2.2 bob⟩, (recombine y x hy hx).1⟩

/-- Nobody has read the last tags after a stem that has been neither opened nor entered (Lemma 7.6, event 5). -/
theorem unguessable (hd : d ≤ E.n) {m : ℕ} (hm : m ≤ 2 ^ (E.B * d)) :
    (E.analysis d).Unguessable E.service.sessionLaw m := by
  intro st a _ possible _ _ _ _ j w unknown closed unreached P isPublic
  have small := E.pr_authentic_le (j := j) (w := w) (P := fun x => P x ∧ ∀ p, (E.analysis d).Explains (a p) x) hd
    fun complete x y same hx => by
      have alike : E.LookAlike d st x y :=
        ⟨fun u _ known => same u fun h => unknown (h.1 ▸ known), fun w' hw' =>
          congrArg E.verdict (funext fun i => E.report_congr fun u pre _ _ => same u fun h =>
            closed (show E.stem d w ∈ st.opened from complete.stem_eq (h.2.trans pre) ▸ hw'.2))⟩
      exact ⟨alike.of_isPublic isPublic hx.1, fun p => alike.explains (possible p)
        (fun u ⟨c, hc, pre⟩ _ role => same u fun h => unreached p (h.1 ▸ role) ⟨c, hc, .inl (h.2.trans pre)⟩) (hx.2 p)⟩
  rw [le_div_iff₀ (by positivity), mul_comm] at small
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Law.pr_nonneg ..)).trans small

theorem sound (rect : Rectangular E.tile) : (E.analysis d).Sound E.service (2 * E.n + 2) where
  stem_prefix _ := List.take_prefix ..
  word_short _ := List.length_take_le ..
  obtained_short _ := Nat.zero_le _
  faithful := E.faithful d
  separates _ st indep _ := separates rect indep st

/-- **Theorem 7.4.** If one tag can be guessed in polynomially many tries, then Eve can choose stems whose last tags the
parties cannot guess, but she can. So she keeps a growing record. -/
theorem growing_record {E : ℕ → Release Z} (rect : ∀ κ, Rectangular (E κ).tile) (pos : ∀ κ, 0 < (E κ).B)
    (gradual : PolyBounded fun κ => 2 ^ (E κ).B) (hn : PolyBounded fun κ => (E κ).n) :
    Records (fun κ => (E κ).service) Set.univ HasGrowingRecord := by
  obtain ⟨a, ha, mono, bound⟩ := (gradual.add hn).exists_monotone
  refine records_of_observable (Obs := Request → Option (Reply Z)) (b := fun κ => 2 * (E κ).n + 2) _ (by fun_prop)
    ⟨fun m => a m * (m + 1) + m * ((a m * (m + 1)) ^ 4 * ((2 * a m + 3) * 2)), by fun_prop, fun m κ le => ?_⟩
  have bound : 2 ^ (E κ).B + (E κ).n ≤ a m := (bound κ).trans (mono le)
  have two : 2 ≤ 2 ^ (E κ).B := Nat.pow_le_pow_right Nat.two_pos (pos κ)
  -- A stem lacks just enough tags that guessing them succeeds with probability at most `1 / m`.
  obtain ⟨d, lower, upper⟩ : ∃ d, m ≤ (2 ^ (E κ).B) ^ d ∧ (2 ^ (E κ).B) ^ d ≤ a m * (m + 1) :=
    ⟨Nat.log (2 ^ (E κ).B) m + 1, (Nat.lt_pow_succ_log_self two m).le, by
      rw [pow_succ']; exact Nat.mul_le_mul (by omega) (Nat.pow_log_le_add_one ..)⟩
  refine ⟨(E κ).analysis d, rfl, sound (rect κ), fun large => unguessable ?_ (by rwa [pow_mul]), fun st few =>
    (E κ).observable d few (le_trans ?_ (Nat.le_add_left ..))⟩
  · refine (Nat.pow_le_pow_iff_right two).1 (upper.trans ?_)
    rw [← pow_mul]
    exact (Nat.le_add_right ..).trans large
  · refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ (by omega))
    generalize 2 ^ (E κ).B = A at two upper
    calc (A + 1) ^ (2 * d) ≤ (A ^ 2) ^ (2 * d) := Nat.pow_le_pow_left (by nlinarith) _
      _ = (A ^ d) ^ 4 := by ring
      _ ≤ _ := Nat.pow_le_pow_left upper 4

end EvaluationWithoutOT.Release
