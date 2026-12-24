import EvaluationWithoutOT.Dealer.Analysis

/-!
# Tags cannot be guessed (the forgeries in Lemma 9.2)

A tag that nobody has obtained could be changed to any value that has not been tried, and nobody would notice.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Finset

variable {d : Dealer} {x y : Session} {i k l : ℕ} {st : Status} {a : Dealings Request (Option Reply)}

/-- The two sessions differ at most in the tag `i`. -/
def DifferInTag (i : ℕ) (x y : Session) : Prop := Set.EqOn x y {.tag i}ᶜ

namespace DifferInTag

theorem secrets (h : DifferInTag i x y) (a : Addr) (secret : a.Secret) : x a = y a := h (by rintro rfl; exact secret)

theorem earlier (h : DifferInTag i x y) (k : ℕ) (lt : k < i) : x (.tag k) = y (.tag k) := h (by simpa using lt.ne)

theorem revealed_eq (h : DifferInTag i x y) : d.revealed l k x = d.revealed l k y :=
  have bits := backup_congr h.secrets
  revealed_eq_iff.2 ⟨bits ▸ .refl _ _, fun _ => bits ▸ .refl _ _, by rw [h.secrets .time trivial],
    fun l _ e _ => by rw [h (x := .leak l e) (by simp)]⟩

theorem reply_eq (h : DifferInTag i x y) (J : Set Role) (l : ℕ) : d.reply J l i x = d.reply J l i y :=
  reply_eq_iff.2 ⟨h.earlier, fun _ _ _ _ => by rw [backup_congr h.secrets], h.revealed_eq⟩

/-- The public does not notice a change in a tag that has not been opened. -/
theorem lookAlike (h : DifferInTag i x y) (unknown : turn i ∉ st.known) (hx : d.position st.opened x ≤ i)
    (hy : d.position st.opened y ≤ i) : d.LookAlike l st x y := (observeWith_eq_iff rfl).2
  { position := (position_congr hx hy h.earlier).symm
    reply := reply_mono (h.reply_eq _ l) le_rfl le_rfl (reach_le hx unknown)
    ahead := fun _ => h.revealed_eq
    said := fun _ => by rw [backup_congr h.secrets, d.speaks_congr h.secrets fun _ _ => h (by simp)] }

/-- Nor does a party, unless it has the key and has reached the tag. -/
theorem explains (h : DifferInTag i x y) (possible : (d.analysis l).Possible st a) (hx : d.position st.opened x ≤ i)
    (hy : d.position st.opened y ≤ i)
    (new : turn i ∈ a.has → tags x (i + 1) ∉ (d.analysis l).reached a ∧ tags y (i + 1) ∉ (d.analysis l).reached a)
    (explains : (d.analysis l).Explains a x) : (d.analysis l).Explains a y := by
  intro c hc
  obtain ⟨allowed, opened, shown, has⟩ := possible.calls c hc
  have answer := explains c hc
  rw [← answer]
  by_cases known : Recognized c.opened c.has c.req.word
  swap
  · exact (ite_eq_right known).trans (ite_eq_right known).symm
  -- It is enough that the call stops short of the tag `i`.
  refine (ite_eq_left known).trans ((ite_eq_left known).trans
    (serve_congr (h.reply_eq c.shown l) le_rfl allowed fun valid => ?_)).symm
  by_cases key : turn i ∈ a.has
  · -- With the key, the party would otherwise have presented or obtained that tag.
    have short {x} (new : tags x (i + 1) ∉ (d.analysis l).reached a) (valid : d.Valid c.req.word x) :
        c.req.word.length ≤ i := Nat.le_of_not_lt fun long =>
      new ⟨c, hc, .inl ((valid.tags_prefix long).trans (by simp [analysis, List.take_of_length_le valid.1]))⟩
    have short := valid.elim (short (new key).1) (short (new key).2)
    have valid : d.Valid c.req.word x := valid.elim id (·.congr fun k hk => (h.earlier k (by omega)).symm)
    refine Nat.le_of_not_lt fun far => (new key).1 ⟨c, hc, .inr ?_⟩
    rw [answer.symm.trans ((ite_eq_left known).trans (ite_eq_left valid))]
    show _ <+: (tags x _).take d.length
    rw [List.take_of_length_le (by simpa using reach_le_length _ valid.1)]
    exact tags_prefix far
  · -- Without the key, it recognizes no word that goes so far.
    have stop : turn i ∉ c.has := fun h => key (has h)
    exact reach_le (valid.elim (known.length_le opened · hx stop) (known.length_le opened · hy stop))
      fun h => stop (shown h)

end DifferInTag

/-- Of `2 n` values for the next tag, at most `n` have been tried. -/
private theorem le_card_untried {F : Finset Word} {n values : ℕ} (few : F.card ≤ n) (many : 2 * n ≤ values) (w : Word) :
    n ≤ ((range values).filter fun m => ¬w ++ [m] ∈ F).card := by
  have split := card_filter_add_card_filter_not (s := range values) fun m => w ++ [m] ∈ F
  have tried : ((range values).filter fun m => w ++ [m] ∈ F).card ≤ F.card :=
    card_le_card_of_injOn (fun m => w ++ [m]) (fun m hm => (mem_filter.1 (mem_coe.1 hm)).2)
      fun m _ m' _ e => by simpa using e
  rw [card_range] at split
  omega

/-- A tag is at least as hard to guess as a secret key. -/
theorem unguessable (d : Dealer) (l : ℕ) {n : ℕ} (large : n ≤ d.keys) :
    (d.analysis l).Unguessable d.service.sessionLaw n := by
  intro st a F possible closed few openedF reachedF j w unknown unopened unreached P isPublic
  by_cases some : ∃ x, (d.analysis l).Authentic j w x
  swap
  · rw [Law.pr_eq_zero _ fun x h => some ⟨x, h.2⟩, mul_zero]
    exact Law.pr_nonneg ..
  obtain ⟨x₀, i, hi, rfl, rfl⟩ := some
  -- The last tag of the word can be changed in `n` ways that nobody has tried.
  have many := le_card_untried (values := 2 * d.keys ^ 2 + 1) few
    (by have := Nat.le_self_pow (n := 2) (by omega) d.keys; omega) (tags x₀ i)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 many) (Law.pr_nonneg ..)).trans
    (d.indep.card_mul_pr_le (values := range (2 * d.keys ^ 2 + 1)) (m := x₀ (.tag i)) nonempty_range_add_one
      (d.map_cell (a := .tag i) hi) (filter_subset ..) ?_)
  rintro x ⟨⟨hP, explains⟩, i', -, -, e⟩
  obtain rfl : i = i' := by simpa using congrArg List.length e
  refine ⟨(tags_eq_iff.1 e i (Nat.lt_succ_self i)).symm, fun m hm => ?_⟩
  have differ : DifferInTag i x (Function.update x (.tag i) m) := fun a ha => (Function.update_of_ne ha ..).symm
  have untried : tags (Function.update x (.tag i) m) (i + 1) ∉ F := by
    rw [tags_succ, ← tags_eq_iff.2 fun k hk => (tags_eq_iff.1 e k (by omega)).trans (differ.earlier k hk)]
    simpa using (mem_filter.1 hm).2
  -- Neither the old nor the new tag has been opened or reached, so nobody notices.
  have behind {y} (h : tags y (i + 1) ∉ st.opened) : d.position st.opened y ≤ i :=
    Nat.le_of_not_lt fun far => h (closed _ (position_mem (by omega)) _ (tags_prefix far))
  have hx := behind (y := x) (e ▸ unopened)
  have hy := behind fun h => untried (openedF _ h)
  exact ⟨isPublic _ _ hP fun st' before => differ.lookAlike (fun h => unknown (before.known h))
      ((d.position_mono before.opened _).trans hx) ((d.position_mono before.opened _).trans hy),
    fun p => differ.explains (possible p) hx hy
      (fun key => ⟨e ▸ unreached p key, fun h => untried (reachedF p _ h)⟩) (explains p)⟩

end EvaluationWithoutOT.Dealer
