import EvaluationWithoutOT.Release.Exchange
import EvaluationWithoutOT.Sessions.Privacy
import EvaluationWithoutOT.Background.Twins

/-!
# One exchange reveals only the tile (Lemma 7.3)

Change the honest party's input, and change its mask by the same amount. The word that is exchanged stays the same, and
so does its tile. The curious party can notice only by calling `eval` on other masked inputs, and for that it must guess
all the tags of the honest party.
-/

noncomputable section
namespace EvaluationWithoutOT.Release
open Cryptography (QueryAlg)
variable {Z : Type} (E : Release Z) {j h : Role} {inp inp' : Role → ℕ} {x : Word → ℕ} {q δ : ℕ}

theorem access_tag (shown : Bool) (w : Word) :
    E.service.access j x (shown, .tag w) = E.serve (if shown then {j} else ∅) (.tag w) x := rfl

theorem access_eval (shown : Bool) (w : Word) : E.service.access j x (shown, .eval w) = E.verdict (E.report · w x) :=
  rfl

/-! ## Changing a mask -/

/-- The session with `δ` added to the mask of the role `h`. -/
def remask (h : Role) (δ : ℕ) (x : Word → ℕ) (u : Word) : ℕ :=
  if u.length = place h 0 ∧ u ∈ E.service.cells then x u ^^^ δ else x u

theorem sessionLaw_map_remask (h : Role) (small : δ < 2 ^ E.B) :
    E.service.sessionLaw.map (E.remask h δ) = E.service.sessionLaw := by
  have indep : IndepCells E.service.sessionLaw := indepCells_randomCells _ _
  refine (indep.blocks (fun u x => E.remask h δ x u) singleton (fun u x y same => by simp only [remask, same u rfl])
    (by simp)).ext indep fun u => ?_
  by_cases mask : u.length = place h 0 ∧ u ∈ E.service.cells
  swap; simp only [Law.map_map, remask, ite_eq_right mask]
  have uniform : E.service.sessionLaw.map (· u) = uniformBelow (2 ^ E.B) := randomCells_map_of_mem _ mask.2
  have shift : (uniformBelow (2 ^ E.B)).map (· ^^^ δ) = uniformBelow (2 ^ E.B) := Law.ext' fun φ => by
    have into (a : ℕ) (ha : a ∈ Finset.range (2 ^ E.B)) : a ^^^ δ ∈ Finset.range (2 ^ E.B) :=
      Finset.mem_range.2 (Nat.xor_lt_two_pow (Finset.mem_range.1 ha) small)
    simp only [Law.ex_map, ex_uniformBelow (Nat.two_pow_pos _)]
    exact congrArg (· / _) (Finset.sum_nbij' (· ^^^ δ) (· ^^^ δ) into into (by simp) (by simp) fun _ _ => rfl)
  simpa only [← uniform, Law.map_map, remask, ite_eq_left mask] using shift

/-- With the other role's input and mask changed by the same amount, the exchange is the same. -/
theorem exchange_remask (own : inp j = inp' j) :
    E.exchange inp' (E.remask (!j) (inp (!j) ^^^ inp' (!j)) x) = E.exchange inp x := by
  refine grow_congr fun u pre => ?_
  have complete := E.complete_exchange inp x
  have cell : u ∈ E.service.cells :=
    mem_wordsUpTo (pre.length_le.trans complete.1.le) fun m hm => complete.2 m (pre.subset hm)
  simp only [send, remask, cell, and_true]
  generalize u.length = k
  rcases k with _ | _ | k <;> cases j <;> simp [place, turn, own, Nat.xor_assoc, show ∀ k : ℕ, ¬k + 1 + 1 < 2 by omega]

/-- The request has other masked inputs than the honest word `t`, and yet the tags of the role `h` are right. -/
def Forgery (h : Role) (t : Word) (x : Word → ℕ) (r : Bool × Request) : Prop :=
  E.stem E.n r.2.word ≠ E.stem E.n t ∧ E.Authentic h r.2.word x

/-- So are the answers to all requests but forgeries, provided that the tile is the same. -/
theorem access_remask (small : ∀ u, x u < 2 ^ E.B) (fits : ∀ j, inp j < 2 ^ E.B) (fits' : ∀ j, inp' j < 2 ^ E.B)
    (own : inp j = inp' j) (tile : E.tile (inp false) (inp true) = E.tile (inp' false) (inp' true))
    {r : Bool × Request} (honest : ¬E.Forgery (!j) (E.exchange inp x) x r) :
    E.service.access j (E.remask (!j) (inp (!j) ^^^ inp' (!j)) x) r = E.service.access j x r := by
  have same := E.exchange_remask (x := x) own
  have small' (u : Word) : E.remask (!j) (inp (!j) ^^^ inp' (!j)) x u < 2 ^ E.B := by
    unfold remask
    split_ifs
    exacts [Nat.xor_lt_two_pow (small u) (Nat.xor_lt_two_pow (fits _) (fits' _)), small u]
  have unchanged (u : Word) (ne : u.length ≠ place (!j) 0) : E.remask (!j) (inp (!j) ^^^ inp' (!j)) x u = x u :=
    ite_eq_right fun h => ne h.1
  generalize E.remask (!j) (inp (!j) ^^^ inp' (!j)) x = y at same small' unchanged
  obtain ⟨shown, w | w⟩ := r
  · rw [access_tag, access_tag]
    by_cases mask : w.length = place (!j) 0
    · cases shown <;> simp [serve, mask]
    · simp only [serve, unchanged w mask]
  have authentic (i : Role) : E.Authentic i w y ↔ E.Authentic i w x :=
    and_congr_right fun complete => forall₂_congr fun k pos => forall_congr' fun le => by
      have := And.intro complete.1 (And.intro (place_bounds i k) (place_bounds (!j) 0))
      rw [IsTag, IsTag, unchanged _ (by rw [List.length_take]; omega)]
  rw [access_eval, access_eval]
  -- A word that passes both verdicts starts with the honest masked inputs, so it has the honest tile.
  by_cases both : ∀ i, E.Authentic i w x
  · have start : E.stem E.n w = E.stem E.n (E.exchange inp x) := by_contra fun ne => honest ⟨ne, both _⟩
    simp [verdict, Option.map₂, fun i => E.report_of_start small (fits i) start (both i),
      fun i => E.report_of_start (inp := inp') small' (fits' i) (by rw [same, start]) ((authentic i).2 (both i)), tile]
  · by_cases first : E.Authentic false w x <;> by_cases second : E.Authentic true w x
    · exact absurd (Bool.rec first second) both
    all_goals simp [verdict, report, Option.map₂, authentic, first, second]

/-! ## Forgeries are rare -/

open Classical in
/-- The session as the role `j` would see it, after the honest word `t`, if every forgery were rejected. -/
def strict (j : Role) (t : Word) (x : Word → ℕ) : Bool × Request → Reply Z
  | (shown, .tag w) => E.service.access j x (shown, .tag w)
  | (_, .eval w) => E.verdict fun i => if i = (!j) ∧ E.stem E.n w ≠ E.stem E.n t then none else E.report i w x

theorem access_eq_strict (t : Word) (x : Word → ℕ) :
    ∀ r, ¬E.Forgery (!j) t x r → E.service.access j x r = E.strict j t x r
  | (_, .tag _), _ => rfl
  | (_, .eval w), honest => by
    simp only [access_eval, strict]
    refine congrArg E.verdict (funext fun i => ?_)
    split_ifs with h
    exacts [ite_eq_right fun authentic => honest ⟨h.2, h.1 ▸ authentic⟩, rfl]

/-- Neither the honest word nor these answers depend on the honest party's tags for other masked inputs. -/
theorem strict_ignores {w : Word} {y : Word → ℕ} (complete : E.Complete w)
    (other : E.stem E.n w ≠ E.stem E.n (E.exchange inp x))
    (same : ∀ u, ¬(turn u.length = (!j) ∧ E.stem E.n w <+: u) → x u = y u) :
    E.exchange inp y = E.exchange inp x ∧ E.strict j (E.exchange inp x) x = E.strict j (E.exchange inp x) y := by
  refine ⟨grow_congr fun u pre => congrArg _ (same u fun h => other (complete.stem_eq (h.2.trans pre)).symm).symm,
    funext ?_⟩
  rintro ⟨shown, u | v⟩
  · simp only [strict, access_tag]
    by_cases role : turn u.length = (!j)
    · cases shown <;> simp [serve, role]
    · simp only [serve, same u fun h => role h.1]
  · simp only [strict]
    refine congrArg E.verdict (funext fun i => ?_)
    split_ifs with rejected
    · rfl
    exact E.report_congr fun u pre _ role => same u fun h =>
      rejected ⟨role.symm.trans h.1, by rwa [complete.stem_eq (h.2.trans pre)]⟩

/-- Until it forges, the curious party learns nothing about those tags. So each of its requests is a blind guess. -/
theorem pr_forgery_le (j : Role) (inp : Role → ℕ) {D : Word → QueryAlg (Bool × Request) (Reply Z) Bool}
    (few : ∀ t, (D t).AtMost q) :
    (E.service.sessionLaw.pr fun x =>
      ∃ r ∈ (D (E.exchange inp x)).asked (E.service.access j x), E.Forgery (!j) (E.exchange inp x) x r) ≤
      q / 2 ^ (E.B * E.n) := by
  classical
  -- Condition on the honest word and on the requests that the party makes when forgeries are rejected.
  let seen (x : Word → ℕ) := (E.exchange inp x, (D (E.exchange inp x)).asked (E.strict j (E.exchange inp x) x))
  refine pr_le_of_fibers _ seen (by positivity) fun a _ => ?_
  have guess (r : Bool × Request) :
      (E.service.sessionLaw.pr fun x => seen x = seen a ∧ E.Forgery (!j) (seen a).1 x r) ≤
        E.service.sessionLaw.pr (seen · = seen a) / 2 ^ (E.B * E.n) := by
    by_cases other : E.stem E.n r.2.word ≠ E.stem E.n (seen a).1
    · refine (Law.pr_mono _ fun x h => ⟨h.1, h.2.2⟩).trans <|
        E.pr_authentic_le (j := !j) (w := r.2.word) (P := (seen · = seen a)) le_rfl fun complete x y same e => ?_
      obtain ⟨word, answers⟩ := E.strict_ignores (inp := inp) complete (by rw [← e] at other; exact other) same
      exact Eq.trans (by simp only [seen, word, answers]) e
    · rw [Law.pr_eq_zero _ fun x h => other h.2.1]
      positivity
  calc _ ≤ E.service.sessionLaw.pr fun x =>
          ∃ r ∈ (seen a).2.toFinset, seen x = seen a ∧ E.Forgery (!j) (seen a).1 x r := by
        refine Law.pr_mono _ fun x ⟨e, forged⟩ => ?_
        obtain ⟨r, asked, forged⟩ := (QueryAlg.exists_asked_congr (E.access_eq_strict (E.exchange inp x) x)).1 forged
        rw [← e]
        exact ⟨r, List.mem_toFinset.2 asked, rfl, forged⟩
    _ ≤ _ := Law.pr_exists_mem_le_card_mul _ _ fun r _ => guess r
    _ ≤ q * (E.service.sessionLaw.pr (seen · = seen a) / 2 ^ (E.B * E.n)) := by gcongr; exact (few _).card_le _
    _ = _ := by ring

/-- **Lemma 7.3, for one session.** -/
theorem exchange_private (fits : ∀ j, inp j < 2 ^ E.B) (fits' : ∀ j, inp' j < 2 ^ E.B) (own : inp j = inp' j)
    (tile : E.tile (inp false) (inp true) = E.tile (inp' false) (inp' true))
    {D : Word → QueryAlg (Bool × Request) (Reply Z) Bool} (few : ∀ t, (D t).AtMost q) :
    (E.service.sessionLaw.pr fun x => (D (E.exchange inp x)).run (E.service.access j x) = true) ≤
      (E.service.sessionLaw.pr fun x => (D (E.exchange inp' x)).run (E.service.access j x) = true) +
        q / 2 ^ (E.B * E.n) := by
  conv_rhs => rw [← E.sessionLaw_map_remask (!j) (Nat.xor_lt_two_pow (fits (!j)) (fits' (!j))), Law.pr_map]
  refine le_trans ?_ ((Law.pr_or_le ..).trans (add_le_add le_rfl (E.pr_forgery_le j inp few)))
  refine Law.pr_mono_support _ fun x hx accepts => or_iff_not_imp_right.2 fun honest => ?_
  rw [E.exchange_remask own, ← accepts]
  exact QueryAlg.run_congr fun r asked =>
    E.access_remask (E.lt_of_mem_support hx) fits fits' own tile fun forged => honest ⟨r, asked, forged⟩

end EvaluationWithoutOT.Release
