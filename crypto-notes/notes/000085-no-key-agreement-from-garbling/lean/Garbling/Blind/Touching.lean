import Garbling.Blind.Sums
import Garbling.Blind.World

/-!
# Runs in a world

A run *touches* its direct and hidden queries. There are few of them (Lemma A.7(b)), and the run depends only on how the
world treats them. So to show that a change of the table or the board goes unnoticed, it is enough to compare the two
worlds one query at a time. The last two lemmas do this for a change of the table, and for a publication.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {α : Type} {σ : Setting} {F : Format} {W W' : World} {q q' : Query} {e : GarbledPair} {z : LabeledCircuit}
  {A : QueryAlg Query Answer α}

namespace World

theorem mem_hidden :
    q' ∈ W.hidden F q ↔ ∃ e z, q = .eval e ∧ W.select e = some z ∧ q' ∈ (F.start z e).asked W.table := by
  cases q with
  | eval e => cases h : W.select e <;> simp [hidden, h]
  | _ => simp [hidden]

theorem isPlain_of_hidden (h : q' ∈ W.hidden σ.F q) : q'.IsPlain :=
  let ⟨_, _, _, _, asked⟩ := mem_hidden.1 h; σ.free.isPlain asked

theorem mem_touched : q' ∈ W.touched F A ↔ ∃ q ∈ A.asked (W.answer F), q' ∈ W.touches F q := by simp [touched]

theorem touched_of_asked (h : q ∈ A.asked (W.answer F)) : q ∈ W.touched F A :=
  mem_touched.2 ⟨q, h, Finset.mem_insert_self _ _⟩

@[simp] theorem touched_ret (a : α) : W.touched F (.ret a) = ∅ := by simp [touched]

@[simp] theorem touched_ask (k : Answer → QueryAlg Query Answer α) :
    W.touched F (.ask q k) = W.touches F q ∪ W.touched F (k (W.answer F q)) := by
  ext; simp [mem_touched]

/-! ## A run depends only on what it touches -/

theorem answer_congr (h : ∀ q' ∈ W.touches σ.F q, W.AgreesAt W' q') :
    W'.answer σ.F q = W.answer σ.F q ∧ W'.hidden σ.F q = W.hidden σ.F q := by
  have here := h q (Finset.mem_insert_self _ _)
  cases q with
  | eval e =>
    simp only [answer, hidden, here.select e rfl]
    cases sel : W.select e with
    | none => exact ⟨here.table (by simpa using sel), rfl⟩
    | some z =>
      have same : ∀ q ∈ (σ.F.start z e).asked W.table, W'.table q = W.table q := fun q asked =>
        (h q (Finset.mem_insert_of_mem (mem_hidden.2 ⟨e, z, rfl, sel, asked⟩))).table fun e eq =>
          absurd eq (σ.free.isPlain asked e)
      simp only [Option.elim, QueryAlg.run_congr same, QueryAlg.asked_congr same, and_self]
  | _ => exact ⟨here.table (by simp), rfl⟩

/-- Two worlds that agree on all that a run touches give the same answers to it. -/
theorem asked_congr (h : ∀ q ∈ W.touched σ.F A, W.AgreesAt W' q) :
    ∀ q ∈ A.asked (W.answer σ.F), W'.answer σ.F q = W.answer σ.F q :=
  fun q asked => (answer_congr fun q' mem => h q' (mem_touched.2 ⟨q, asked, mem⟩)).1

theorem touched_congr (h : ∀ q ∈ W.touched σ.F A, W.AgreesAt W' q) : W'.touched σ.F A = W.touched σ.F A := by
  ext q'
  simp only [mem_touched, QueryAlg.asked_congr (asked_congr h)]
  refine exists_congr fun q => and_congr_right fun asked => ?_
  rw [touches, touches, (answer_congr fun q' mem => h q' (mem_touched.2 ⟨q, asked, mem⟩)).2]

/-! ## A run touches few queries -/

/-- Each evaluation runs a circuit of its own shape. -/
def Typed (W : World) : Prop := ∀ e z, W.select e = some z → e.shape = z.shape

/-- The hidden queries have at most a quarter of the length of the query. This is (1) of the paper. -/
theorem Typed.sum_hidden_le (h : W.Typed) (F : Format) (q : Query) : 4 * ∑ q' ∈ W.hidden F q, q'.length ≤ q.length := by
  cases q with
  | eval e =>
    cases sel : W.select e with
    | none => simp [hidden, sel]
    | some z =>
      show _ ≤ 4 * e.shape.u
      simp only [hidden, sel, Option.elim, h e z sel]
      exact Nat.mul_le_mul_left _ ((sum_toFinset_le _ _).trans ((F.start_cost z e).sum_le _))
  | _ => simp [hidden]

theorem Typed.length_le (h : W.Typed) (mem : q' ∈ W.touches F q) : q'.length ≤ q.length := by
  rcases Finset.mem_insert.1 mem with rfl | mem
  · rfl
  · have := Finset.single_le_sum_of_canonicallyOrdered (f := Query.length) mem
    have := h.sum_hidden_le F q
    omega

theorem Typed.card_touches_le (h : W.Typed) (F : Format) (q : Query) : 2 * (W.touches F q).card ≤ q.length := by
  have : (W.hidden F q).card * 4 ≤ ∑ q' ∈ W.hidden F q, q'.length :=
    Finset.card_nsmul_le_sum _ _ 4 fun q' _ => q'.four_le_length
  have := h.sum_hidden_le F q
  have := Finset.card_insert_le q (W.hidden F q)
  have := q.four_le_length
  unfold touches; omega

theorem Typed.card_touched_le (h : W.Typed) (F : Format) {b : ℕ} (cost : A.CostsAtMost Query.length b) :
    2 * (W.touched F A).card ≤ b := by
  induction A generalizing b with
  | ret a => simp
  | ask q k ih =>
    have := ih _ (cost.2 (W.answer F q))
    have := h.card_touches_le F q
    have := Finset.card_union_le (W.touches F q) (W.touched F (k (W.answer F q)))
    have := cost.1
    rw [touched_ask]; omega

end World

namespace Board
variable {B : Board σ} {T T' : Table} {new : Entries}

theorem Proper.typed (h : B.Proper) (T : Table) (known : Query → Prop) : (B.worldKnowing T known).Typed := by
  intro e z sel
  simp only [worldKnowing] at sel
  split_ifs at sel
  rcases Option.or_eq_some_iff.1 sel with pub | ⟨-, found⟩
  · obtain ⟨_, -, m⟩ := h.circuit_some e z pub; exact m.shape_eq
  · exact GarbledPair.Matches.shape_eq (of_first_eq_some found).2

/-- **Lemma A.7(b).** The remaining rounds make at most `n` direct and hidden queries. -/
theorem Proper.card_touched_le (h : B.Proper) (T : Table) (v : Party → View σ) :
    ((B.world T).touched σ.F (B.rest v)).card ≤ σ.n :=
  Nat.le_of_mul_le_mul_left ((h.typed _ _).card_touched_le σ.F (σ.C.rest_cost _ _ _)) two_pos

theorem Proper.card_future_le (h : B.Proper) (v : Party → View σ) (H : Table) : (B.future v H).card ≤ σ.n := by
  unfold future; split_ifs
  exacts [h.card_touched_le _ v, by simp]

/-! ## Changing the world of a board -/

theorem world_select (B : Board σ) (T : Table) (e : GarbledPair) :
    (B.world T).select e = if e ∈ B.prog then none else (B.circuit e).or (first (e.ValidFor (B.pub.overlay T))) := by
  simp [world, worldKnowing]

@[simp] theorem world_table : (B.world T).table = B.pub.overlay T := rfl

theorem Proper.not_public (h : B.Proper) (no : e ∉ B.prog) : ¬B.Public (.eval e) ↔ B.circuit e = none := by
  have : .eval e ∉ B.pub := fun mem => no (h.plain _ mem e rfl)
  simp [public_eval, this, no]

/-- An evaluation that matches no public circuit can be valid only for an unpublished one. -/
theorem Proper.validFor_iff (h : B.Proper) (none : B.circuit e = none) :
    e.ValidFor (B.pub.overlay T) z ↔ .garble z ∉ B.pub ∧ e.ValidFor T z := by
  unfold GarbledPair.ValidFor
  by_cases mem : .garble z ∈ B.pub
  · simpa [mem] using h.circuit_none e z _ none (Entries.lookup_eq_overlay mem T)
  · simp [mem, Entries.overlay_of_notMem mem]

theorem Proper.large (h : B.Proper) (secret : .garble z ∉ B.pub) : z.shape.Large σ.x :=
  by_contra fun small => secret (h.small z small)

theorem Proper.large_of_valid (h : B.Proper) (secret : .garble z ∉ B.pub) (valid : e.ValidFor T z) :
    e.shape.Large σ.x := GarbledPair.Matches.shape_eq valid ▸ h.large secret

/-- Two tables give the same world at `q`, if they agree at `q` and on the circuits for which it is valid. -/
theorem Proper.agreesAt (h : B.Proper) (table : ¬B.Public q → T' q = T q)
    (valid : ∀ e, q = .eval e → e ∉ B.prog → ¬B.Public q → ∀ z, .garble z ∉ B.pub →
      (e.ValidFor T' z ↔ e.ValidFor T z)) :
    (B.world T).AgreesAt (B.world T') q where
  select e eq := by
    simp only [world_select]
    split_ifs with prog
    · rfl
    cases none : B.circuit e with
    | some _ => rfl
    | none =>
      refine congrArg _ (first_congr fun z => ?_)
      simp only [h.validFor_iff none]
      exact and_congr_right (valid e eq prog (eq ▸ (h.not_public prog).2 none) z)
  table plain := Entries.overlay_congr fun secret => table <| by
    rintro (mem | ⟨e, eq, prog, found⟩)
    · exact secret mem
    · simpa [world_select, prog, found] using plain e eq

/-- Publishing leaves the world as it was at `q`, unless it overwrites `q` or a circuit that `q` matches, or breaks a
tie between two circuits for which `q` is valid. -/
theorem Proper.agreesAt_publish (h : B.Proper) (table : q ∉ B.pub → new.overlay T q = T q)
    (valid : ∀ e, q = .eval e → e ∉ B.prog → ¬B.Public q → ∀ z, .garble z ∉ B.pub →
      (e.ValidFor (new.overlay T) z ↔ e.ValidFor T z) ∧
        (.garble z ∈ new → e.ValidFor T z → ∀ z', .garble z' ∉ B.pub → e.ValidFor T z' → z' = z)) :
    (B.world T).AgreesAt ((B.publish new).world T) q where
  select e eq := by
    rw [world_select, world_select, publish_prog]
    split_ifs with prog
    · rfl
    simp only [Board.publish]
    cases none : B.circuit e with
    | some _ => rfl
    | none =>
      have valid := valid e eq prog (eq ▸ (h.not_public prog).2 none)
      have same z : e.ValidFor ((B.pub ∪ new).overlay T) z ↔ e.ValidFor (B.pub.overlay T) z := by
        simp only [Entries.overlay_union, h.validFor_iff none]
        exact and_congr_right fun secret => (valid z secret).1
      rw [first_congr same, Option.none_or, Option.none_or]
      cases found : first fun z => ∃ r, (B.pub ∪ new).lookup (.garble z) = some r ∧ e.Matches z r with
      | none => rfl
      | some z =>
        -- The pair matches a newly published circuit, which is then the only one that it was valid for.
        obtain ⟨r, hr, m⟩ := of_first_eq_some found
        have now : e.ValidFor (B.pub.overlay T) z :=
          (same z).1 (by rwa [GarbledPair.ValidFor, Entries.overlay_of_lookup hr])
        obtain ⟨secret, before⟩ := (h.validFor_iff none).1 now
        refine (first_eq_some now fun z' other => ?_).symm
        obtain ⟨secret', other⟩ := (h.validFor_iff none).1 other
        exact (valid z secret).2 (by simpa [secret] using Finmap.mem_of_lookup_eq_some hr) before z' secret' other
  table _ := by
    simp only [world_table, publish_pub, Entries.overlay_union]
    exact Entries.overlay_congr table

end Board

end Garbling.Blind
