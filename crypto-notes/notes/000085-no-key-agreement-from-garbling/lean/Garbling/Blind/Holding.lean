import Garbling.Blind.Board

/-!
# What a view can hold

A view has at most `n` entries (Lemma A.7). Through its private circuits it may still hold exponentially many
evaluations, but at most `n` of any set that would make it run no circuit twice. Aborts and publications never make a
view hold more, so they never raise a weight.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {B : Board σ} {w : View σ} {q : Query} {e : GarbledPair} {z : LabeledCircuit} {new : Entries}

namespace Board

@[simp] theorem plain_eval : B.Plain (.eval e) ↔ e ∈ B.prog := by simp [Plain]

theorem plain_of_isPlain (h : q.IsPlain) : B.Plain q := fun e eq => absurd eq (h e)

theorem public_eval : B.Public (.eval e) ↔ .eval e ∈ B.pub ∨ e ∉ B.prog ∧ B.circuit e ≠ none := by simp [Public]

theorem Plain.public_iff (h : B.Plain q) : B.Public q ↔ q ∈ B.pub :=
  or_iff_left fun ⟨e, eq, no, _⟩ => no (h e eq)

theorem Owns.mem (h : B.Owns w z e) : .garble z ∈ w.list := let ⟨_, _, hr, _⟩ := h; Finmap.mem_of_lookup_eq_some hr

theorem Owns.shape_eq (h : B.Owns w z e) : e.shape = z.shape := let ⟨_, _, _, m⟩ := h; m.shape_eq

theorem Owns.holds_garble (h : B.Owns w z e) : B.Holds w (.garble z) :=
  ⟨by simpa [Public] using h.1, .inl h.mem⟩

theorem Owns.holds_eval (h : B.Owns w z e) (secret : ¬B.Public (.eval e)) (no : e ∉ B.prog) : B.Holds w (.eval e) :=
  ⟨secret, .inr (.inl ⟨e, z, rfl, no, h⟩)⟩

theorem Proper.not_deferred (h : B.Proper) (plain : q.IsPlain) : q ∉ B.deferred :=
  fun d => (h.deferred_eval q d).1 plain

theorem Allows.length_le (h : B.Allows w) (mem : q ∈ w.list) : q.length ≤ σ.n :=
  let ⟨r, hr⟩ := Finmap.mem_iff.1 mem; (h.short q r hr).1

/-- **Lemma A.7(b).** A private list has at most `n` entries. -/
theorem Allows.card_le (h : B.Allows w) : w.list.keys.card ≤ σ.n := by
  have : w.list.keys.card * 4 ≤ ∑ q ∈ w.list.keys, (if B.Unspent w q then 3 else 1) * q.length :=
    w.list.keys.card_nsmul_le_sum _ 4 fun q _ => by have := q.four_le_length; split_ifs <;> omega
  have size := h.size_le
  unfold Board.size at size
  omega

theorem Holds.length_le (h : B.Holds w q) (proper : B.Proper) (allowed : B.Allows w) : q.length ≤ σ.n := by
  rcases h.2 with mem | ⟨e, z, rfl, -, owns⟩ | res
  · exact allowed.length_le mem
  · simpa only [Query.length, owns.shape_eq] using allowed.length_le owns.mem
  · exact (proper.deferred_eval q (allowed.reserved_subset res)).2

/-- **Lemma A.7(c).** Unless it would run a circuit twice, a view holds at most `n` evaluations of `W`. -/
theorem Allows.card_held_le (h : B.Allows w) {W : Finset GarbledPair} (once : ¬B.RunsTwice w W)
    (fresh : ∀ e ∈ W, .eval e ∉ B.deferred) : (W.filter fun e => B.Holds w (.eval e)).card ≤ σ.n := by
  -- Each evaluation is held through one entry of the list, and no entry serves for two.
  refine le_trans (Finset.card_le_card_of_forall_subsingleton
    (fun e (q : Query) => q = .eval e ∨ ∃ z, q = .garble z ∧ B.Owns w z e) (fun e he => ?_) ?_) h.card_le
  · obtain ⟨mem, -, listed | ⟨_, z, ⟨⟩, -, owns⟩ | reserved⟩ := Finset.mem_filter.1 he
    · exact ⟨.eval e, listed, .inl rfl⟩
    · exact ⟨.garble z, owns.mem, .inr ⟨z, rfl, owns⟩⟩
    · exact absurd (h.reserved_subset reserved) (fresh e mem)
  · simp only [Finset.mem_filter]
    rintro q - e ⟨he, rfl | ⟨z, rfl, owns⟩⟩ e' ⟨he', eq | ⟨z', eq, owns'⟩⟩ <;> cases eq
    · rfl
    · exact by_contra fun ne => once ⟨z, e, he.1, e', Finset.mem_union_left _ he'.1, ne, owns, owns'⟩

/-! ## Aborts -/

@[simp] theorem not_owns_abort : ¬B.Owns w.abort z e := by simp [Owns, View.abort]

@[simp] theorem not_holds_abort : ¬B.Holds w.abort q := by simp [Holds, Owns, View.abort]

theorem allows_abort : B.Allows w.abort := by
  have := σ.C.budget_le w.mem
  constructor <;> simp [View.abort, size, this]

theorem Allows.abortIf (h : B.Allows w) (bad : View σ → Prop) : B.Allows (w.abortIf bad) := by
  unfold View.abortIf; split_ifs; exacts [allows_abort, h]

theorem holds_abortIf {bad : View σ → Prop} : B.Holds (w.abortIf bad) q ↔ ¬bad w ∧ B.Holds w q := by
  unfold View.abortIf; split_ifs with h <;> simp [h]

/-! ## Publications -/

@[simp] theorem publish_msgs : (B.publish new).msgs = B.msgs := rfl
@[simp] theorem publish_pub : (B.publish new).pub = B.pub ∪ new := rfl
@[simp] theorem publish_prog : (B.publish new).prog = B.prog := rfl
@[simp] theorem publish_deferred : (B.publish new).deferred = B.deferred := rfl
@[simp] theorem plain_publish : (B.publish new).Plain q ↔ B.Plain q := Iff.rfl

theorem Public.publish (h : B.Public q) (new : Entries) : (B.publish new).Public q := by
  refine h.imp (fun h => by simp [h]) fun ⟨e, eq, no, found⟩ => ⟨e, eq, no, ?_⟩
  simp [Board.publish, found]

theorem public_publish_of_mem (h : q ∈ new) : (B.publish new).Public q := .inl (by simp [h])

theorem owns_publish : (B.publish new).Owns w z e ↔ B.Owns w z e ∧ .garble z ∉ new := by
  simp only [Owns, publish_pub, Finmap.mem_union]; tauto

theorem Holds.of_publish (h : (B.publish new).Holds w q) : B.Holds w q :=
  ⟨fun pub => h.1 (pub.publish new),
    h.2.imp_right (Or.imp_left fun ⟨e, z, eq, no, owns⟩ => ⟨e, z, eq, no, (owns_publish.1 owns).1⟩)⟩

theorem RunsTwice.of_publish {W : Finset GarbledPair} (h : (B.publish new).RunsTwice w W) : B.RunsTwice w W :=
  let ⟨z, e, he, e', he', ne, o, o'⟩ := h
  ⟨z, e, he, e', he', ne, (owns_publish.1 o).1, (owns_publish.1 o').1⟩

/-- A view stays allowed when more is published, programmed or deferred. -/
theorem Allows.mono (h : B.Allows w) {B' : Board σ} (pub : B.pub.keys ⊆ B'.pub.keys) (prog : B.prog ⊆ B'.prog)
    (deferred : B.deferred ⊆ B'.deferred) : B'.Allows w := by
  refine ⟨h.dead, h.short, h.large, le_trans ?_ h.size_le, h.reserved_subset.trans deferred⟩
  refine Nat.add_le_add_right (Finset.sum_le_sum fun q _ => Nat.mul_le_mul_right _ ?_) _
  have : B'.Unspent w q → B.Unspent w q := by
    rintro ⟨z, rfl, secret, no⟩
    exact ⟨z, rfl, fun m => secret (pub m), fun e he owns => no e (prog he) ⟨secret, owns.2⟩⟩
  split_ifs <;> simp_all

theorem Allows.publish (h : B.Allows w) (new : Entries) : (B.publish new).Allows w :=
  h.mono (by simp) subset_rfl subset_rfl

theorem Proper.publish (h : B.Proper) (plain : ∀ q ∈ new, B.Plain q) : (B.publish new).Proper where
  circuit_some e z eq := by
    rcases Option.or_eq_some_iff.1 eq with old | ⟨-, fresh⟩
    · obtain ⟨r, hr, m⟩ := h.circuit_some e z old
      exact ⟨r, Finmap.mem_lookup_union'.2 (.inl hr), m⟩
    · exact (of_first_eq_some fresh :)
  circuit_none e z r eq hr m := first_eq_none.1 (Option.or_eq_none_iff.1 eq).2 z ⟨r, hr, m⟩
  small z small := by simp [h.small z small]
  plain q mem := (Finmap.mem_union.1 mem).elim (h.plain q) (plain q)
  prog_short := h.prog_short
  deferred_eval := h.deferred_eval

theorem Settled.publish (h : B.Settled) (new : Entries) : (B.publish new).Settled :=
  fun q mem => (h q mem).imp_right (·.publish new)

end Board

theorem View.mem_reserved_abortIf {w : View σ} {bad : View σ → Prop} :
    q ∈ (w.abortIf bad).reserved ↔ ¬bad w ∧ q ∈ w.reserved := by
  unfold View.abortIf; split_ifs with h <;> simp [h, View.abort]

/-! ## Weights -/

namespace State
variable {S : State σ} {bad : Party → View σ → Prop} {p : Party} {ε ε' : ℝ}

theorem Proper.allows (h : S.Proper) {v : Party → View σ} (mem : v ∈ S.views.support) (p : Party) :
    S.board.Allows (v p) := h.views p _ (Law.mem_support_pi.1 mem p)

theorem Light.mono (h : S.Light p ε) (le : ε ≤ ε') : S.Light p ε' := fun q hq => (h q hq).trans le

theorem weight_nonneg (S : State σ) (p : Party) (q : Query) : 0 ≤ S.weight p q := Law.pr_nonneg _ _

theorem Proper.of_weight_pos (h : S.Proper) (pos : 0 < S.weight p q) : ¬S.board.Public q ∧ q.length ≤ σ.n :=
  let ⟨w, mem, held⟩ := Law.pr_pos_iff.1 pos
  ⟨held.1, held.length_le h.board (h.views p w mem)⟩

theorem Proper.abortIf (h : S.Proper) (bad : Party → View σ → Prop) : (S.abortIf bad).Proper :=
  ⟨h.board, fun p _ mem => let ⟨w, hw, eq⟩ := Law.mem_support_map.1 mem; eq ▸ (h.views p w hw).abortIf _⟩

theorem weight_abortIf : (S.abortIf bad).weight p q = (S.law p).pr fun w => ¬bad p w ∧ S.board.Holds w q :=
  (S.law p).pr_congr fun _ => Board.holds_abortIf

theorem weight_abortIf_le : (S.abortIf bad).weight p q ≤ S.weight p q :=
  weight_abortIf.le.trans (Law.pr_mono _ fun _ => And.right)

end State

end Garbling.Blind
