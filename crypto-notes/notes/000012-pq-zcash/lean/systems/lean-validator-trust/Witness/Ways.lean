import Planted.EmptyReportWardens
/-! Each way to win that the page lists under Broken, as a statement of its own. A warden with empty reports that takes a small chain
without a pair, on which one of them holds, fails Bounds. Deleting a clause of Dbl or Dev breaks the line for it. -/
namespace ByteValidator.Witness
open PlantedCases
variable {c : Cfg} {N : Claims} {ch : Chain} {z : Form × Signed}
def Bad (c : Cfg) (N : Claims) (ch : Chain) : Prop := ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch
theorem broken_iff {V U T} (P : Play V U) (ω : Tape T) : P.Broken ω ↔ P.Lost ω Bad := .rfl
theorem inflated (n : N.notes.Nodup) (l : ∀ o ∈ N.notes, ch.Live c o) (d : ch.pool c < ((N.notes.map (·.v)).sum : Nat)) : Bad c N ch := .inl ⟨n, l, d⟩
theorem spent_twice {o} (m : o ∈ N.notes) {k k' : Fin ch.forms.length} {i i'} (d : (k, i) ≠ (k', i')) (s : ch.forms[k].Shows c i o) (s' : ch.forms[k'].Shows c i' o) :
    Bad c N ch := .inr (.inl (.inl ⟨o, m, k, k', i, i', d, s, s'⟩))
theorem leaf_twice (h : ¬ (ch.mints.map (·.cm c) ++ ch.forms.flatMap (·.cms)).Nodup) : Bad c N ch := .inr (.inl (.inr h))
theorem txid_twice (h : ¬ (ch.txs.map (·.2.m)).Nodup) : Bad c N ch := .inr (.inr (.inl h))
theorem expired (m : z ∈ ch.txs) (a : 0 < z.2.ex) (b : z.2.ex < z.1.t) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inl (.inl ⟨a, b⟩)⟩))
theorem dead_anchor (m : z ∈ ch.txs) (a : z.1.l + c.life ≤ z.1.t) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inl (.inr a)⟩))
theorem other_data (m : z ∈ ch.txs) {s} (a : s ∈ N.signed) (b : s.m = z.2.m) (d : s ≠ z.2) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inr (.inl ⟨s, a, b, d⟩)⟩))
section
variable (m : z ∈ ch.txs) {q : Plan} (a : q ∈ N.plans) {g : Nat} (b : z.1.as[g]? = name (H q.B))
include m a b
theorem other_size (d : q.n ≠ z.1.n) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d x.1⟩)⟩))
theorem other_group (d : q.g ≠ g) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d x.2.1⟩)⟩))
theorem other_input (d : q.id ≠ z.2.id) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d x.2.2.1⟩)⟩))
theorem late_anchor (d : q.lmax < z.1.l) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d.not_ge x.2.2.2.1⟩)⟩))
theorem other_change (e : g = 0) (d : z.1.cms[0]? ≠ some ((H (cmc c q.ow ((H (z.1.alc 0)).take 32) 0 (q.w - z.1.fee))).take 62)) : Bad c N ch :=
  .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d (x.2.2.2.2.1 e).2.2⟩)⟩))
theorem other_note {o} (i : o ∈ N.notes) (s : z.1.Shows c (2 * g + 0) o) (d : q.c0 ≠ wd (o.cm c) 0) : Bad c N ch :=
  .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d ((x.2.2.2.2.2 o i 0 two_pos).1.2 s)⟩)⟩))
theorem over_cap (e : g = 0) (d : q.cap < z.1.fee) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d.not_ge (x.2.2.2.2.1 e).1⟩)⟩))
theorem over_value (e : g = 0) (d : q.w < z.1.fee) : Bad c N ch := .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d.not_ge (x.2.2.2.2.1 e).2.1⟩)⟩))
theorem other_second {o} (i : o ∈ N.notes) (s : z.1.Shows c (2 * g + 1) o) (d : q.c1 ≠ wd (o.cm c) 0) : Bad c N ch :=
  .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => d ((x.2.2.2.2.2 o i 1 one_lt_two).1.2 s)⟩)⟩))
theorem not_shown {o j} (i : o ∈ N.notes) (l : j < 2) (s : ¬ z.1.Shows c (2 * g + j) o) (d : (if j = 0 then q.c0 else q.c1) = wd (o.cm c) 0) : Bad c N ch :=
  .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => s ((x.2.2.2.2.2 o i j l).1.1 d)⟩)⟩))
theorem still_live {o j} (i : o ∈ N.notes) (l : j < 2) (s : z.1.Shows c (2 * g + j) o) (d : ch.Live c o) : Bad c N ch :=
  .inr (.inr (.inr ⟨z, m, .inr (.inr ⟨q, a, g, b, fun x => (x.2.2.2.2.2 o i j l).2 s d⟩)⟩))
end
theorem bites {W : Warden} (S : Rig W) {o E} (f : Fact o E) (a : S.Acc o.1) (h : ∀ ch ∈ parse c0 o.1, o.2.Fits ∧ Bad c0 o.2 ch) : ¬ Bounds W :=
  broken_bite S f a h
end ByteValidator.Witness
#print axioms ByteValidator.Witness.bites
