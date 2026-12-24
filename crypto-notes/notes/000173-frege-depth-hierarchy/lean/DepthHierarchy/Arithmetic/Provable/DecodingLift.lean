import DepthHierarchy.Arithmetic.Provable.Decoding
import DepthHierarchy.Formulas.Lift
/-!
# In the natural numbers, each clause of the coded lift is a clause of the lift

If a coded 3-CNF can be read as `τ`, then its coded lift can be read as `lift a a τ`. The check goes clause by clause.
-/
namespace DepthHierarchy.Arithmetic.Provable
open ProofSystems

namespace Reading
variable {η : Family} {a : ℕ} {τ : ThreeCNF} (R : Reading η a τ)

noncomputable def chain (x : ℕ) : Lift.Chain τ :=
  match entries x with
  | [y] => .toVar (R.var y)
  | [l₀, l₁, l₂, j] => .toClause (R.clause ![l₀, l₁, l₂]) (.ofNat _ j)
  | _ => .toVar (R.var 0)

noncomputable def table (x : ℕ) : Lift.Table τ a :=
  match entries x with
  | [y] => .ofVar (R.var y)
  | [ch, i] => .inner (R.chain ch) (.ofNat _ i)
  | [l₀, l₁, l₂] => .ofClause (R.clause ![l₀, l₁, l₂])
  | _ => .root

noncomputable def liftVar [NeZero a] (x : ℕ) : Lift.Var τ a (Lift.rows a a) :=
  match entries x with
  | [y, r] => .value (R.var y) (.ofNat _ r)
  | [X, r, w] => .color (R.table X) (.ofNat _ r) (.ofNat _ w)
  | [ch, i, r, s] => .matched (R.chain ch) (.ofNat _ i) (.ofNat _ r) (.ofNat _ s)
  | [s, ch, i, forward, r] => .aux (R.chain ch) (.ofNat _ i) (forward = 1) (.ofNat _ r) (.ofNat _ s)
  | [l₀, l₁, l₂, j, i, r] => .carried (R.clause ![l₀, l₁, l₂]) (.ofNat _ j) (.ofNat _ (i - 1)) (.ofNat _ r)
  | _ => .color .root 0 0

/-- The coded chain `ch` is read as `ch'`. -/
structure ReadsChain (ch : Chain ℕ) (ch' : Lift.Chain τ) : Prop where
  name : R.chain ch.name = ch'
  source : R.table ch.source = ch'.source
  target : R.table ch.target = ch'.target

variable {c C : Fin 3 → ℕ} {ch : Chain ℕ} {ch' : Lift.Chain τ}

theorem reads_varChain (y : ℕ) : R.ReadsChain (varChain y) (.toVar (R.var y)) := by
  constructor <;> simp [varChain, chain, table, Lift.Chain.source, Lift.Chain.target]

theorem reads_clauseChain (hc : η.Has a c) (j : Fin 3) : R.ReadsChain (clauseChain c j) (.toClause (R.clause c) j) := by
  have first : (τ.lit (R.clause c) j).1 = R.var (half (c j)) := congrArg Prod.fst (R.reads c hc j).symm
  constructor <;> simp [clauseChain, chain, table, Lift.Chain.source, Lift.Chain.target, triple_entries, first]

theorem reads_table (h : R.ReadsChain ch ch') (i : Fin (a + 1)) : R.table (ch.table a i.val) = ch'.table i := by
  unfold Chain.table Lift.Chain.table
  split_ifs
  exacts [h.source, h.target, by simp [table, h.name]]

variable [NeZero a]

theorem reads_holds (hc : η.Has a c) (j : Fin 3) (i : Fin (a + 1)) (r : Fin (Lift.rows a a)) (b : Bool) :
    readLiteral R.liftVar (holds c j i.val r.val b) = Lift.holds (R.clause c) j i r b := by
  unfold holds Lift.holds
  rw [← R.reads c hc j]
  cases i using Fin.cases with
  | zero =>
    have read : R.liftVar (value (half (c j)) r.val) = .value (R.var (half (c j))) r := by simp [liftVar, value]
    rw [ite_eq_left (Fin.val_zero _), Fin.cases_zero]
    split_ifs with even <;> rw [read_literal read, readLiteral]
    · rw [decide_eq_false (not_not.2 even), Bool.false_beq]
    · rw [decide_eq_true even, Bool.true_beq]
  | succ i =>
    rw [ite_eq_right (show ¬i.succ.val = 0 from Nat.succ_ne_zero _), Fin.cases_succ]
    exact read_literal (by simp [liftVar, triple_entries])

theorem reads_rootClause (h : RootClause a C) : ∃ c, ReadsAs R.liftVar C (Lift.lit c) := by
  obtain ⟨r, hr, w, hw, u, -, w', hw', e, rfl⟩ := h
  lift r to Fin (Lift.rows a a) using hr
  lift w to Fin a using hw
  obtain rfl : r.val % a = w' := by
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hw']
  have read : R.liftVar (color (tuple []) r.val w.val) = .color .root r w := by simp [liftVar, color, table]
  refine ⟨.root r w, readsAs_unit ?_⟩
  split_ifs with first same <;> rw [read_literal read]
  · rw [decide_eq_false fun h => h.1 first]
  · rw [decide_eq_true ⟨first, same⟩]
  · rw [decide_eq_false fun h => same h.2]

theorem reads_chainClause (hch : R.ReadsChain ch ch') (h : ChainClause a ch C) : ∃ c, ReadsAs R.liftVar C (Lift.lit c) := by
  obtain ⟨i, hi, r, hr, b, h⟩ := h
  lift i to Fin a using hi
  lift r to Fin (Lift.rows a a) using hr
  have partners (b) (s : Fin (Lift.rows a a)) : R.liftVar (partner ch i.val b r.val s.val) = Lift.partner ch' i b r s := by
    cases b <;> simp [liftVar, partner, matched, Lift.partner, hch.name]
  have colors (i : Fin (a + 1)) (r : Fin (Lift.rows a a)) (w : Fin a) :
      R.liftVar (color (ch.table a i.val) r.val w.val) = .color (ch'.table i) r w := by
    simp [liftVar, color, R.reads_table hch]
  obtain h | ⟨s, hs, s', hs', ne, rfl⟩ | ⟨s, hs, w, hw, rfl⟩ := h
  · obtain ⟨piece, h⟩ := Split.readsAs (var := R.liftVar) (m := Lift.rows a a) h (.aux ch' i b r) _
      (by simp [liftVar, hch.name]) fun s => read_literal (partners b s)
    exact ⟨.somePartner ch' i b r piece, h⟩
  · lift s to Fin (Lift.rows a a) using hs
    lift s' to Fin (Lift.rows a a) using hs'
    exact ⟨.onePartner ch' i b r s s' fun e => ne (congrArg _ e),
      readsAs_triple (read_literal (partners b s)) (read_literal (partners b s')) (read_literal (partners b s'))⟩
  · lift s to Fin (Lift.rows a a) using hs
    lift w to Fin a using hw
    exact ⟨.sameColor ch' i r s w b,
      readsAs_triple (read_literal (partners true s)) (read_literal (colors i.castSucc r w)) (read_literal (colors i.succ s w))⟩

theorem reads_valueClause (hc : η.Has a c) {j : Fin 3} (h : ValueClause a c j C) : ∃ c, ReadsAs R.liftVar C (Lift.lit c) := by
  obtain ⟨i, hi, r, hr, s, hs, b, rfl⟩ := h
  lift i to Fin a using hi
  lift r to Fin (Lift.rows a a) using hr
  lift s to Fin (Lift.rows a a) using hs
  exact ⟨.sameValue (R.clause c) j i r s b, readsAs_triple
    (read_literal (by simp [liftVar, matched, (R.reads_clauseChain hc j).name]))
    (R.reads_holds hc j i.castSucc r _) (R.reads_holds hc j i.succ s _)⟩

theorem reads_rowClause (hc : η.Has a c) (h : RowClause a c C) : ∃ c, ReadsAs R.liftVar C (Lift.lit c) := by
  obtain ⟨r, hr, rfl⟩ := h
  lift r to Fin (Lift.rows a a) using hr
  have read j := R.reads_holds hc j (Fin.last a) r true
  exact ⟨.row (R.clause c) r, readsAs (read 0) (read 1) (read 2)⟩

include R in
theorem reading_lift : Nonempty (Reading η.lift a (lift a a τ)) := by
  refine nonempty (τ := lift a a τ) (.root 0 0) R.liftVar ?_
  rintro C (h | ⟨y, -, h⟩ | h)
  · exact R.reads_rootClause h
  · exact R.reads_chainClause (R.reads_varChain y) h
  · obtain ⟨c, hc, h | ⟨j, h | h⟩⟩ := h.exists
    exacts [R.reads_rowClause hc h, R.reads_chainClause (R.reads_clauseChain hc j) h, R.reads_valueClause hc h]

end Reading

theorem reading_eta (a : ℕ) [NeZero a] : ∀ d, Nonempty (Reading (etaFamily d) a (eta d a))
  | 0 => reading_orderings a
  | d + 1 => (reading_eta a d).elim fun R => R.reading_lift

end DepthHierarchy.Arithmetic.Provable
