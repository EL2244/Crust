import LatticeNode.StampPremises
import LatticeNode.Supply
import LatticeNode.Authority
/-! End statements over the anchor chain. A Ledger over K.histW comes from Accepted.ledger
(every expected root is a root of a derivable stamp at a canonical anchor). -/
namespace LatticeNode
open Finset
variable {F : Type} [Field F] {E : Env F} {K : Chain E} {Λ : Ledger E K.histW}

/-- Theorem F: no epoch records a value twice, and every root of an accepted stamp is a true fact, with
exclusion read as absence. -/
theorem main_facts {cn : F} (A : Accepted K cn) (H : Hyp E cn) (φ : Filing K (A.ledger H)) :
    (∀ j, K.Sqf j) ∧ ∀ P r, K.Covers cn P r → E.Fact K.hist P r :=
  ⟨A.sqf H φ, fun _ _ ⟨_, _, h1, h2, h3⟩ => fact_root K H (A.sqf H φ) h1 h3 h2⟩

/-- Theorem F at one position, written out. Each pair of an accepted version belongs to an output, or to a
spend whose commitment lies in a chunk of its epoch below an allowed anchor, and whose nullifiers up to two
epochs back lie in no chunk of their epochs. -/
theorem main_action {cn : F} (A : Accepted K cn) (H : Hyp E cn) (φ : Filing K (A.ledger H)) {k i}
    (hk : k < A.N) (hi : i < (A.B k).n) :
    (∃ au v, E.OutRel ((A.B k).L i) ((A.B k).tg0 i) ((A.B k).tg1 i) au v) ∨
    ∃ n dl, E.SpendLoc ((A.B k).L i) ((A.B k).tg0 i) ((A.B k).tg1 i) (A.B k).x n dl ∧
      (∃ P q nm lh c, A.Anc k P ∧ q < P ∧ q < K.len ∧ K.tick q = .st n.e0 nm lh c ∧ n.cm ∈ c) ∧
      ∀ j q nm lh c, n.e0 ≤ j → j + 2 ≤ (A.B k).x / E.EL → q < K.len → K.tick q = .st j nm lh c →
        E.nfv n.mky j ∉ c := by
  rcases (A.ledger H).act hk hi with ⟨n, P, dl, a, b, ⟨q, nm, lh, c, h⟩, o⟩ | h
  · exact Or.inr ⟨n, dl, b, ⟨P, q, nm, lh, c, a, h⟩, fun j q nm lh c h1 h2 h3 h4 h5 =>
      o j h1 h2 ((A.sqf H φ j).simple _) ⟨q, nm, lh, c, h3, h3, h4, h5⟩⟩
  · exact Or.inl h

/-- The history under which main_facts reads a fact: recorded below P, and recorded nowhere. -/
theorem hist_iff (K : Chain E) (j y P) :
    (K.hist.Inc j y P ↔ ∃ q nm lh c, q < P ∧ q < K.len ∧ K.tick q = .st j nm lh c ∧ y ∈ c) ∧
    (K.hist.Out j y ↔ ∀ q nm lh c, q < K.len → K.tick q = .st j nm lh c → y ∉ c) :=
  ⟨Iff.rfl, fun h q nm lh c a b d => h ⟨q, nm, lh, c, a, a, b, d⟩, fun h ⟨q, nm, lh, c, a, _, b, d⟩ => h q nm lh c a b d⟩

/-- Solvency: the pool covers any set of created notes that no accepted action spends. -/
theorem main_solvent (φ : Filing K Λ) {n} (hn : n ≤ Λ.N) (U : Finset Occ) (hU : U ⊆ Λ.items n)
    (hu : ∀ c ∈ U, ¬ Λ.Spent n c) :
    ((∑ c ∈ U, E.cmVal ((Λ.B c.1).base c.2) : Nat) : Int) ≤
      - ∑ k ∈ range n, ((Λ.B k).vbal + (Λ.B k).fee) := by
  classical
  rw [Λ.supply φ.filed hn]
  exact_mod_cast sum_le_sum_of_subset (fun c hc => mem_filter.2 ⟨hU hc, hu c hc⟩)

/-- A created note of an honest t-of-n policy with fewer than t corrupt members counts as spent only
if an uncorrupted member showed the spender's sighash with a mask holding the spending position. -/
theorem main_no_theft {C : Hist F} (Λ : Ledger E C) {n c h alg t nk key} (hn : n ≤ Λ.N)
    (hh : E.NoteOK h) (hc : h.cm = (Λ.B c.1).base c.2) (hp : E.Pol h.ak alg t nk key)
    (bad : Finset Nat) (hb : bad.card < t) (Scr : Nat → F → Finset Nat → Prop)
    (euf : ∀ j msg, j < nk → j ∉ bad → E.Sig alg (key j) h.ak msg → ∃ m s com flo, s ⊆ range 250 ∧
      E.Hs .msg [m, (maskOf s : F), com, flo] msg ∧ Scr j m s)
    (hs : Λ.Spent n c) : ∃ a ∈ Λ.acts n, Λ.Spends a c ∧
      ∃ j s, j < nk ∧ j ∉ bad ∧ a.2 ∈ s ∧ Scr j (Λ.B a.1).m s := by
  obtain ⟨a, ha, nt, h1, h2, h3⟩ := hs
  have m : a.1 < n ∧ a.2 < (Λ.B a.1).n := by simpa [Ledger.acts] using ha
  exact ⟨a, ha, ⟨nt, h1, h2, h3⟩, Λ.quorum_screen (by omega) hp bad hb Scr euf
    (Λ.no_theft (by omega) m.2 h1 hh (h2.trans hc.symm))⟩

/-- A bundle with vbal + fee > 0 holds a spend, so its list is accepted once. -/
theorem main_txid_once (φ : Filing K Λ) {k k'} (hk : k < Λ.N) (hk' : k' < Λ.N)
    (hpos : 0 < (Λ.B k).vbal + (Λ.B k).fee) (hn : (Λ.B k).n = (Λ.B k').n)
    (hL : ∀ i, i < (Λ.B k).n → (Λ.B k).L i = (Λ.B k').L i) : k = k' := by
  have hb := Λ.balance hk
  have : ∑ i ∈ range (Λ.B k).n, E.spVal ((Λ.B k).L i) ≠ 0 := by omega
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero this
  have hi := mem_range.1 hi
  rcases Λ.act hk hi with ⟨nt, h⟩ | ⟨_, _, _, _, _, _, _, _, a, _⟩
  · exact (Λ.once φ.filed hk hk' hi (hn ▸ hi) h (hL i hi)).1
  · exact (hne (valOf_zero a)).elim

/-- Two created notes that share a nullifier, at any indices, are one filing. -/
theorem main_nf_disjoint {C : Hist F} (Λ : Ledger E C) {k i k' i' j j' y} {n n' : Note F}
    (hk : k < Λ.N) (hk' : k' < Λ.N) (hi : i ≤ (Λ.B k).n) (hi' : i' ≤ (Λ.B k').n)
    (h : E.NoteOK n) (h' : E.NoteOK n') (c : (Λ.B k).base i = n.cm) (c' : (Λ.B k').base i' = n'.cm)
    (e : Λ.e k = n.e0) (e' : Λ.e k' = n'.e0) (f : E.Nf n.mky j y) (f' : E.Nf n'.mky j' y) :
    k = k' ∧ i = i' := by
  obtain ⟨a, b⟩ := note_mk h h' (Nf_mk f f')
  have l : ∀ k, k < Λ.N → Λ.e k < 2^32 := fun k hk => lt_of_le_of_lt (Nat.div_le_self _ _) (Λ.x_lt k hk)
  have l1 := l k hk
  have l2 := l k' hk'
  have : n.e0 = n'.e0 := E.cast32 (by omega) (by omega) b
  exact Λ.uniq n.e0 k i k' i' hk hk' hi hi' e (e'.trans this.symm) (c.trans (a.trans c'.symm))

end LatticeNode
#print axioms LatticeNode.main_nf_disjoint
#print axioms LatticeNode.main_facts
#print axioms LatticeNode.main_action
#print axioms LatticeNode.hist_iff
#print axioms LatticeNode.main_solvent
#print axioms LatticeNode.main_no_theft
#print axioms LatticeNode.main_txid_once
