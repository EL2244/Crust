import DepthHierarchy.Numbering.Program
import DepthHierarchy.Formulas.Lift
/-!
# The program lists exactly the clauses of the lifted formula
-/
namespace DepthHierarchy.Listing
open ProofSystems List

section Correctness
open Lift
variable {τ : ThreeCNF} {q K : ℕ} (name : τ.Var → ℕ) (label : τ.Clause → ℕ)

def chainName : Chain τ → Word
  | .toVar y => [name y]
  | .toClause c j => [label c, j]

def tableName : Table τ q → Word
  | .root => [0]
  | .ofVar y => [1, name y]
  | .ofClause c => [2, label c]
  | .inner ch i => 3 :: i :: chainName name label ch

def chainEntry (ch : Chain τ) : Word × Word × Word :=
  (chainName name label ch, tableName (q := 0) name label ch.source, tableName (q := 0) name label ch.target)

def varName : Var τ q K → Word
  | .color X r w => 0 :: r :: w :: tableName name label X
  | .value y r => [1, name y, r]
  | .carried c j i r => [2, label c, j, i, r]
  | .matched ch i r s => 3 :: i :: r :: s :: chainName name label ch
  | .aux ch i f r s => 4 :: i :: f.toNat :: r :: s :: chainName name label ch

def clauseName : Lift.Clause τ q K → Word
  | .root r w => [0, r, w]
  | .somePartner ch i f r p => 1 :: i :: f.toNat :: r :: position p :: chainName name label ch
  | .onePartner ch i f r s s' _ => 2 :: i :: f.toNat :: r :: s :: s' :: chainName name label ch
  | .sameColor ch i r s w b => 3 :: i :: r :: s :: w :: b.toNat :: chainName name label ch
  | .sameValue c j i r s b => [4, label c, j, i, r, s, b.toNat]
  | .row c r => [5, label c, r]

local notation "⟪" c "⟫" =>
  entry (τ := ThreeCNF.mk (Var τ q K) (Lift.Clause τ q K) Lift.lit) (varName name label) (clauseName name label) c

theorem litAt_entry (c : τ.Clause) (j : Fin 3) : litAt (entry name label c) j = (name (τ.lit c j).1, (τ.lit c j).2) :=
  match j with | 0 | 1 | 2 => rfl

theorem tableAt_eq (ch : Chain τ) (i : Fin (q + 1)) : tableAt q (chainEntry name label ch) i = tableName name label (ch.table i) := by
  unfold tableAt Chain.table
  split_ifs <;> cases ch <;> rfl

theorem holdsAt_eq (c : τ.Clause) (j : Fin 3) (i : Fin (q + 1)) (r : Fin K) (b : Bool) :
    holdsAt (entry name label c) j i r b = (varName name label (holds c j i r b).1, (holds c j i r b).2) := by
  rw [holdsAt, litAt_entry]
  cases i using Fin.cases <;> simp [holds, varName, entry]

theorem partnerAt_eq (ch : Chain τ) (i : Fin q) (f : Bool) (r s : Fin K) :
    partnerAt (chainEntry name label ch).1 i f r s = varName name label (partner ch i f r s) := by
  cases f <;> rfl

theorem somePartnerEntry_eq (ch : Chain τ) (i : Fin q) (f) (r : Fin K) (p : Piece K) :
    somePartnerEntry K (chainEntry name label ch) i f r (position p) = ⟪.somePartner ch i f r p⟫ := by
  cases p with
  | first => rw [somePartnerEntry, pieceAt, position, ite_eq_right (by omega), ite_eq_left rfl]; rfl
  | step j => rw [somePartnerEntry, pieceAt, position, ite_eq_left j.2, partnerAt_eq]; rfl
  | last => rw [somePartnerEntry, pieceAt, position, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem onePartnerEntry_eq (ch : Chain τ) (i : Fin q) (f) (r : Fin K) {s s' : Fin K} (h : s ≠ s') :
    onePartnerEntry (chainEntry name label ch) i f r (s, s') = ⟪.onePartner ch i f r s s' h⟫ := by
  cases f <;> rfl

theorem sameColorEntry_eq (ch : Chain τ) (i : Fin q) (r s : Fin K) (w : Fin q) (b) :
    sameColorEntry q (chainEntry name label ch) i r s w b = ⟪.sameColor ch i r s w b⟫ := by
  rw [sameColorEntry, show tableAt q _ i = _ from tableAt_eq name label ch i.castSucc,
    show tableAt q _ (i + 1) = _ from tableAt_eq name label ch i.succ]
  rfl

theorem sameValueEntry_eq (c : τ.Clause) (j : Fin 3) (i : Fin q) (r s : Fin K) (b) :
    sameValueEntry (entry name label c) j i r s b = ⟪.sameValue c j i r s b⟫ := by
  rw [sameValueEntry, show holdsAt _ j i r _ = _ from holdsAt_eq name label c j i.castSucc r (!b),
    show holdsAt _ j (i + 1) s _ = _ from holdsAt_eq name label c j i.succ s b]
  rfl

theorem rowEntry_eq (c : τ.Clause) (r : Fin K) : rowEntry q (entry name label c) r = ⟪.row c r⟫ := by
  have h := fun j => holdsAt_eq name label c j (Fin.last q) r true
  rw [rowEntry, show holdsAt _ 0 q r _ = _ from h 0, show holdsAt _ 1 q r _ = _ from h 1, show holdsAt _ 2 q r _ = _ from h 2]
  rfl

theorem toNat_inj {a b : Bool} : a.toNat = b.toNat ↔ a = b := by decide +revert

theorem exists_bool (P : Bool → Prop) : (∃ b, b ∈ bools ∧ P b) ↔ ∃ b, P b := by simp [bools]

theorem exists_distinct (P : ℕ × ℕ → Prop) : (∃ p, p ∈ (range K).offDiag ∧ P p) ↔ ∃ s s' : Fin K, s ≠ s' ∧ P (s, s') := by
  simp only [nodup_range.mem_offDiag, Prod.exists, and_assoc, exists_and_left, exists_range, Fin.val_ne_iff]

variable {name label} {L : Listing ℕ} (h : L.Lists τ name label)
include h

theorem Lists.chainName_inj {ch ch' : Chain τ} : chainName name label ch = chainName name label ch' ↔ ch = ch' := by
  cases ch <;> cases ch' <;> simp [chainName, h.name_injective.eq_iff, h.label_injective.eq_iff, Fin.val_inj]

theorem Lists.tableName_inj {X X' : Table τ q} : tableName name label X = tableName name label X' ↔ X = X' := by
  cases X <;> cases X' <;> simp [tableName, h.name_injective.eq_iff, h.label_injective.eq_iff, Fin.val_inj, h.chainName_inj, and_comm]

theorem Lists.exists_chain (P : _ → Prop) : (∃ x, x ∈ chains L ∧ P x) ↔ ∃ ch, P (chainEntry name label ch) := by
  simp only [chains, mem_append, mem_flatMap, mem_map, h.exists_var, h.exists_clause, exists_range, litAt_entry]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩ | ⟨c, j, rfl⟩, e⟩
    exacts [⟨.toVar y, e⟩, ⟨.toClause c j, e⟩]
  · rintro ⟨y | ⟨c, j⟩, e⟩
    exacts [⟨_, .inl ⟨y, rfl⟩, e⟩, ⟨_, .inr ⟨c, j, rfl⟩, e⟩]

theorem Lists.exists_table (P : _ → Prop) : (∃ x, x ∈ tables q L ∧ P x) ↔ ∃ X : Table τ q, P (tableName name label X) := by
  simp only [tables, mem_append, mem_flatMap, mem_map, mem_singleton, h.exists_var, h.exists_clause, h.exists_chain, exists_range]
  constructor
  · rintro ⟨_, ((rfl | ⟨y, rfl⟩) | ⟨c, rfl⟩) | ⟨ch, i, rfl⟩, e⟩
    exacts [⟨.root, e⟩, ⟨.ofVar y, e⟩, ⟨.ofClause c, e⟩, ⟨.inner ch i, e⟩]
  · rintro ⟨_ | y | c | ⟨ch, i⟩, e⟩
    exacts [⟨_, .inl (.inl (.inl rfl)), e⟩, ⟨_, .inl (.inl (.inr ⟨y, rfl⟩)), e⟩, ⟨_, .inl (.inr ⟨c, rfl⟩), e⟩,
      ⟨_, .inr ⟨ch, i, rfl⟩, e⟩]

theorem Lists.mem_liftedVars (x : Word) : x ∈ liftedVars q K L ↔ ∃ v : Var τ q K, varName name label v = x := by
  simp only [liftedVars, mem_append, mem_flatMap, mem_map, h.exists_var, h.exists_clause, h.exists_chain, h.exists_table,
    exists_range, exists_bool, or_assoc]
  constructor
  · rintro (⟨X, r, w, e⟩ | ⟨y, r, e⟩ | ⟨c, j, i, r, e⟩ | ⟨ch, i, r, s, e⟩ | ⟨ch, i, f, r, s, e⟩)
    exacts [⟨.color X r w, e⟩, ⟨.value y r, e⟩, ⟨.carried c j i r, e⟩, ⟨.matched ch i r s, e⟩, ⟨.aux ch i f r s, e⟩]
  · rintro ⟨⟨X, r, w⟩ | ⟨y, r⟩ | ⟨c, j, i, r⟩ | ⟨ch, i, r, s⟩ | ⟨ch, i, f, r, s⟩, e⟩
    exacts [.inl ⟨X, r, w, e⟩, .inr (.inl ⟨y, r, e⟩), .inr (.inr (.inl ⟨c, j, i, r, e⟩)),
      .inr (.inr (.inr (.inl ⟨ch, i, r, s, e⟩))), .inr (.inr (.inr (.inr ⟨ch, i, f, r, s, e⟩)))]

theorem Lists.mem_liftedClauses (x) : x ∈ liftedClauses q K L ↔ ∃ c, ⟪c⟫ = x := by
  simp only [liftedClauses, mem_append, mem_flatMap, mem_map, h.exists_clause, h.exists_chain, exists_range, exists_bool,
    exists_piece, exists_distinct, or_assoc, somePartnerEntry_eq, sameColorEntry_eq, sameValueEntry_eq, rowEntry_eq]
  constructor
  · rintro (⟨r, w, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨ch, i, f, r, s, s', ne, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, e⟩)
    exacts [⟨.root r w, e⟩, ⟨_, e⟩, ⟨_, (onePartnerEntry_eq name label ch i f r ne).symm.trans e⟩, ⟨_, e⟩, ⟨_, e⟩, ⟨_, e⟩]
  · rintro ⟨c, e⟩
    cases c with
    | root r w => exact .inl ⟨r, w, e⟩
    | somePartner => exact .inr (.inl ⟨_, _, _, _, _, e⟩)
    | onePartner ch i f r s s' ne =>
      exact .inr (.inr (.inl ⟨ch, i, f, r, s, s', ne, (onePartnerEntry_eq name label ch i f r ne).trans e⟩))
    | sameColor => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, e⟩)))
    | sameValue => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, e⟩))))
    | row => exact .inr (.inr (.inr (.inr (.inr ⟨_, _, e⟩))))

end Correctness

theorem Numbers.lifted {L : Listing ℕ} {τ : ThreeCNF} (h : L.Numbers τ) (q M : ℕ) :
    (lifted q (Lift.rows q M) L).Numbers (lift q M τ) := by
  obtain ⟨name, label, h⟩ := h.lists
  refine Lists.renumber (τ := lift q M τ) (name := varName name label) (label := clauseName name label)
    ⟨?_, ?_, h.mem_liftedVars, h.mem_liftedClauses⟩
  · rintro ⟨⟩ ⟨⟩ <;> simp +contextual [varName, h.name_injective.eq_iff, h.label_injective.eq_iff, Fin.val_inj, toNat_inj,
      h.chainName_inj, h.tableName_inj]
  · rintro ⟨⟩ ⟨⟩ <;> simp +contextual [clauseName, h.label_injective.eq_iff, Fin.val_inj, toNat_inj, position_inj, h.chainName_inj]

end DepthHierarchy.Listing
