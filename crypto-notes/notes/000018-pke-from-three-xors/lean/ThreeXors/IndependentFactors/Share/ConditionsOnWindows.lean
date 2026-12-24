import ThreeXors.IndependentFactors.Share.StagesAlongLevels
import ThreeXors.ThinTables.Windows.StocksOfLiterals

/-! # Large windows, pools and sign patterns

This file has the language of Theorem 20.26(d) to (g). A window is large if it contains the set of a short consistent
term (`Inside`, Definition 18.8), and `Listed.Covered` lists the windows of a sharing that have to be large. The
literals of the terms come from the sources of the stages. If these sources are distinct, then one label satisfies all
the literals with a given sign pattern (Definition 20.25, `Distinct.signed_le_held`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- The tables that lie on the windows satisfying `p`, that is, the sums of tables each of which is blind to such a
window. -/
def span {X : Type} (p : Finset X → Prop) : Keys.Sub X := ⨆ (W) (_ : p W), Bl W

theorem Bl_le_span {X : Type} {p : Finset X → Prop} {W : Finset X} (h : p W) : Bl W ≤ span p :=
  le_iSup₂_of_le W h le_rfl

theorem span_mono {X : Type} {p q : Finset X → Prop} (h : ∀ W, p W → q W) : span p ≤ span q :=
  iSup₂_le fun W hW => Bl_le_span (h W hW)

/-- The shape of Theorem 20.26(d) to (g). Remainders and cross terms between shares lie on windows that satisfy `p`.
Cofactors and right factors of shares lie on windows that satisfy `p₁`. Posts and left factors of shares with the mark
or kind `κ` have windows that satisfy `p₀ κ`. The aggregates of the classes of `P` are the exception, since their posts,
cofactors and cross terms have the windows of `P`. -/
structure Listed.Covered {X Cl H : Type} [DecidableEq X] {P : Pairs X} {l : ℕ} (τ : Listed P Cl H l) (cls : P.O → Cl)
    (p p₁ : Finset X → Prop) (p₀ : ℕ × Option (Fin 3 × Bool) → Finset X → Prop) : Prop where
  /-- The remainders, apart from the cross terms of the classes of `P`. -/
  rest : ∀ o, τ.rest o ≤ P.cross cls o ⊔ span p
  /-- The cross terms between different shares of the same stage and type. -/
  cross : ∀ j j', j ≠ j' → (τ.kind j).1 = (τ.kind j').1 → (τ.kind j).2.1 = (τ.kind j').2.1 →
    p (τ.win j' 0 ∩ τ.win j 1)
  /-- The cofactors of the aggregates of the classes of `P`. -/
  cof_class : ∀ o t c, τ.mark t = .inl c → τ.cof o t ≤ P.rightSpace o
  /-- The cofactors of the other aggregates. -/
  cof : ∀ o t κ, τ.mark t = .inr κ → τ.cof o t ≤ span p₁
  /-- The right factors of the shares. -/
  win_one : ∀ j, p₁ (τ.win j 1)
  /-- The left factors of the shares. -/
  win_zero : ∀ j, p₀ ((τ.kind j).1, some (τ.kind j).2) (τ.win j 0)
  /-- The posts in the aggregates of the classes of `P`. -/
  post_class : ∀ q c, τ.mark (τ.letter q) = .inl c → ∃ i, cls (P.orgA i) = c ∧ τ.postWin q = P.α i
  /-- The posts in the other aggregates. -/
  post : ∀ q κ, τ.mark (τ.letter q) = .inr κ → p₀ κ (τ.postWin q)

/-- The three conditions on windows can be weakened. -/
theorem Listed.Covered.mono {X Cl H : Type} [DecidableEq X] {P : Pairs X} {l : ℕ} {τ : Listed P Cl H l}
    {cls : P.O → Cl} {p p₁ q q₁ : Finset X → Prop} {p₀ q₀ : ℕ × Option (Fin 3 × Bool) → Finset X → Prop}
    (h : τ.Covered cls p p₁ p₀) (e : ∀ W, p W → q W) (e₁ : ∀ W, p₁ W → q₁ W) (e₀ : ∀ κ W, p₀ κ W → q₀ κ W) :
    τ.Covered cls q q₁ q₀ where
  rest o := (h.rest o).trans (sup_le_sup_left (span_mono e) _)
  cross j j' ne h₁ h₂ := e _ (h.cross j j' ne h₁ h₂)
  cof_class := h.cof_class
  cof o t κ ht := (h.cof o t κ ht).trans (span_mono e₁)
  win_one j := e₁ _ (h.win_one j)
  win_zero j := e₀ _ _ (h.win_zero j)
  post_class := h.post_class
  post q κ hq := e₀ _ _ (h.post q κ hq)

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

/-- **Definition 18.8:** `W` is (`own`, `c`)-large in `T`. Within `T`, it contains the set of a consistent term of at
most `c` literals, each of which is a node or lies in the pool `own`. -/
def Inside (σ : System Nd C X) (own : Lit Nd C → Prop) (c : ℕ) (T W : Finset X) : Prop :=
  ∃ L, Fresh own c L ∧ T ∩ σ.meet L ⊆ W

namespace Inside
variable {σ : System Nd C X} {own own' : Lit Nd C → Prop} {c c' : ℕ} {T T' W W' : Finset X}

/-- A window stays large when it grows, when the pool or the number of literals grows, and when `T` shrinks. -/
theorem mono (h : Inside σ own c T W) (e : own ≤ own') (hc : c ≤ c') (hT : T' ⊆ T) (hW : W ⊆ W') :
    Inside σ own' c' T' W' :=
  let ⟨L, hL, sub⟩ := h
  ⟨L, hL.mono e hc, ((Finset.inter_subset_inter_right hT).trans sub).trans hW⟩

/-- Every set is large in itself, by the empty term. -/
theorem self (T : Finset X) : Inside σ own 0 T T := ⟨∅, .empty, Finset.inter_subset_left⟩

/-- Intersecting with the set of a node costs one literal. -/
theorem node (h : Inside σ own c T W) (ν : Nd) : Inside σ own (c + 1) T (W ∩ σ.la ν) :=
  let ⟨L, hL, sub⟩ := h
  ⟨_, hL.insert_node ν, by rw [System.meet_insert, System.real_node]; grind⟩

/-- If the pools do not conflict, then an intersection of two large windows is large, and the numbers of literals
add. -/
theorem inter (h : Inside σ own c T W) (h' : Inside σ own' c' T W') (apart : Apart own own') :
    Inside σ (own ⊔ own') (c + c') T (W ∩ W') :=
  let ⟨L, hL, sub⟩ := h
  let ⟨L', hL', sub'⟩ := h'
  ⟨_, hL.union hL' apart, by rw [System.meet_union]; grind⟩

/-- If the pools do not conflict, then being large is transitive, and the numbers of literals add. -/
theorem trans {U : Finset X} (h : Inside σ own c U T) (h' : Inside σ own' c' T W) (apart : Apart own own') :
    Inside σ (own ⊔ own') (c + c') U W :=
  let ⟨L, hL, sub⟩ := h
  let ⟨L', hL', sub'⟩ := h'
  ⟨_, hL.union hL' apart, by rw [System.meet_union]; grind⟩

end Inside

namespace Fall
variable {σ : System Nd C X} (F : Fall σ)

/-- The five sources of stage `b`: four region codes (`some r`) and a bipartition (`none`). -/
def src : ℕ × Option (Fin 4) → C.Region ⊕ C.Plain ⊕ C.Part
  | (b, some r) => .inl (F.code b r)
  | (b, none) => .inr (.inl (F.half b))

/-- The pool of the literals whose source is one of those listed in `S`. -/
def Own (S : Set (ℕ × Option (Fin 4))) (l : Lit Nd C) : Prop := ∃ i ∈ S, source l = some (F.src i)

/-- The pool of the stages below `b`. -/
abbrev OwnBelow (b : ℕ) : Lit Nd C → Prop := F.Own {i | i.1 < b}

/-- The sources of the stages below `b` are pairwise different. -/
def Distinct (b : ℕ) : Prop := Set.InjOn F.src {i | i.1 < b}

/-- The literal of a source with the sign `s`. For a region code, it is the literal of the chunk `a` in the fixed
region. -/
def lit : ℕ × Option (Fin 4) → Bool → C.Chunk → Lit Nd C
  | (b, some r), s, a => .reg s (F.code b r) F.area₀ a
  | (b, none), s, _ => .plain s (F.half b)

/-- The pool of the literals `lit` of the sources in `S` that follow the sign pattern `sg`. -/
def Signed (sg : ℕ × Option (Fin 4) → Bool) (S : Set (ℕ × Option (Fin 4))) (l : Lit Nd C) : Prop :=
  ∃ i ∈ S, ∃ a, l = F.lit i (sg i) a

open Classical in
/-- A label that chooses the fixed region in every region code and has the sign pattern `sg` at the stages below `b`. -/
noncomputable def label (b : ℕ) (sg : ℕ × Option (Fin 4) → Bool) : C.Label where
  area _ := F.area₀
  half c _ _ := ∃ i, i.1 < b ∧ F.src i = .inl c ∧ sg i
  plain y := ∃ i, i.1 < b ∧ F.src i = .inr (.inl y) ∧ sg i
  cell _ := none

/-- The literals of the stages below `b` that are satisfied by the label with the pattern `sg`. -/
abbrev Held (b : ℕ) (sg : ℕ × Option (Fin 4) → Bool) : Lit Nd C → Prop :=
  F.OwnBelow b ⊓ fun l => l.Holds (F.label b sg)

/-- The right pattern of Definition 20.25, which serves for cofactors and right factors at every stage. -/
def rightSign (i : ℕ × Option (Fin 4)) : Bool := i.2 = some 0 ∨ i.2 = some 3

/-- The left pattern of Definition 20.25, which serves for the posts and left factors with the mark or kind `κ`. It
differs from the right pattern only at the stage of `κ`. -/
def leftSign (κ : ℕ × Option (Fin 3 × Bool)) (i : ℕ × Option (Fin 4)) : Bool :=
  if i.1 = κ.1 then i.2.elim (κ.2.any (·.1 = 2)) fun r => if r = 0 then κ.2.any (·.2) else r ≠ 3 else rightSign i

variable {F} {sg sg' : ℕ × Option (Fin 4) → Bool} {S S' : Set (ℕ × Option (Fin 4))} {b : ℕ}

theorem Own.mono (h : S ⊆ S') : F.Own S ≤ F.Own S' := fun _ ⟨i, hi, e⟩ => ⟨i, h hi, e⟩

theorem Distinct.mono {b' : ℕ} (h : F.Distinct b) (hb : b' ≤ b) : F.Distinct b' :=
  Set.InjOn.mono (fun _ hi => lt_of_lt_of_le hi hb) h

/-- Disjoint sets of sources have pools that do not conflict. -/
theorem Distinct.apart (h : F.Distinct b) (hS : S ⊆ {i | i.1 < b}) (hS' : S' ⊆ {i | i.1 < b}) (dis : Disjoint S S') :
    Apart (F.Own S) (F.Own S') :=
  apart_of_source fun _ _ ⟨_, hi, e⟩ ⟨_, hi', e'⟩ eq =>
    Set.disjoint_left.1 dis hi (h (hS hi) (hS' hi') (Option.some.inj (e.symm.trans (eq.trans e'))) ▸ hi')

theorem source_lit (i s a) : source (F.lit i s a) = some (F.src i) := by obtain ⟨_, _ | _⟩ := i <;> rfl

/-- The literals with a given pattern belong to the pool of their sources. -/
theorem signed_le_own : F.Signed sg S ≤ F.Own S := fun _ ⟨i, hi, _, e⟩ => ⟨i, hi, e ▸ source_lit ..⟩

/-- The pool of a pattern grows with the set of sources, and depends only on the signs at these sources. -/
theorem Signed.mono (h : S ⊆ S') (e : ∀ i ∈ S, sg i = sg' i) : F.Signed sg S ≤ F.Signed sg' S' :=
  fun _ ⟨i, hi, a, el⟩ => ⟨i, h hi, a, e i hi ▸ el⟩

/-- If the sources are distinct, then one label satisfies all the literals with a given sign pattern. -/
theorem Distinct.signed_le_held (h : F.Distinct b) : F.Signed sg {i | i.1 < b} ≤ F.Held b sg := by
  classical
  refine le_inf signed_le_own ?_
  rintro _ ⟨i, hi, a, rfl⟩
  have key : (∃ i', i'.1 < b ∧ F.src i' = F.src i ∧ sg i') ↔ sg i :=
    ⟨fun ⟨_, hi', e, s⟩ => h hi' hi e ▸ s, fun s => ⟨i, hi, rfl, s⟩⟩
  obtain ⟨_, _ | _⟩ := i
  · exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans key)
  · exact ⟨rfl, Bool.eq_iff_iff.2 (decide_eq_true_iff.trans key)⟩

end Fall

end Pke.IndependentFactors
