import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.ForestOfGenerators
import ThreeXors.ThinTables.Tables.RestrictionToPublicSet

/-! # Antichains and expansion

Lemmas 23.7 and 23.11. Opening a vertex through `d` depths writes it as a polynomial in its descendants
(`Forest.expand`). The multidegrees of this polynomial are nonempty antichains of at most 2^d classes. So a polynomial
whose multidegrees are antichains keeps that property when its symbols are expanded (`Forest.expandAll_mem`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

section Classes
variable {Rc Ty : Type} {s t : Multiset (NodeClass Rc Ty)} {c c' : NodeClass Rc Ty}

/-- Two classes are comparable: they are equal, or one lies below the other. -/
def NodeClass.Related (c c' : NodeClass Rc Ty) : Prop := c.1 = c'.1 ∧ (c.2 <+: c'.2 ∨ c'.2 <+: c.2)

/-- The class of the children that have the role `ρ`. -/
def NodeClass.child (c : NodeClass Rc Ty) (ρ : Role Ty) : NodeClass Rc Ty := (c.1, c.2 ++ [ρ])

/-- The class `c'` is `d` steps below `c`. -/
def NodeClass.Below (c : NodeClass Rc Ty) (d : ℕ) (c' : NodeClass Rc Ty) : Prop :=
  c'.1 = c.1 ∧ c.2 <+: c'.2 ∧ c'.2.length = c.2.length + d

/-- The multidegrees of the opened form of a vertex of class `c`: one for the first summand, and one for the product of
each type. -/
def NodeClass.opened (c : NodeClass Rc Ty) : Set (Multiset (NodeClass Rc Ty)) :=
  {t | t = {c.child none} ∨ ∃ ty, t = {c.child (some (ty, 0)), c.child (some (ty, 1))}}

theorem NodeClass.Related.symm (h : c.Related c') : c'.Related c := ⟨h.1.symm, h.2.symm⟩

/-- Children of one class with different roles are incomparable (Lemma 23.7(a)). -/
theorem NodeClass.child_related_child {ρ ρ' : Role Ty} : (c.child ρ).Related (c.child ρ') ↔ ρ = ρ' := by
  simp [Related, child, eq_comm]

/-- A list is an antichain if its entries are pairwise incomparable. -/
theorem antichain_coe {l : List (NodeClass Rc Ty)} :
    Antichain (l : Multiset (NodeClass Rc Ty)) ↔ l.Pairwise (¬·.Related ·) :=
  have : Std.Symm fun c c' : NodeClass Rc Ty => ¬c.Related c' := ⟨fun _ _ h h' => h h'.symm⟩
  Multiset.pairwise_coe_iff_pairwise (r := fun c c' : NodeClass Rc Ty => ¬c.Related c')

@[simp] theorem antichain_zero : Antichain (0 : Multiset (NodeClass Rc Ty)) :=
  Multiset.pairwise_zero _

@[simp] theorem antichain_singleton (c : NodeClass Rc Ty) : Antichain {c} :=
  ⟨[c], rfl, List.pairwise_singleton ..⟩

/-- A sum is an antichain if both parts are, and no class of one is comparable with a class of the other. -/
theorem antichain_add : Antichain (s + t) ↔ Antichain s ∧ Antichain t ∧ ∀ c ∈ s, ∀ c' ∈ t, ¬c.Related c' := by
  induction s, t using Quotient.inductionOn₂
  simp [antichain_coe, List.pairwise_append]

/-- A class can be added to an antichain if it is comparable with none of its members. -/
theorem antichain_cons : Antichain (c ::ₘ t) ↔ Antichain t ∧ ∀ c' ∈ t, ¬c.Related c' := by
  simp [← Multiset.singleton_add, antichain_add]

/-- **Lemma 23.7(a).** A multidegree of an opened form is a nonempty antichain of at most two children. -/
theorem NodeClass.of_mem_opened (h : t ∈ c.opened) :
    t ≠ 0 ∧ Antichain t ∧ t.card ≤ 2 ∧ ∀ c' ∈ t, ∃ ρ, c' = c.child ρ := by
  obtain rfl | ⟨ty, rfl⟩ := h <;> simp [antichain_cons, child_related_child]

/-- **Lemma 23.7(b).** If descendants of two classes are comparable, then so are the classes. -/
theorem NodeClass.Related.of_below {c₁ c₁' : NodeClass Rc Ty} {d d' : ℕ} (h : c₁.Related c₁') (b : c.Below d c₁)
    (b' : c'.Below d' c₁') : c.Related c' :=
  ⟨b.1.symm.trans (h.1.trans b'.1), h.2.elim (fun e => List.prefix_or_prefix_of_prefix (b.2.1.trans e) b'.2.1)
    fun e => List.prefix_or_prefix_of_prefix b.2.1 (b'.2.1.trans e)⟩

/-- What is `d` steps below a child is `d + 1` steps below its parent. -/
theorem NodeClass.Below.of_child {ρ : Role Ty} {d : ℕ} (h : (c.child ρ).Below d c') : c.Below (d + 1) c' :=
  ⟨h.1, (List.prefix_append ..).trans h.2.1, by simp [h.2.2, child, add_assoc, add_comm]⟩

open Pointwise in
/-- **Lemma 23.7(c).** Replace each class of an antichain by a nonempty antichain of at most 2^e of its descendants. The
result is an antichain, at least as large and at most 2^e times as large. -/
theorem Antichain.sum_below {d : NodeClass Rc Ty → ℕ} {e : ℕ} (anti : Antichain t) (hd : ∀ c ∈ t, d c ≤ e)
    (h : s ∈ (t.map fun c => {u | u ≠ 0 ∧ Antichain u ∧ u.card ≤ 2 ^ d c ∧ ∀ c' ∈ u, c.Below (d c) c'}).sum) :
    Antichain s ∧ t.card ≤ s.card ∧ s.card ≤ 2 ^ e * t.card ∧ ∀ c' ∈ s, ∃ c ∈ t, c.Below (d c) c' := by
  induction t using Multiset.induction_on generalizing s with
  | empty => simp_all [Set.mem_zero]
  | cons c t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    rw [Multiset.forall_mem_cons] at hd
    obtain ⟨u, ⟨ne, au, card, below⟩, s, hs, rfl⟩ := h
    obtain ⟨ant, apart⟩ := antichain_cons.1 anti
    obtain ⟨as, lo, hi, below'⟩ := ih ant hd.2 hs
    have := Multiset.card_pos.2 ne
    have := Nat.pow_le_pow_right two_pos hd.1
    simp only [Multiset.card_add, Multiset.card_cons, mul_add, Multiset.mem_add, Multiset.mem_cons]
    refine ⟨antichain_add.2 ⟨au, as, fun a ha b hb r => ?_⟩, by omega, by omega, fun a ha => by grind⟩
    obtain ⟨c', hc', b'⟩ := below' b hb
    exact apart c' hc' (r.of_below (below a ha) b')

end Classes

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}

namespace Forest
variable {L : CutLaw σ Src Ty Cmp} {Rt Rc : Type} (F : Forest L Rt Rc) [Fintype Ty] [Fintype Cmp]

omit [Fintype Ty] in
/-- A role sum has the window of its vertex, and a single child class as its multidegree. -/
theorem word_mem (ν : F.Node) (ρ : Role Ty) :
    F.word ν ρ ∈ F.symbols.Mon (F.win ν) .univ {{(F.cl ν).child ρ}} :=
  sum_mem fun w _ => Symbols.Mon_mono (by simp [symbols, win_child]) (by grind)
    (by simp [symbols, cl_child, NodeClass.child]) (Symbols.X_mem_Mon (S := F.symbols) (F.child ν (ρ, w)))

/-- The opened form has the window of its vertex, and constant coefficients (Lemma 23.8(c)). -/
theorem opened_mem (ν : F.Node) : F.opened ν ∈ F.symbols.Mon (F.win ν) .univ (F.cl ν).opened :=
  add_mem (Symbols.Mon_mono subset_rfl subset_rfl (fun _ => .inl) (F.word_mem ν none)) <| sum_mem fun ty _ =>
    Symbols.Mon_mono (by simp) (by simp) (by simpa using .inr ⟨ty, rfl⟩)
      (Symbols.mul_mem_Mon (F.word_mem ν _) (F.word_mem ν _))

/-- The opened form reads only the children of its vertex (Lemma 23.8(c)). -/
theorem opened_mem_supported (ν : F.Node) : F.opened ν ∈ supported (Table X) (Set.range (F.child ν)) :=
  have word (ρ) : F.word ν ρ ∈ supported (Table X) (Set.range (F.child ν)) :=
    sum_mem fun _ _ => X_mem_supported.2 ⟨_, rfl⟩
  add_mem (word _) (sum_mem fun _ _ => mul_mem (word _) (word _))

/-- The relation of the vertex holds under `φ`, which gives the vertex and its opened form the same value. -/
def OpensAt (φ : Poly X F.Node →+* F2) (ν : F.Node) : Prop := φ (MvPolynomial.X ν) = φ (F.opened ν)

variable {F} in
/-- A relation that holds for the tables holds at every point. -/
theorem Opens.opensAt {val : F.Node → Table X} {ν : F.Node} (h : F.Opens val ν) (x : X → F2) :
    F.OpensAt (evalAt val x) ν := by
  rw [OpensAt, evalAt_apply, evalAt_apply, eval_X, ← h]

/-- The expansion of a vertex as a polynomial in its descendants `d` steps below. -/
noncomputable def expand (ν : F.Node) (d : ℕ) : Poly X F.Node :=
  Quadratic.tower Prod.fst d fun α => MvPolynomial.X (ν.1, ν.2 ++ List.ofFn α)

theorem expand_zero (ν : F.Node) : F.expand ν 0 = MvPolynomial.X ν := by
  simp [expand, Quadratic.tower]

/-- To expand a vertex, open it once and expand its children. -/
theorem expand_succ (ν : F.Node) (d : ℕ) : F.expand ν (d + 1) = aeval (F.expand · d) (F.opened ν) := by
  rw [opened_eq_value, ← AlgHom.coe_toRingHom, Quadratic.map_value]
  simp [expand, Quadratic.tower, child]

/-- **Lemma 23.11(a).** An expansion has the window of its vertex, and its multidegrees are nonempty antichains of at
most 2^d classes, each `d` steps below that of the vertex. -/
theorem expand_mem (ν : F.Node) (d : ℕ) : F.expand ν d ∈ F.symbols.Mon (F.win ν) .univ
    {t | t ≠ 0 ∧ Antichain t ∧ t.card ≤ 2 ^ d ∧ ∀ c ∈ t, (F.cl ν).Below d c} := by
  induction d generalizing ν with
  | zero =>
    rw [expand_zero]
    exact Symbols.Mon_mono subset_rfl subset_rfl (by rintro _ rfl; simp [-Prod.forall, symbols, NodeClass.Below])
      (Symbols.X_mem_Mon (S := F.symbols) ν)
  | succ d ih =>
    -- Substitute the expansions of the children into the opened form (Lemma 23.2(f)).
    rw [expand_succ]
    refine Symbols.Mon_mono subset_rfl subset_rfl (Set.iUnion₂_subset fun t ht s hs => ?_) (Symbols.aeval_mem_Mon
      (U := fun c => {t | t ≠ 0 ∧ Antichain t ∧ t.card ≤ 2 ^ d ∧ ∀ c' ∈ t, c.Below d c'}) ih (F.opened_mem ν))
    -- Its multidegrees are antichains of at most two children, so Lemma 23.7(c) applies.
    obtain ⟨ne, anti, card, child⟩ := NodeClass.of_mem_opened ht
    obtain ⟨anti, lo, hi, below⟩ := anti.sum_below (d := fun _ => d) (fun _ _ => le_rfl) hs
    refine ⟨Multiset.card_pos.1 ((Multiset.card_pos.2 ne).trans_le lo), anti,
      hi.trans (Nat.mul_le_mul_left _ card), fun c' hc' => ?_⟩
    obtain ⟨c, hc, b⟩ := below c' hc'
    obtain ⟨ρ, rfl⟩ := child c hc
    exact b.of_child

/-- An expansion reads only vertices that are `d` steps below. -/
theorem expand_mem_supported (ν : F.Node) (d : ℕ) :
    F.expand ν d ∈ supported (Table X) {ν' | ν'.1 = ν.1 ∧ ν.2 <+: ν'.2 ∧ ν'.2.length = ν.2.length + d} := by
  let A := supported (Table X) {ν' : F.Node | ν'.1 = ν.1 ∧ ν.2 <+: ν'.2 ∧ ν'.2.length = ν.2.length + d}
  have := Quadratic.map_tower (R := A) Prod.fst A.val.toRingHom d fun α =>
    ⟨MvPolynomial.X (ν.1, ν.2 ++ List.ofFn α), X_mem_supported.2 (by simp)⟩
  exact this.subst (motive := (· ∈ A)) (Subtype.property _)

/-- An expansion has the value of its vertex, if the relations hold at all the vertices that were opened. -/
theorem eval_expand {val : F.Node → Table X} {ν : F.Node} {d : ℕ}
    (h : ∀ β : List (Role Ty × Cmp), β.length < d → F.Opens val (ν.1, ν.2 ++ β)) :
    eval val (F.expand ν d) = val ν := by
  induction d generalizing ν with
  | zero => rw [expand_zero, eval_X]
  | succ d ih =>
    have root : val ν = eval val (F.opened ν) := by simpa [Opens] using h [] d.succ_pos
    have below (c) : eval val (F.expand (F.child ν c) d) = val (F.child ν c) :=
      ih fun β hβ => by simpa [child] using h (c :: β) (Nat.succ_lt_succ hβ)
    rw [root, expand_succ, opened_eq_value, ← AlgHom.coe_toRingHom]
    simp [Quadratic.map_value, below]

/-- Expands every symbol of a polynomial, by `d c` steps if it has the class `c`. -/
noncomputable def expandAll (d : NodeClass Rc Ty → ℕ) : Poly X F.Node →ₐ[Table X] Poly X F.Node :=
  bind₁ fun ν => F.expand ν (d (F.cl ν))

/-- **Lemma 23.11(b).** Expanding by at most `e` steps keeps the windows, takes antichains to antichains, and multiplies
degrees by at most 2^e. -/
theorem expandAll_mem {d : NodeClass Rc Ty → ℕ} {e : ℕ} {W G : Finset X} {T : Set (Multiset (NodeClass Rc Ty))}
    (anti : ∀ t ∈ T, Antichain t) (hd : ∀ t ∈ T, ∀ c ∈ t, d c ≤ e) {f : Poly X F.Node}
    (hf : f ∈ F.symbols.Mon W G T) : F.expandAll d f ∈ F.symbols.Mon W G
      {t' | Antichain t' ∧ ∃ t ∈ T, t.card ≤ t'.card ∧ t'.card ≤ 2 ^ e * t.card ∧
        ∀ c' ∈ t', ∃ c ∈ t, c.Below (d c) c'} := by
  refine Symbols.Mon_mono subset_rfl subset_rfl (Set.iUnion₂_subset fun t ht s hs => ?_) (Symbols.aeval_mem_Mon
    (U := fun c => {t | t ≠ 0 ∧ Antichain t ∧ t.card ≤ 2 ^ d c ∧ ∀ c' ∈ t, c.Below (d c) c'})
    (fun ν => F.expand_mem ν _) hf)
  exact ((anti t ht).sum_below (hd t ht) hs).imp_right (⟨t, ht, ·⟩)

/-- **Lemma 23.11(c).** Expanding does not change the value, if the relations hold at all the vertices that were
opened. -/
theorem eval_expandAll {val : F.Node → Table X} {d : NodeClass Rc Ty → ℕ} {A : Set F.Node} {f : Poly X F.Node}
    (hf : f ∈ supported (Table X) A)
    (h : ∀ ν ∈ A, ∀ β : List (Role Ty × Cmp), β.length < d (F.cl ν) → F.Opens val (ν.1, ν.2 ++ β)) :
    eval val (F.expandAll d f) = eval val f :=
  hom_congr_vars (f₁ := (eval val).comp (F.expandAll d).toRingHom) (by ext; simp [expandAll])
    (fun ν hν _ => by simpa [expandAll] using F.eval_expand (h ν (mem_supported.1 hf hν))) rfl

end Forest

end Pke.IndependentFactors
