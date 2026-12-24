import ShiftConjugacy.Definitions
/-!
# First facts on shifts

Conjugacy is an equivalence relation. An edge shift uses finitely many edges, and its points can be spliced, extended
and shifted.
-/
namespace ShiftConjugacy
open SymbolicDynamics.FullShift (shift)
variable {α β γ ι κ : Type} {X : Set (ℤ → α)} {Y : Set (ℤ → β)} {Z : Set (ℤ → γ)}

/-! ## Conjugacies -/

/-- A map that renames the symbols is a sliding block code. -/
theorem IsBlockCode.of_symbols {h : X → Y} (rule : ∀ (x y : X) i j, x.1 i = y.1 j → (h x).1 i = (h y).1 j) :
    IsBlockCode h :=
  ⟨0, fun x y i j same => rule x y i j (by simpa using same 0 (by simp))⟩

theorem IsBlockCode.id : IsBlockCode (id : X → X) := .of_symbols fun _ _ _ _ h => h

theorem IsBlockCode.comp {g : Y → Z} {h : X → Y} (hg : IsBlockCode g) (hh : IsBlockCode h) : IsBlockCode (g ∘ h) := by
  obtain ⟨v, hg⟩ := hg
  obtain ⟨w, hh⟩ := hh
  refine ⟨v + w, fun x y i j e => hg _ _ _ _ fun d hd => hh _ _ _ _ fun d' hd' => ?_⟩
  rw [add_assoc, add_assoc]
  exact e _ ((abs_add_le ..).trans (add_le_add hd hd'))

theorem IsConjugacy.refl : IsConjugacy (Equiv.refl X) := ⟨.id, .id⟩

theorem IsConjugacy.symm {h : X ≃ Y} (c : IsConjugacy h) : IsConjugacy h.symm := ⟨c.2, c.1⟩

theorem IsConjugacy.trans {h : X ≃ Y} {g : Y ≃ Z} (c : IsConjugacy h) (c' : IsConjugacy g) : IsConjugacy (h.trans g) :=
  ⟨c'.1.comp c.1, c.2.comp c'.2⟩

theorem Conjugate.refl (X : Set (ℤ → α)) : Conjugate X X := ⟨_, .refl⟩

theorem Conjugate.symm : Conjugate X Y → Conjugate Y X := fun ⟨_, c⟩ => ⟨_, c.symm⟩

theorem Conjugate.trans : Conjugate X Y → Conjugate Y Z → Conjugate X Z := fun ⟨_, c⟩ ⟨_, c'⟩ => ⟨_, c.trans c'⟩

/-! ## Edges -/

/-- The edges that a rectangular matrix counts, as a finite type. The edge `e` leads from `e.1` to `e.2.1`. -/
abbrev Arc (R : Matrix ι κ ℕ) := Σ i j, Fin (R i j)

instance [Fintype ι] [Fintype κ] (R : Matrix ι κ ℕ) : Fintype (Arc R) :=
  (fun R : ι → κ → ℕ => (inferInstance : Fintype (Σ i j, Fin (R i j)))) R

/-- A sum over the edges that leave `i`. -/
theorem sum_arcs [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Type} [AddCommMonoid M] (R : Matrix ι κ ℕ) (i : ι)
    (F : κ → M) : ∑ e : Arc R, (if e.1 = i then F e.2.1 else 0) = ∑ j, R i j • F j :=
  have (R : ι → κ → ℕ) : ∑ e : Σ i j, Fin (R i j), (if e.1 = i then F e.2.1 else 0) = ∑ j, R i j • F j := by
    simp [Fintype.sum_sigma]
  this R

variable {A : Matrix ι ι ℕ}

def Arc.toEdge (a : Arc A) : Edge ι := ⟨a.1, a.2.1, a.2.2⟩

theorem Arc.toEdge_injective : Function.Injective (Arc.toEdge (A := A)) := by
  rintro ⟨i, j, n, hn⟩ ⟨i', j', n', hn'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := Edge.mk.inj h
  rfl

/-- The edge of a point at time `i`. -/
def arcAt (x : edgeShift A) (i : ℤ) : Arc A := ⟨(x.1 i).src, (x.1 i).tgt, (x.1 i).num, (x.2 i).1⟩

theorem arcAt_eq_iff {x y : edgeShift A} {i j : ℤ} : arcAt x i = arcAt y j ↔ x.1 i = y.1 j :=
  Arc.toEdge_injective.eq_iff.symm

/-- The point that follows a bi-infinite path. -/
def ofArcs (p : ℤ → Arc A) (path : ∀ i, (p i).2.1 = (p (i + 1)).1) : edgeShift A :=
  ⟨fun i => (p i).toEdge, fun i => ⟨(p i).2.2.2, path i⟩⟩

@[simp] theorem arcAt_ofArcs (p : ℤ → Arc A) (path) : arcAt (ofArcs p path) = p := rfl

theorem src_eq_tgt (x : edgeShift A) (i : ℤ) : (x.1 i).src = (x.1 (i - 1)).tgt := by
  rw [(x.2 _).2, sub_add_cancel]

/-! ## Making points -/

theorem shift_mem {x : ℤ → Edge ι} (h : x ∈ edgeShift A) (a : ℤ) : shift a x ∈ edgeShift A :=
  fun i => by simpa only [shift, add_assoc] using h (a + i)

/-- Two paths that meet at a vertex can be spliced there. -/
theorem exists_splice (x y : edgeShift A) {i j : ℤ} (meet : (x.1 i).tgt = (y.1 j).src) :
    ∃ z : edgeShift A, (∀ k ≤ i, z.1 k = x.1 k) ∧ z.1 (i + 1) = y.1 j := by
  refine ⟨ofArcs (fun k => if k ≤ i then arcAt x k else arcAt y (k - (i + 1) + j)) fun k => ?_, fun k hk => ?_, ?_⟩
  · obtain lt | rfl | gt := lt_trichotomy k i
    · rw [ite_eq_left lt.le, ite_eq_left (by omega)]; exact (x.2 k).2
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega), sub_self, zero_add]; exact meet
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), show k + 1 - (i + 1) + j = k - (i + 1) + j + 1 by ring]; exact (y.2 _).2
  · rw [← arcAt_eq_iff, arcAt_ofArcs]; simp [hk]
  · rw [← arcAt_eq_iff, arcAt_ofArcs]; simp

/-- A walk that can always be continued can be continued forever. -/
theorem exists_walk {P : α → Prop} {r : α → α → Prop} (step : ∀ a, P a → ∃ b, r a b ∧ P b) {a : α} (ha : P a) :
    ∃ p : ℕ → α, p 0 = a ∧ ∀ n, r (p n) (p (n + 1)) := by
  choose f hr hP using step
  let next (a : Subtype P) : Subtype P := ⟨f a a.2, hP a a.2⟩
  exact ⟨fun n => (next^[n] ⟨a, ha⟩).1, rfl, fun n => by simp only [Function.iterate_succ_apply']; exact hr ..⟩

/-- A path up to time `s` extends to a point if it ends in a set of vertices that it need never leave. -/
theorem exists_extension {P : ι → Prop} (step : ∀ v, P v → ∃ w, A v w ≠ 0 ∧ P w) (p : ℤ → Arc A) (s : ℤ)
    (path : ∀ i < s, (p i).2.1 = (p (i + 1)).1) (last : P (p s).2.1) :
    ∃ x : edgeShift A, ∀ i ≤ s, arcAt x i = p i := by
  obtain ⟨q, first, hq⟩ := exists_walk (P := fun e : Arc A => P e.2.1) (r := fun e e' => e.2.1 = e'.1)
    (fun e he => let ⟨w, edge, hw⟩ := step _ he; ⟨⟨_, w, 0, Nat.pos_of_ne_zero edge⟩, rfl, hw⟩) last
  refine ⟨ofArcs (fun i => if i ≤ s then p i else q (i - s).toNat) fun i => ?_, fun i hi => ite_eq_left hi⟩
  obtain lt | rfl | gt := lt_trichotomy i s
  · rw [ite_eq_left lt.le, ite_eq_left (by omega)]; exact path i lt
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ← first, show (i + 1 - i).toNat = 0 + 1 by omega]; exact hq 0
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show (i + 1 - s).toNat = (i - s).toNat + 1 by omega]; exact hq _

/-- The power σ^a of the shift map. -/
def shiftBy (A : Matrix ι ι ℕ) (a : ℤ) : edgeShift A ≃ edgeShift A where
  toFun x := ⟨shift a x.1, shift_mem x.2 a⟩
  invFun x := ⟨shift (-a) x.1, shift_mem x.2 (-a)⟩
  left_inv x := by ext : 2; simp
  right_inv x := by ext : 2; simp

@[simp] theorem shiftBy_apply (a : ℤ) (x : edgeShift A) (i : ℤ) : (shiftBy A a x).1 i = x.1 (a + i) := rfl

theorem isConjugacy_shiftBy (A : Matrix ι ι ℕ) (a : ℤ) : IsConjugacy (shiftBy A a) :=
  have code (a : ℤ) : IsBlockCode (shiftBy A a) :=
    ⟨a.natAbs, fun _ _ _ _ h => by simpa [add_comm] using h a (by simp)⟩
  ⟨code a, code (-a)⟩

end ShiftConjugacy
