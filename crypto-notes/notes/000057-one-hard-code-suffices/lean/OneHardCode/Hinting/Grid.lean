import OneHardCode.Hinting.Tables

/-!
# Reading a long sum from a few messages (Section 13.8)

A *grid* `z` is a list of `k` codewords, its rows, and it has one column for each index `j`. A *family* has `k` messages for every
row and every codeword that could stand there. Each message is a polynomial in the columns. The family's value at `z` is the sum
of the `k²` messages that `z` selects, evaluated at `z`.

Fix a grid `X`, and bits `β j`. The point of this file is that `∑ β j`, over the columns in which `z` agrees with `X`, times any
polynomial that vanishes at `X`, is the value of a family in which *each message depends on one bit*. The reason is that a row of
`z` either equals the row of `X` or agrees with it in few places.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

/-- A code whose words agree in at most `k` places. -/
structure RowCode (Row J : Type) [Fintype J] [DecidableEq J] (k : ℕ) where
  word : Row → J → J
  injective : Function.Injective word
  far : ∀ f g, f ≠ g → (Finset.univ.filter fun j => word f j = word g j).card ≤ k

/-- The places of a family: a row, one of `k` slots, and a codeword. -/
abbrev Place (Row : Type) (k : ℕ) : Type := (Fin k × Fin k) × Row

variable {Row J M V : Type} [AddCommGroup Row] [Module F2 Row] [Fintype Row] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module F2 V] [AddCommGroup M] [Module F2 M] {k d n : ℕ}

/-- The entries that a grid selects. -/
def selected {M : Type} (a : Place Row k → M) (z : Fin k → Row) (n : Fin k × Fin k) : M := a (n, z n.1)

/-- A family in which each message depends on one of the bits. -/
def pick (β : J → F2) (t : Place Row k → J × M × M) (p : Place Row k) : M := (t p).2.1 + β (t p).1 • (t p).2.2

theorem ands_selected [Finite M] (small : card Row ≤ n) :
    Ands (fun p : (Place Row k → M) × (Fin k → Row) => selected p.1 p.2) (k * k * (n * n * (dim M + 1))) :=
  (Ands.pi fun s : Fin k × Fin k => (ands_lookup small).pre
    fun p : (Place Row k → M) × (Fin k → Row) => (fun f => p.1 (s, f), p.2 s.1)).mono (by simp)

theorem Deg.additive {X G : Type} {v : X → G → F2} {F : X → V} (h : Deg v d F) (φ : V → M)
    (adds : ∀ x y, φ (x + y) = φ x + φ y := by intros; rfl) : Deg v d fun x => φ (F x) := by
  induction h with
  | const c => exact .const _
  | add _ _ ih ih' => exact (ih.add ih').congr fun _ => adds ..
  | step i _ ih => exact (ih.step i).congr fun _ => ZMod.map_smul (AddMonoidHom.mk' φ adds) ..

/-- The quantities that the messages are polynomials in: the indicators of the values of a column, and the bits of the grid. -/
abbrev Quantity (Row J : Type) [AddCommGroup Row] [Module F2 Row] (k : ℕ) : Type := (J × (Fin k → J)) ⊕ Fin (dim (Fin k → Row))

/-- The coefficients of such a polynomial. -/
abbrev Message (Row J V : Type) [AddCommGroup Row] [Module F2 Row] (k d : ℕ) : Type := (Fin d → Option (Quantity Row J k)) → V

namespace RowCode
variable (code : RowCode Row J k)

/-- The column `j` of a grid. -/
def column (z : Fin k → Row) (j : J) (i : Fin k) : J := code.word (z i) j

/-- The values of the quantities at a grid. -/
def quantities (z : Fin k → Row) : Quantity Row J k → F2 :=
  Sum.elim (fun p => if code.column z p.1 = p.2 then 1 else 0) (coords _ z)

/-- The sum of the selected messages, evaluated at the grid. -/
def read (p : (Fin k × Fin k → Message Row J V k d) × (Fin k → Row)) : V :=
  ∑ s, codeword (p.1 s) (monomials d (code.quantities p.2))

/-- The value of a family, as a function of the grid. -/
def value : (Place Row k → Message Row J V k d) →+ ((Fin k → Row) → V) :=
  .mk' (fun a z => code.read (selected a z, z)) fun _ _ => funext fun _ => by
    simp only [read, selected, Pi.add_apply, codeword_add_left, Finset.sum_add_distrib]

theorem value_apply (a : Place Row k → Message Row J V k d) (z : Fin k → Row) :
    code.value a z = ∑ s, codeword (a (s, z s.1)) (monomials d (code.quantities z)) := rfl

theorem deg_column (j : J) (F : (Fin k → J) → V) : Deg code.quantities 1 fun z => F (code.column z j) :=
  (Deg.sum Finset.univ fun col => (Deg.const (d := 0) (F col)).step (Sum.inl (j, col))).congr fun z => by simp [quantities]

theorem deg_affine {F : (Fin k → Row) → V} (h : Affine F) : Deg code.quantities 1 F :=
  .of_affine (bits := fun z => coords _ z)
    (AffineIn.map (((AffineIn.refl _).additive (coords _).symm (map_add _)).congr (by simp)) h) fun i => .var (Sum.inr i)

theorem deg_valueAt {t : (Fin k → Row) → AffineTable (Fin k → Row) V} (h : Deg code.quantities d t) :
    Deg code.quantities (d + 1) fun z => valueAt (t z) z :=
  (((h.additive Prod.fst).mono d.le_succ).add (Deg.sum Finset.univ fun i => (h.additive (·.2 i)).step (Sum.inr i)) :)

/-- Every polynomial is the value of a family. -/
theorem exists_family (pos : 0 < k) {F : (Fin k → Row) → V} (h : Deg code.quantities d F) :
    ∃ a : Place Row k → Message Row J V k d, code.value a = F := by
  obtain ⟨a, eq⟩ := h.exists_coefficients
  refine ⟨fun p => if p.1 = (⟨0, pos⟩, ⟨0, pos⟩) then a else 0, funext fun z => ?_⟩
  rw [value_apply, Finset.sum_eq_single (⟨0, pos⟩, ⟨0, pos⟩) (fun s _ ne => by simp only [ite_eq_right ne, codeword_zero_left])
    (by simp), eq, ite_eq_left rfl]

/-- A polynomial that vanishes at `X` is a sum of polynomials, of which the `i`-th vanishes whenever row `i` is that of `X`.
Replace the rows of `z` by those of `X`, one at a time. -/
theorem telescope (X : Fin k → Row) {F : (Fin k → Row) → V} (h : Deg code.quantities d F) (vanishes : F X = 0) :
    ∃ part : Fin k → (Fin k → Row) → V, (∀ i, Deg code.quantities d (part i)) ∧ (∀ i z, z i = X i → part i z = 0) ∧
      ∀ z, ∑ i, part i z = F z := by
  let upTo (n : ℕ) (z : Fin k → Row) (r : Fin k) : Row := if r < n then z r else X r
  have deg (n) : Deg code.quantities d fun z => F (upTo n z) := h.comp _ fun
    | .inl p => (code.deg_column p.1 fun col =>
        if (fun r : Fin k => if r < n then col r else code.column X p.1 r) = p.2 then (1 : F2) else 0).congr
      fun z => congrArg (fun col => if col = p.2 then (1 : F2) else 0) (funext fun r => apply_ite (code.word · p.1) ..)
    | .inr i => code.deg_affine (F := fun z => coords _ (fun r : Fin k => if r < n then z r else X r) i) (by affine)
  refine ⟨fun i z => F (upTo (i + 1) z) - F (upTo i z),
    fun i => ((deg _).add ((deg i).additive Neg.neg neg_add)).congr fun _ => sub_eq_add_neg _ _,
    fun i z same => sub_eq_zero.2 (congrArg F (funext fun r => ?_)), fun z => ?_⟩
  · by_cases e : r = i
    · simp [upTo, e, same]
    · have := Fin.val_ne_of_ne e
      exact if_congr (by omega) rfl rfl
  · rw [Fin.sum_univ_eq_sum_range fun i => F (upTo (i + 1) z) - F (upTo i z), Finset.sum_range_sub fun i => F (upTo i z)]
    simp [upTo, vanishes]

/-- The sum of the bits of those columns in which `z` agrees with `X`. -/
def agreement (X : Fin k → Row) (β : J → F2) (z : Fin k → Row) : F2 := ∑ j, β j * code.quantities z (.inl (j, code.column X j))

/-- **Each message depends on one bit (Lemma 13.12).** Split `F 0 + F 1` by rows. For a codeword in row `i`, only the at most `k`
columns in which it agrees with `X i` contribute, and each of them gets one slot. -/
theorem exists_pick [Nonempty J] (pos : 0 < k) (X : Fin k → Row) {F : F2 → (Fin k → Row) → V}
    (h : ∀ b, Deg code.quantities d (F b)) (same : F 0 X = F 1 X) :
    ∃ t : Place Row k → J × Message Row J V k (d + 1) × Message Row J V k (d + 1),
      ∀ β, code.value (pick β t) = fun z => F (code.agreement X β z) z := by
  classical
  obtain ⟨base, hbase⟩ := code.exists_family pos ((h 0).mono d.le_succ)
  obtain ⟨part, deg, zero, total⟩ := code.telescope X ((h 0).add (h 1)) (by rw [same, F2.module_add_self])
  choose term hterm using fun i j => ((deg i).step (.inl (j, code.column X j))).exists_coefficients
  have few (i f) : hammingNorm (fun j => if f ≠ X i ∧ code.word f j = code.word (X i) j then (1 : F2) else 0) ≤ k := by
    by_cases e : f = X i
    · simp [hammingNorm, e]
    · simpa [hammingNorm, e] using code.far f (X i) e
  choose list hlist using fun i f => exists_positions (few i f)
  refine ⟨fun p => ((list p.1.1 p.2 p.1.2).getD (Classical.arbitrary J), base p, (list p.1.1 p.2 p.1.2).elim 0 (term p.1.1)),
    fun β => funext fun z => ?_⟩
  have slot (i) (o : Option J) :
      codeword (β (o.getD (Classical.arbitrary J)) • o.elim 0 (term i)) (monomials _ (code.quantities z)) =
      o.elim 0 fun j => (β j * code.quantities z (.inl (j, code.column X j))) • part i z := by
    cases o
    · simp
    · simp only [Option.elim, Option.getD, mul_smul, hterm, codeword_def, Finset.smul_sum, Pi.smul_apply, smul_comm (β _)]
  have row (i) : ∑ l, (list i (z i) l).elim 0 (fun j => (β j * code.quantities z (.inl (j, code.column X j))) • part i z) =
      code.agreement X β z • part i z := by
    rw [← hlist, agreement, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : z i = X i
    · simp [zero i z e]
    by_cases agree : code.column z j = code.column X j
    · simp [e, show code.word (z i) j = code.word (X i) j from congrFun agree i]
    · simp [quantities, agree]
  simp only [value_apply, pick, codeword_add_left, Finset.sum_add_distrib, slot]
  rw [← value_apply, hbase, Fintype.sum_prod_type]
  simp only [row, ← Finset.smul_sum, total]
  rcases F2.eq_zero_or_one (code.agreement X β z) with e | e <;> simp [e, add_add_cancel_left]

/-- The cost of evaluating the selected messages. -/
theorem ands_read [Finite V] (small : card Row ≤ n) : Ands (code.read (V := V) (d := d))
    (k * k * (card (Fin d → Option (Quantity Row J k)) * (dim (Message Row J V k d) + d * (k * (n * n + 1) + 1)))) := by
  have one (o : Option (Quantity Row J k)) : Ands (fun z => o.elim 1 (code.quantities z)) (k * (n * n + 1)) := by
    rcases o with _ | p | i
    · exact .of_affine (.const 1)
    · exact ((Ands.prod Finset.univ fun i => (ands_table (fun f => if code.word f p.1 = p.2 i then (1 : F2) else 0) small).pre
        fun z : Fin k → Row => z i).congr fun z => F2.prod_eq_ite _ _ (by simp [funext_iff, column])).mono (by simp)
    · exact .of_affine (f := fun z => coords _ z i) (by affine)
  have all : Ands (fun z => monomials d (code.quantities z)) _ := .pi fun υ => .prod _ fun t => one (υ t)
  have input := AffineIn.refl fun p : (Fin k × Fin k → Message Row J V k d) × (Fin k → Row) => p
  have total := Ands.sum Finset.univ fun s : Fin k × Fin k =>
    ands_codeword.comp ((Ands.affine _ (input.fst.additive (· s) fun _ _ => rfl)).pair (all.pre _ input.snd))
  refine total.mono (le_of_eq ?_)
  simp only [Finset.card_univ, card_prod, card_fin]
  ring

end RowCode
end OneHardCode.Hinting
