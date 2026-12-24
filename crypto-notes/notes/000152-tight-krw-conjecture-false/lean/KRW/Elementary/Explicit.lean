import KRW.Statements
import KRW.Formulas.Strings
import KRW.Elementary.Function
import KRW.Elementary.HardTable
import KRW.Elementary.ExpanderCodes
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Complexity.PolyTime.Bridge

/-!
# The explicit example (Proposition B.8)

As in Andreev's function, the table becomes part of the input, and every other bit becomes an OR of `k` bits.
-/

noncomputable section

namespace KRW.Elementary

open Complexity

/-- The entries of three `k × k` matrices. -/
abbrev Entry (K : Type) : Type := Fin 3 × K × K

variable {K ι : Type} [Fintype K] {q r ℓ d : ℕ} (S : Design K q r)

/-- The first matrix is the table. -/
def table (x : Entry K → Bool) (i j : K) : F2 := toF2 (x (0, i, j))

/-- The ORs of the rows of the second matrix select rows of the table. -/
def Selected (x : Entry K → Bool) (i : K) : Prop := ∃ l, x (1, i, l) = true

/-- The ORs of the rows of the third matrix are the codeword. -/
def word (x : Entry K → Bool) (j : K) : F2 := toF2 (∃ l, x (2, j, l) = true)

open Classical in
/-- The function `G`. -/
def explicitFn : BoolFn (Entry K) := fun x =>
  (∀ i, S.IsCodeword (table x i)) ∧ S.IsCodeword (word x) ∧ ∃ i, Selected x i ∧ word x ≠ table x i

/-- Its trial at a coordinate. -/
def explicitTrial (x : Entry K → Bool) (j : K) : Prop :=
  (∀ i, S.IsCodeword (table x i)) ∧ S.DiffersAt (table x) (Selected x) (word x · = ·) j

theorem explicitFn_iff (x : Entry K → Bool) :
    explicitFn S x = true ↔ (∀ i, S.IsCodeword (table x i)) ∧ S.Differs (table x) (Selected x) (word x · = ·) := by
  simp only [explicitFn, decide_eq_true_eq, Design.differs_word]

theorem oneSided_explicitFn (x : Entry K → Bool) : OneSided q (explicitFn S x = true) (explicitTrial S x) := by
  rw [explicitFn_iff]
  exact .provided S.oneSided_differs

/-! ## The upper bound -/

theorem HasFormula.bit {f : BoolFn ι} (h : HasFormula false d (f · = true)) (b : F2) :
    HasFormula false d fun x => toF2 (f x) = b := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · exact h.not.congr fun x => by cases f x <;> decide
  · exact h.congr fun _ => toF2_eq_one.symm

section Depths

variable (hK : Fintype.card K ≤ 2 ^ ℓ) {v : (ι → Bool) → Entry K → Bool}

include hK

theorem hasFormula_word (hv : ∀ p, HasFormula false d (v · p = true)) (j : K) (b : F2) :
    HasFormula false (d + ℓ) fun x => word (v x) j = b :=
  HasFormula.bit ((HasFormula.any hK fun l => hv (2, j, l)).congr fun _ => decide_eq_true_iff.symm) b

theorem hasFormula_rows (hv : ∀ p, HasFormula false d (v · p = true)) :
    HasFormula false (d + 2 * ℓ + overhead q r) fun x => ∀ i, S.IsCodeword (table (v x) i) :=
  ((HasFormula.all hK fun i => S.hasFormula_guarded hK (fun j => (hv (0, i, j)).bit) (.const True)).mono
    (by unfold overhead; omega)).congr fun _ => forall_congr' fun _ => Design.guarded_word.trans (and_iff_left trivial)

theorem hasFormula_explicitTrial (e : Entry K → ι) (j : K) :
    HasFormula false (2 * ℓ + overhead q r + 1) fun x => explicitTrial S (fun p => x (e p)) j := by
  have hv (p : Entry K) : HasFormula false 0 fun x : ι → Bool => x (e p) = true := .var _
  exact ((hasFormula_rows S hK hv).and (S.hasFormula_differsAt hK (fun i j b => ((hv (0, i, j)).bit b).mono (Nat.zero_le _))
    (fun i => .any hK fun l => hv (1, i, l)) (hasFormula_word hK hv) j)).mono (by omega)

/-- The table and the trials behind the selecting bits have depth `3 log k`, and lie `2 log k` below the root. The codeword has
depth `4 log k`, and lies `log k` below it. -/
theorem hasFormula_explicitFn_comp (e : Entry K → Entry K → ι) :
    HasFormula false (5 * ℓ + 2 * overhead q r + 2)
      fun x => (explicitFn S fun p => explicitFn S fun p' => x (e p p')) = true := by
  have inner (p : Entry K) := (HasFormula.any hK (hasFormula_explicitTrial S hK (e p))).congr
    fun x => (oneSided_explicitFn S fun p' => x (e p p')).exists_iff
  have shared := S.hasFormula_shared hK (fun i j => (inner (0, i, j)).bit)
    (fun i j => .any hK fun l => hasFormula_explicitTrial S hK (e (1, i, l)) j) (hasFormula_word hK inner)
  refine (((hasFormula_rows S hK inner).and shared).mono (by omega)).congr fun x => ?_
  exact (and_congr_right fun rows => S.shared_iff rows fun i => .any fun l => oneSided_explicitFn S _).trans
    (explicitFn_iff S fun p => explicitFn S fun p' => x (e p p')).symm

end Depths

/-! ## The lower bound -/

open Classical in
/-- The function `g_T`. -/
def tableFn (T : K → K → F2) : BoolFn (K ⊕ K) := fun z =>
  S.IsCodeword (fun j => toF2 (z (.inr j))) ∧ ∃ i, z (.inl i) = true ∧ (fun j => toF2 (z (.inr j))) ≠ T i

theorem tableFn_asks (i : K) (w : K → F2) (hw : S.IsCodeword w) : ∃ z, ∀ T, tableFn S T z = true ↔ w ≠ T i := by
  classical
  exact ⟨Sum.elim (· = i) fun j => w j = 1, fun T => by simp [tableFn, hw]⟩

/-- If each variable survives at most one of several restrictions, then their sizes add up to at most the original size. -/
theorem sum_size_subst_le {κ : Type} {σ : K → ι → DeMorganFormula κ} (h : ∀ i, ∑ l, (σ l i).size ≤ 1)
    (F : DeMorganFormula ι) : ∑ l, (F.subst (σ l)).size ≤ F.size := by
  induction F with
  | const b => simp [DeMorganFormula.subst, DeMorganFormula.size]
  | lit i b => cases b <;> simpa [DeMorganFormula.subst, DeMorganFormula.size] using h i
  | _ => simp only [DeMorganFormula.subst, DeMorganFormula.size, Finset.sum_add_distrib]; omega

open Classical in
/-- The restriction that fixes the table, and keeps only column `l` of the other two matrices. -/
def keepColumn (T : K → K → F2) (l : K) : Entry K → DeMorganFormula (K ⊕ K)
  | (0, i, j) => .const (T i j = 1)
  | (1, i, l') => if l' = l then .lit (.inl i) true else .const false
  | (2, j, l') => if l' = l then .lit (.inr j) true else .const false

theorem sum_size_keepColumn (T : K → K → F2) : ∀ p, ∑ l, (keepColumn T l p).size ≤ 1
  | (0, _, _) | (1, _, _) | (2, _, _) => by
    simp [keepColumn, apply_ite DeMorganFormula.size, DeMorganFormula.size, Finset.card_le_one]

theorem explicitFn_keepColumn {T : K → K → F2} (rows : ∀ i, S.IsCodeword (T i)) (l : K) (z : K ⊕ K → Bool) :
    (explicitFn S fun p => (keepColumn T l p).eval z) = tableFn S T z := by
  have hT : (table fun p => (keepColumn T l p).eval z) = T := funext₂ fun i j => by simp [table, keepColumn, DeMorganFormula.eval]
  have ha (i : K) : Selected (fun p => (keepColumn T l p).eval z) i ↔ z (.inl i) = true := by
    simp [Selected, keepColumn, apply_ite (DeMorganFormula.eval · z), DeMorganFormula.eval]
  have hy : (word fun p => (keepColumn T l p).eval z) = fun j => toF2 (z (.inr j)) := funext fun j => by
    simp [word, keepColumn, apply_ite (DeMorganFormula.eval · z), DeMorganFormula.eval]
  rw [Bool.eq_iff_iff, explicitFn_iff, hT, hy, Design.differs_word]
  simp only [tableFn, decide_eq_true_eq, ha, rows, implies_true, true_and]

/-- **Fact 8.1(f), for this function.** A formula for `G` contains `k` disjoint formulas for `g_T`. -/
theorem le_size_explicitFn {T : K → K → F2} (rows : ∀ i, S.IsCodeword (T i)) {s : ℝ}
    (hard : ∀ F : BinaryFormula (K ⊕ K), F.eval = tableFn S T → s ≤ F.size) {e : Entry K → ι} (he : e.Injective)
    {F : DeMorganFormula ι} (hF : F.eval = fun x => explicitFn S fun p => x (e p)) : Fintype.card K * s ≤ F.size := by
  let σ (l : K) : ι → DeMorganFormula (K ⊕ K) := Function.extend e (keepColumn T l) fun _ => .const false
  have each (l : K) : s ≤ (F.subst (σ l)).size := by
    obtain ⟨B, eval, size⟩ := BinaryFormula.exists_of_deMorgan (F.subst (σ l))
    refine size ▸ hard B (eval.trans (funext fun z => ?_))
    simp only [DeMorganFormula.eval_subst, hF, σ, he.extend_apply, explicitFn_keepColumn S rows]
  have once (i : ι) : ∑ l, (σ l i).size ≤ 1 := by
    by_cases used : ∃ p, e p = i
    · obtain ⟨p, rfl⟩ := used
      simpa only [σ, he.extend_apply] using sum_size_keepColumn T p
    · simp [σ, Function.extend_apply' _ _ _ used, DeMorganFormula.size]
  calc Fintype.card K * s = ∑ _l : K, s := by simp
    _ ≤ ∑ l, ((F.subst (σ l)).size : ℝ) := Finset.sum_le_sum fun l _ => each l
    _ ≤ F.size := by exact_mod_cast sum_size_subst_le once F

/-! ## Polynomial time -/

private theorem ptime_explicitFn {K X : ℕ → Type} [∀ k, Coded (K k)] [∀ k, Fintype (K k)] [∀ k, Coded (X k)] [∀ k, Finite (X k)]
    {S : ∀ k, Design (K k) q r} {e : ∀ k, Entry (K k) → X k} (listed : Listed enc K)
    (code : PDec (Complexity.ext enc fun k => K k → F2) fun x => (S x.1).IsCodeword x.2) (written : PTime enc e) :
    PTime (Complexity.ext enc fun k => X k → Bool) fun x => explicitFn (S x.1) fun p => x.2 (e x.1 p) := by
  have test {T : ∀ x : Σ k, X k → Bool, K x.1 → K x.1 → F2} {y : ∀ x : Σ k, X k → Bool, K x.1 → F2}
      (hT : PTime (Complexity.ext enc fun k => X k → Bool) T) (hy : PTime (Complexity.ext enc fun k => X k → Bool) y) :
      PDec (Complexity.ext enc fun k => X k → Bool) fun x => (∀ i, (S x.1).IsCodeword (T x i)) ∧ (S x.1).IsCodeword (y x) ∧
        ∃ i, (∃ l, x.2 (e x.1 (1, i, l)) = true) ∧ y x ≠ T x i := by
    refine .and (.all (by ptime) ?_) (.and (code.substAlong (p := fun k => (S k).IsCodeword) Sigma.fst ptree_ext hy) (by ptime))
    exact code.substAlong (p := fun k => (S k).IsCodeword) (fun x : Σ x : Σ k, X k → Bool, K x.1 => x.1.1)
      (PTime.self (α := ℕ)).weaken.weaken hT.unlam
  have decided := test (T := fun x i j => table (fun p => x.2 (e x.1 p)) i j) (y := fun x j => word (fun p => x.2 (e x.1 p)) j)
    (by clear test; unfold table toF2; ptime) (by clear test; unfold word toF2; ptime)
  exact PTime.congr decided fun _ => decide_eq_decide.2 .rfl

/-- The three matrices can be laid out on `3k²` bits so that the function is computable in polynomial time. -/
theorem exists_layout {S : ∀ k, Design (Coordinate q k) q r}
    (code : PolyDecidable {x : Σ k, Coordinate q k → F2 | (S x.1).IsCodeword x.2}) :
    ∃ e : ∀ k, Entry (Coordinate q k) ↪ Fin (3 * k ^ 2),
      PolyTime fun x : Σ k, Fin (3 * k ^ 2) → Bool => explicitFn (S x.1) fun p => x.2 (e x.1 p) := by
  obtain ⟨e, written⟩ := Listed.exists_embedding (e := (enc : ℕ → Complexity.Tree)) (ι := fun k => Entry (Coordinate q k))
    (κ := fun k => Fin (3 * k ^ 2)) (by ptime) (by ptime) fun k => by
      have : Fintype.card (Coordinate q k) ≤ k := by linarith [card_coordinate_le q k]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, sq]
      gcongr
  have code : PDec (Complexity.ext enc fun k => Coordinate q k → F2) fun x => (S x.1).IsCodeword x.2 := code.pdec
  exact ⟨e, PTime.polyTime (ptime_explicitFn (by ptime) code written)⟩

end KRW.Elementary

namespace KRW

open Complexity Filter Elementary

theorem explicit_example : ExplicitExample := by
  obtain ⟨q, r, S, code⟩ := exists_designs
  obtain ⟨e, time⟩ := exists_layout code
  have hq : 0 < q := two_pos.trans_le (S 0).two_le
  obtain ⟨c, hc, hard⟩ := exists_hard_table hq
  let G (k : ℕ) : BoolFn (Fin (3 * k ^ 2)) := fun x => explicitFn (S k) fun p => x (e k p)
  refine ⟨G, time, c / 6, by positivity, 7 + 2 * overhead q r, ?_⟩
  filter_upwards [hard, eventually_ge_atTop (6 * q)] with k hard large
  have few := card_coordinate_le q k
  have many := le_card_coordinate hq large
  constructor
  · obtain ⟨T, rows, lower⟩ := hard (S k) (tableFn (S k)) many (by rw [Fintype.card_sum]; omega) (tableFn_asks (S k))
    obtain ⟨F, hF, size⟩ := exists_size_eq (G k)
    have many : (k : ℝ) ≤ 6 * Fintype.card (Coordinate q k) := by exact_mod_cast many
    calc c / 6 * k ^ 3 / lg k = k / 6 * (c * k ^ 2 / lg k) := by ring
      _ ≤ Fintype.card (Coordinate q k) * (c * k ^ 2 / lg k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ L (G k) := size ▸ le_size_explicitFn (S k) rows lower (e k).injective hF
  · have hK : Fintype.card (Coordinate q k) ≤ 2 ^ ⌈lg k⌉₊ := le_two_pow_ceil (lg_mono (by omega))
    obtain ⟨F, -, depth, hF⟩ := hasFormula_explicitFn_comp (S k) hK fun p p' => (e k p, e k p')
    have least : D (G k ⋄ G k) ≤ F.depth := Nat.sInf_le ⟨F, funext fun x => Bool.eq_iff_iff.2 (hF x), rfl⟩
    have : (D (G k ⋄ G k) : ℝ) ≤ 5 * ⌈lg k⌉₊ + 2 * overhead q r + 2 := by exact_mod_cast least.trans depth
    linarith [Nat.ceil_lt_add_one (lg_nonneg k)]

end KRW
