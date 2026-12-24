import Shared.Complexity.Computability.Partrec
import Shared.Complexity.Classes.RecognizedNumbers

/-! # Mathlib's computability on dependent pairs, finite sets and rational numbers -/

noncomputable section

namespace Complexity

/-! ## Inputs that have no numbering -/

/-- An element is recovered from its image under an injective computable map, by trying all codes. -/
theorem TuringComputable.ctime_inverse {ι α : Type} [Coded ι] [Coded α] {x : ι → α} (hx : TuringComputable x)
    (inj : x.Injective) (codes : Recognized (enc : Unit → Tree) fun _ => ι := by ptime) :
    CTime (fun i => enc (x i)) fun i => i := by
  classical
  obtain ⟨u, hu, onto⟩ : ∃ u : ℕ → Option ι, TuringComputable u ∧ ∀ i, ∃ n, u n = some i :=
    ⟨_, (PTime.ofCode (codes.pull (fun _ : Tree => ()) (.const _)) .self).ctime.computable.comp
      Tree.turingComputable_ofNumber, fun i => ⟨(enc i).number, by simp⟩⟩
  obtain ⟨v, hv, eq⟩ : ∃ v : ℕ → Option α, TuringComputable v ∧ ∀ i n, v n = some (x i) ↔ u n = some i :=
    ⟨fun n => (u n).map fun i => x i, by computable, by simp [inj.eq_iff]⟩
  have ex (i : ι) : ∃ n, v n = some (x i) := by simpa only [eq] using onto i
  have input : CTime (fun i => enc (x i)) fun i => x i := CTree.self
  have search : CTime (fun i => enc (x i)) fun i => u (Nat.find (ex i)) := by
    clear hx
    computable
  exact CTree.fst (search.congr (g := some) fun i => ((eq ..).1 (Nat.find_spec (ex i))).symm)

variable {α β : Type} [Coded α] [Primcodable α] [ComputablyCoded α] [Coded β] [Primcodable β] [ComputablyCoded β]

/-- A statement about a type such as `Σ n, List (Fin n)` can spell out its inputs by any injective computable `x`. -/
theorem computableFrom_iff_turingComputable {ι : Type} [Coded ι] {x : ι → α} {y : ι → β} (hx : TuringComputable x)
    (inj : x.Injective) (codes : Recognized (enc : Unit → Tree) fun _ => ι := by ptime) :
    ComputableFrom x y ↔ TuringComputable y :=
  computableFrom_iff_ctime.trans
    ⟨fun h => (h.along id hx.ctime).computable, fun h => h.ctime.along id (hx.ctime_inverse inj codes)⟩

namespace ComputablyCoded

/-- The instance for a type that is numbered by `Primcodable.comap φ`, but is coded in another way. -/
theorem of_turingComputable {ι : Type} [Coded ι] [Primcodable ι] (φ : ι → α) (hφ : TuringComputable φ)
    (codes : Recognized (enc : Unit → Tree) fun _ => ι := by ptime)
    (number : ∀ i, Encodable.encode i = Encodable.encode (φ i) := by exact fun _ => rfl) : ComputablyCoded ι :=
  of_ctime (Computable.encode_iff.1 (Computable.encode.of_eq number))
    (hφ.ctime_inverse (fun i j h => Encodable.encode_injective (by rw [number, number, h])) codes)

/-! ## Square matrices of any size -/

instance : ComputablyCoded (Σ n, Matrix (Fin n) (Fin n) α) := by
  obtain ⟨rows, computed, size, entry⟩ : ∃ rows : (Σ n, Matrix (Fin n) (Fin n) α) → List (List α), Computable rows ∧
      (∀ A, A.1 = (rows A).length) ∧ ∀ A i j, some (A.2 i j) = ((rows A).getD i.val [])[j.val]? :=
    ⟨fun A => List.ofFn fun i => List.ofFn fun j => A.2 i j, Computable.encode_iff.1 .encode, by simp, by simp⟩
  refine of_ctime computed (PTime.ctime ?_)
  have input : PTime (fun A => enc (rows A)) rows := PTree.self
  have n : PTime (fun A => enc (rows A)) fun A => A.1 := input.length.congr size
  have table : PTime (fun A => enc (rows A)) fun A i j => A.2 i j :=
    .lam (.fin n) (.lam (.fin n.weaken) (.of_some (by simp only [entry]; ptime)))
  exact PTree.node n table

/-! ## Finite sets -/

open Denumerable in
/-- Mathlib numbers a finite set by the list of the gaps between the numbers of its members. -/
instance {δ : Type} [Coded δ] [Denumerable δ] [ComputablyCoded δ] : ComputablyCoded (Finset δ) := by
  classical
  have sums (l : List ℕ) (n : ℕ) : raise' l n = (l.foldr (fun m r => m :: r.map (· + m + 1)) []).map (· + n) := by
    induction l generalizing n <;> simp +arith [raise', *]
  have raise : TuringComputable fun l => raise' l 0 := by simp only [sums]; computable
  have member : TuringComputable fun n => ofNat δ n := (Computable.ofNat δ).turingComputable
  have set : TuringComputable fun l : List ℕ => (l.map fun n => ofNat δ n).toFinset := by computable
  refine of_leftInverse (φ := fun s => ofNat (List ℕ) (eqv (Finset δ) s)) ((Computable.ofNat (List ℕ)).comp .encode) _
    (set.comp raise) fun s => Eq.trans ?_ (ofNat_encode s)
  change _ = (raise'Finset (ofNat (List ℕ) (eqv (Finset δ) s)) 0).map (eqv δ).symm.toEmbedding
  ext d
  rw [List.mem_toFinset, List.mem_map, Finset.mem_map]
  rfl

/-! ## Rational numbers -/

/-- Mathlib numbers the rational numbers by counting the reduced fractions among the pairs of an integer and a natural
number. So a search finds the fraction with a given number. -/
theorem _root_.Rat.computable_num_den : Computable fun q : ℚ => (q.num, q.den) := by
  classical
  let place (q : ℚ) : ℕ := Denumerable.eqv (ℤ × ℕ) (q.num, q.den)
  obtain ⟨pair, computed, eq⟩ : ∃ pair : ℕ → ℤ × ℕ, TuringComputable pair ∧ ∀ q m, place q = m ↔ (q.num, q.den) = pair m :=
    ⟨_, Computable.turingComputable (β := ℤ × ℕ) (Computable.ofNat (ℤ × ℕ)),
      fun _ _ => (Denumerable.eqv (ℤ × ℕ)).eq_symm_apply.symm⟩
  obtain ⟨R, hR, reduced⟩ : ∃ R : Set ℕ, IsDecidable R ∧ ∀ m, m ∈ R ↔ ∃ q, place q = m := by
    refine ⟨{m | (pair m).2 ≠ 0 ∧ (pair m).1.natAbs.Coprime (pair m).2}, by computable, fun m => ?_⟩
    simp only [eq]
    exact ⟨fun h => ⟨⟨_, _, h.1, h.2⟩, rfl⟩, fun ⟨q, h⟩ => show _ ∧ _ from h ▸ ⟨q.den_nz, q.reduced⟩⟩
  obtain ⟨count, hcount, number⟩ : ∃ count : ℕ → ℕ, TuringComputable count ∧
      ∀ q, count (place q) = Denumerable.eqv ℚ q := by
    refine ⟨fun m => (List.range m).countP fun k => decide (k ∈ R),
      by simp only [List.countP_eq_length_filter]; computable, fun q => ?_⟩
    exact congrArg (List.countP · (List.range (place q))) (funext fun k => decide_eq_decide.2 (reduced k))
  have right (q : ℚ) (m : ℕ) : m ∈ R ∧ count m = Denumerable.eqv ℚ q ↔ place q = m := by
    rw [reduced]
    constructor
    · rintro ⟨⟨r, rfl⟩, h⟩
      rw [(Denumerable.eqv ℚ).injective ((number r).symm.trans h)]
    · rintro rfl
      exact ⟨⟨q, rfl⟩, number q⟩
  have ex : ∀ n, ∃ m, m ∈ R ∧ count m = n := (Denumerable.eqv ℚ).surjective.forall.2 fun q => ⟨_, (right q _).2 rfl⟩
  have search : TuringComputable fun n => pair (Nat.find (ex n)) := by computable
  exact (search.computable.comp .encode).of_eq fun q => ((eq ..).1 ((right q _).1 (Nat.find_spec (ex _)))).symm

/-- The rational numbers, when they are coded as `Binary ℚ` is. -/
instance : @ComputablyCoded ℚ (.comap Binary.mk fun _ _ => Binary.mk.inj) _ :=
  let : Coded ℚ := .comap Binary.mk fun _ _ => Binary.mk.inj
  of_leftInverse Rat.computable_num_den (fun p => mkRat p.1 p.2)
    (CTime.computable (PTree.ctree (BTime.mkRat (PTime.self (α := ℤ × ℕ)).fst.btimeInt PTime.self.snd.btime)))
    Rat.mkRat_self

end ComputablyCoded

/-! ## Examples -/

/-- A function is shown to be computable by the tactic for Turing machines. -/
example : Computable fun p : Matrix (Fin 2) (Fin 2) ℤ × ℕ => p.1 ^ p.2 := TuringComputable.computable (by computable)

/-- A structure is coded and numbered as the tuple of its fields. -/
private structure Monomial (α : Type) where
  coeff : ℤ
  letters : List α

private def fields : Monomial α ≃ ℤ × List α := ⟨fun m => (m.1, m.2), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
private instance : Coded (Monomial α) := .comap fields fields.injective
private instance : Primcodable (Monomial α) := .ofEquiv _ fields
example : ComputablyCoded (Monomial α) := .comap fields

/-- A word over an alphabet whose size is part of the input is spelt out as that size and a list of numbers. -/
example (y : (Σ n, List (Fin n)) → Bool) :
    ComputableFrom (fun w : Σ n, List (Fin n) => (w.1, w.2.map fun i => i.val)) y ↔ TuringComputable y :=
  computableFrom_iff_turingComputable (by computable) fun ⟨m, u⟩ ⟨n, v⟩ h => by
    obtain rfl : m = n := congrArg Prod.fst h
    exact congrArg _ (Fin.val_injective.list_map (congrArg Prod.snd h))

example : ComputablyCoded (Finset (Finset ℕ) × List (Fin 2 × Bool ⊕ Option Unit)) := inferInstance

end Complexity
