import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Standards.Sp800133.Lemmas
import Theorems.Sp800133.Entropy
import Theorems.Sp800133Second.Entropy

/-! The two texts of SP 800-133 agree. The first has lists of bits. -/
namespace Standards.Sp800133Second.Agree
open MeasureTheory
variable {len n m kLen : Nat}

def equivBits : BitString ≃ Bits where
  toFun := BitString.bits
  invFun x := ⟨x.length, number (first x.length x)⟩
  left_inv x := by
    have (l) (e : l = x.len) (h) : BitString.mk l (number (first l x.bits h)) = x := by
      subst e; congr; apply bitsMsb_inj; ext1; simp [bitsMsb_number, BitString.bits]
    exact this _ (length_bits x) _
  right_inv x := by simp [BitString.bits, bitsMsb_number]

/-- Several strings as the first text takes them. -/
abbrev list (X : Vector BitString n) : List Bits := X.toList.map (·.bits)
abbrev vectors (X : Vector (BitVec len) n) : List (Vector Bool len) := X.toList.map bitsMsb

theorem exists_list (X : List Bits) : ∃ Y : Vector BitString X.length, list Y = X :=
  ⟨⟨(X.map equivBits.symm).toArray, by simp⟩, List.map_map.trans (List.map_id'' equivBits.apply_symm_apply X)⟩

theorem minEntropy {Ω α : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {X : Ω → α} (hX : Measurable X) [IsProbabilityMeasure (μ.map X)] :
    minEntropy μ X = Sp800133.minEntropy (μ.map X).toPMF := by
  simp [Sp800133Second.minEntropy, Sp800133.minEntropy, maxProbability, Measure.toPMF_apply, Measure.map_apply hX]

theorem T (x : BitVec len) (l h) : bitsMsb (T x l h) = Sp800133.T (bitsMsb x) l := bitsMsb_T x l h

theorem supports (a b : Nat) : Supports a b ↔ Sp800133.supports a b := by simp [Sp800133.supports]

theorem bitsMsb_xor (x y : BitVec len) : bitsMsb (x ^^^ y) = bitsMsb x ^^^ bitsMsb y := by ext1; simp

theorem B (U : Option (BitVec len)) (V) : (B U V).map bitsMsb = Sp800133.B (U.map bitsMsb) (bitsMsb V) := by
  cases U <;> simp [Sp800133Second.B, Sp800133.B, exclusiveOr_two, bitsMsb_xor]

theorem directKey (U : Option (BitVec len)) (V) :
    (directKey U V).map bitsMsb = Sp800133.B (U.map bitsMsb) (bitsMsb V) := B U V

theorem hashed (f : HashFunction) (V' : BitString) (bLen h) :
    bitsMsb (hashedV f V' bLen h) = Sp800133.hashed (@f.H) V'.bits bLen (by rwa [length_bits]) := bitsMsb_hashedV ..

def password : Password → Sp800133.Password
  | .chosen => .otherwise
  | .generated a b => .fromRBG a b

theorem bounds (p : Password) (s : Nat) : p.Bounds s ↔ s ≤ (password p).maxStrength := by
  cases p <;> simp [Password.Bounds, password, Sp800133.Password.maxStrength]

theorem xorAll (X : Vector (BitVec len) n) : bitsMsb (exclusiveOr X) = Sp800133.xorAll (vectors X) := by
  induction n with
  | zero => obtain rfl := X.eq_empty; ext1; simp [exclusiveOr_nil, Sp800133.xorAll, vectors]
  | succ n ih =>
    obtain ⟨Y, y, rfl⟩ : ∃ (Y : Vector _ n) (y : _), X = Y ++ #v[y] := ⟨X.pop, X.back, by simp⟩
    rw [exclusiveOr_append, exclusiveOr_one, bitsMsb_xor, ih]; simp [Sp800133.xorAll, vectors, Vector.toList_push]

variable (K : Vector BitString n) (D : Vector BitString m)

theorem permits_concatenate : Method.concatenate.Permits K D kLen ↔
    m = 0 ∧ (list K).length ≥ 2 ∧ ((list K).map List.length).sum = kLen := by
  simp [Method.Permits, ← length_bits, bits_concatenation, Function.comp_def]

theorem concatenation (h) : bitsMsb (Method.concatenate.combine K D kLen h) =
    Sp800133.concatenation (list K) kLen ((permits_concatenate K D).1 h).2 :=
  Vector.toList_inj.1 (bits_concatenate K D h)

theorem permits_xor : Method.xor.Permits K D kLen ↔ ∃ hK hD,
    let K := vectors (ofLength (kLen := kLen) K hK); let D := vectors (ofLength D hD)
    K.length ≥ 1 ∧ K.length + D.length ≥ 2 ∧ (K.length = 1 → Sp800133.xorAll D ≠ zeros kLen) := by
  have (x : BitVec kLen) : bitsMsb x = zeros kLen ↔ x = 0 :=
    ⟨fun e => bitsMsb_inj (e.trans (by ext1; simp)), fun e => by ext1; simp [e]⟩
  simp only [Method.Permits, ← xorAll, ne_eq, this, List.length_map, Vector.length_toList]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, d, b, c, e⟩, fun ⟨a, d, b, c, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem exclusiveOr (h h') : bitsMsb (Method.xor.combine K D kLen h) =
    Sp800133.exclusiveOr (vectors (ofLength K h.1)) (vectors (ofLength D h.2.2.2.1)) h' := by
  simp only [Method.combine, exclusiveOr_append, bitsMsb_xor, xorAll, Sp800133.exclusiveOr]

/-- The items in a given order. -/
abbrev items (order : Vector (Fin (n + m)) (n + m)) : List Bits := list (order.map fun i => (K ++ D)[i])

theorem permits_extract (f : HashFunction) (salt order) : (Method.extract f salt order).Permits K D kLen ↔
    ((list K).length ≥ 1 ∧ kLen ≤ 8 * f.L ∧ ∀ i, i ∈ order) ∧
      Sp800133.Takes f.B f.L salt (items K D order).flatten := by
  have : (f.key salt).length = 8 * salt.length := by simp [HashFunction.key, List.map_const', Nat.mul_comm]
  simp only [Method.Permits, Sp800133.Takes, this, ← bits_concatenation, length_bits, arranged, List.length_map,
    Vector.length_toList, Nat.lt_sub_iff_add_lt, and_assoc]

private theorem exists_perm {f g : Fin n → Bits} (h : (List.ofFn g).Perm (.ofFn f)) :
    ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ := by
  have := List.ofFn_injective <| (((Tuple.sort g).ofFn_comp_perm g).trans (h.trans ((Tuple.sort f).ofFn_comp_perm f).symm)
    ).eq_of_pairwise' (Tuple.monotone_sort g).sortedLE_ofFn.pairwise (Tuple.monotone_sort f).sortedLE_ofFn.pairwise
  exact ⟨Tuple.sort f * (Tuple.sort g)⁻¹, funext fun i => by simpa using congrFun this ((Tuple.sort g).symm i)⟩

/-- The first text takes any rearrangement of the list of items. These are what the orderings give. -/
theorem perm_iff (X : List Bits) :
    X.Perm (list K ++ list D) ↔ ∃ order, (∀ i, i ∈ order) ∧ items K D order = X := by
  have e : list K ++ list D = List.ofFn fun i : Fin (n + m) => (K ++ D)[i].bits := by
    rw [← List.map_append, ← Vector.toList_append]; apply List.ext_getElem <;> simp [-Vector.toList_append]
  have (σ : Equiv.Perm (Fin (n + m))) :
      items K D (.ofFn σ) = List.ofFn ((fun i : Fin (n + m) => (K ++ D)[i].bits) ∘ σ) := by
    apply List.ext_getElem <;> simp
  simp only [e, order_iff]
  constructor
  · intro h
    obtain ⟨g, rfl⟩ : ∃ g : Fin (n + m) → Bits, X = List.ofFn g :=
      ⟨fun i => X[i.val]'(by simp [h.length_eq]), by apply List.ext_getElem <;> simp [h.length_eq]⟩
    obtain ⟨σ, rfl⟩ := exists_perm h
    exact ⟨_, ⟨σ, rfl⟩, this σ⟩
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact this σ ▸ Equiv.Perm.ofFn_comp_perm σ _

theorem extractionInOrder (f : HashFunction) (salt order h h' takes) :
    bitsMsb ((Method.extract f salt order).combine K D kLen h) =
      Sp800133.extractionInOrder f.bitOrder (@f.H) salt (list K) (list D) (items K D order) kLen h' takes := by
  obtain ⟨_, _, _, e⟩ := bits_extract K D f salt order h
  simp only [e, arranged, bits_concatenation]; rfl

theorem extraction (f : HashFunction) (salt h h' takes) : bitsMsb ((Method.extract f salt).combine K D kLen h) =
    Sp800133.extraction f.bitOrder (@f.H) salt (list K) (list D) kLen h' takes := by
  obtain ⟨_, _, _, e⟩ := bits_extract K D f salt _ h
  simp only [e, bits_arranged_id]; rfl

theorem requirements {E : Type} [Add E] [Zero E] [LE E] (M : Method n m) (A : Assessment E n) (s : Nat) (e : E) :
    (M.Suffices A s e ↔ Sp800133.supportedByAll A.ss_M.toList s ∧ match M with
      | .concatenate => Sp800133.SumSuffices A.minEntropy.toList e
      | .xor => Sp800133.OneSuffices A.minEntropy.toList e
      | .extract .. => Sp800133.supports A.HMAC_strength s ∧ Sp800133.SumSuffices A.minEntropy.toList e) ∧
    (A.Twice e ↔ Sp800133.SumIsTwice A.minEntropy.toList e) := by
  have mem {α : Type} (X : Vector α n) (p : α → Prop) :
      ((∀ i : Fin n, p X[i]) ↔ ∀ x ∈ X.toList, p x) ∧ ((∃ i : Fin n, p X[i]) ↔ ∃ x ∈ X.toList, p x) := by
    simp only [Vector.mem_toList_iff, Vector.mem_iff_getElem]
    exact ⟨⟨by rintro h _ ⟨i, hi, rfl⟩; exact h ⟨i, hi⟩, fun h i => h _ ⟨i, i.isLt, rfl⟩⟩,
      ⟨fun ⟨i, h⟩ => ⟨_, ⟨i, i.isLt, rfl⟩, h⟩, by rintro ⟨_, ⟨i, hi, rfl⟩, h⟩; exact ⟨⟨i, hi⟩, h⟩⟩⟩
  refine ⟨and_congr ?_ ?_, by simp [Assessment.Twice, Sp800133.SumIsTwice]⟩
  · simpa only [Sp800133.supportedByAll, Sp800133.supports, List.all_eq_true, decide_eq_true_eq] using
      (mem A.ss_M (· ≥ s)).1
  · cases M
    · simp [Sp800133.SumSuffices]
    · exact (mem A.minEntropy (· ≥ e)).2
    · simp [Sp800133.SumSuffices, Sp800133.supports]

end Standards.Sp800133Second.Agree
