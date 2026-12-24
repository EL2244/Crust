import DepthHierarchy.Arithmetic.Semantics
/-!
# Reasoning inside a model

A model of BASIC is a discretely ordered semiring, except that multiplication need not be associative. So we can use the usual
notation and lemmas in it. We keep the oracle apart from the numbers, because the proof of Lemma 17.2 changes it.
-/
namespace DepthHierarchy.Arithmetic
open FirstOrder Language Structure BoundedFormula

/-- The operations of arithmetic, with those consequences of BASIC that we need. -/
class Numbers (M : Type) extends NonAssocCommSemiring M, LinearOrder M, IsOrderedAddMonoid M, IsBotZeroClass M where
  half : M → M
  len : M → M
  smash : M → M → M
  mul_mono (x : M) : Monotone (x * ·)
  add_one_le_iff {x y : M} : x + 1 ≤ y ↔ x < y
  eq_half_iff {x y : M} : x = half y ↔ 2 * x = y ∨ 2 * x + 1 = y

export Numbers (half len smash add_one_le_iff eq_half_iff)

instance : Numbers ℕ where
  mul_comm := Nat.mul_comm
  half x := x / 2
  len x := x.size
  smash x y := 2 ^ (x.size * y.size)
  mul_mono x _ _ := Nat.mul_le_mul_left x
  add_one_le_iff := .rfl
  eq_half_iff := by omega

variable {M : Type} {n i j : ℕ}

section
variable [Numbers M]

instance : MulLeftMono M := ⟨fun x _ _ h => Numbers.mul_mono x h⟩
instance : MulRightMono M := ⟨fun x _ _ h => by simpa only [Function.swap, mul_comm x] using Numbers.mul_mono x h⟩
instance : ZeroLEOneClass M := ⟨zero_le⟩

theorem lt_succ (x : M) : x < x + 1 := add_one_le_iff.1 le_rfl

@[simp] theorem half_two_mul (x : M) : half (2 * x) = x := (eq_half_iff.2 (.inl rfl)).symm

@[simp] theorem half_two_mul_add_one (x : M) : half (2 * x + 1) = x := (eq_half_iff.2 (.inr rfl)).symm

theorem le_add (x y : M) : x ≤ x + y := le_add_of_nonneg_right zero_le

theorem le_two_mul (x : M) : x ≤ 2 * x := two_mul x ▸ le_add x x

theorem half_le (x : M) : half x ≤ x := by
  refine (le_two_mul _).trans ?_
  obtain e | e := eq_half_iff.1 (rfl : half x = _)
  exacts [e.le, (le_add _ 1).trans e.le]

/-- The numbers with the oracle `α`, as a structure for the language. -/
abbrev withOracle (α : M → Prop) : language.Structure M where
  funMap
    | .zero, _ => 0
    | .succ, x => x 0 + 1
    | .half, x => half (x 0)
    | .len, x => len (x 0)
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .smash, x => smash (x 0) (x 1)
  RelMap
    | .oracle, x => α (x 0)
    | .le, x => x 0 ≤ x 1

/-- The formula is true for the oracle `α` when its variables have the values `v`. -/
def Sat (α : M → Prop) (φ : Formula n) (v : Fin n → M) : Prop :=
  letI := withOracle α
  φ.Realize Empty.elim v

theorem holds_iff_sat {α : ℕ → Prop} {φ : Formula n} {v} : Holds α φ v ↔ Sat α φ v := by
  rw [Holds, Sat, show standard α = withOracle α by ext _ f <;> cases f <;> rfl]

/-- The value of a term. It does not depend on the oracle. -/
def eval (v : Fin n → M) (t : Term n) : M :=
  letI := withOracle fun _ : M => False
  t.realize (Sum.elim Empty.elim v)

variable {α : M → Prop} {v : Fin n → M} {s t : Term n} {φ ψ : Formula n}

theorem realize_eq_eval : @Language.Term.realize _ M (withOracle α) _ (Sum.elim Empty.elim v) t = eval v t := by
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg ((withOracle α).funMap f) (funext ih)

theorem eval_len : eval v t.len = len (eval v t) := rfl

@[simp] theorem sat_imp : Sat α (φ ⟹ ψ) v ↔ (Sat α φ v → Sat α ψ v) := .rfl

@[simp] theorem sat_not : Sat α ∼φ v ↔ ¬Sat α φ v := .rfl

theorem sat_equal : Sat α (.equal s t) v ↔ eval v s = eval v t := by
  simp only [Sat, Realize, realize_eq_eval]

theorem sat_le {ts : Fin 2 → Term n} : Sat α (.rel .le ts) v ↔ eval v (ts 0) ≤ eval v (ts 1) := by
  simp only [Sat, Realize, realize_eq_eval, RelMap]

theorem sat_oracle {ts : Fin 1 → Term n} : Sat α (.rel .oracle ts) v ↔ α (eval v (ts 0)) := by
  simp only [Sat, Realize, realize_eq_eval, RelMap]

@[simp] theorem sat_allLE {φ : Formula (n + 1)} : Sat α (allLE t φ) v ↔ ∀ x ≤ eval v t, Sat α φ (Fin.snoc v x) := by
  let := withOracle α
  rw [Sat, realize_allLE, realize_eq_eval]
  rfl

/-- Induction holds for Σᵇᵢ(α) formulas with parameters. -/
def Induction (i : ℕ) (α : M → Prop) : Prop :=
  ∀ n (φ : Formula (n + 1)), IsSigma i φ → ∀ v, Sat α φ (Fin.snoc v 0) →
    (∀ x, Sat α φ (Fin.snoc v x) → Sat α φ (Fin.snoc v (x + 1))) → ∀ x, Sat α φ (Fin.snoc v x)

theorem Induction.mono (T : Induction j α) (h : i ≤ j) : Induction i α := fun n φ hφ => T n φ (hφ.mono h)

end

/-- Every model of BASIC consists of such numbers and an oracle. -/
theorem exists_numbers [s : language.Structure M] (h : ∀ φ ∈ basic, ∀ v : Fin 4 → M, φ.Realize Empty.elim v) :
    ∃ (_ : Numbers M) (α : M → Prop), s = withOracle α := by
  let S (x : M) := s.funMap .succ ![x]
  let : Zero M := ⟨s.funMap .zero ![]⟩
  let : One M := ⟨S 0⟩
  let : Add M := ⟨fun x y => s.funMap .add ![x, y]⟩
  let : Mul M := ⟨fun x y => s.funMap .mul ![x, y]⟩
  let : LE M := ⟨fun x y => s.RelMap .le ![x, y]⟩
  have axiom_ (k : ℕ) (x y z : M) (hk : k - 1 < 32 := by decide) := h _ (List.getElem_mem (l := basic) hk) ![x, y, z, z]
  have b3 (x : M) : 0 ≤ x := by simpa [basic, Term.le] using! axiom_ 3 x x x
  have b4 (x y : M) : x ≤ y ∧ x ≠ y ↔ S x ≤ y := by simpa [basic, Term.le] using! axiom_ 4 x y y
  have b6 (x y : M) : x ≤ y ∨ y ≤ x := by simpa [basic, Term.le] using! axiom_ 6 y x x
  have b7 (x y : M) : x ≤ y → y ≤ x → x = y := by simpa [basic, Term.le] using! axiom_ 7 x y y
  have b8 (x y z : M) : x ≤ y → y ≤ z → x ≤ z := by simpa [basic, Term.le] using! axiom_ 8 x y z
  have b21 (x y : M) : x + y = y + x := by simpa [basic] using! axiom_ 21 x y y
  have b22 (x : M) : x + 0 = x := by simpa [basic] using! axiom_ 22 x x x
  have b23 (x y : M) : x + S y = S (x + y) := by simpa [basic] using! axiom_ 23 x y y
  have b24 (x y z : M) : x + y + z = x + (y + z) := by simpa [basic] using! axiom_ 24 x y z
  have b25 (x y z : M) : x + y ≤ x + z ↔ y ≤ z := by simpa [basic, Term.le] using! axiom_ 25 x y z
  have b26 (x : M) : x * 0 = 0 := by simpa [basic] using! axiom_ 26 x x x
  have b27 (x y : M) : x * S y = x * y + x := by simpa [basic] using! axiom_ 27 x y y
  have b28 (x y : M) : x * y = y * x := by simpa [basic] using! axiom_ 28 x y y
  have b29 (x y z : M) : x * (y + z) = x * y + x * z := by simpa [basic] using! axiom_ 29 x y z
  have b30 (x y z : M) : 1 ≤ x → (x * y ≤ x * z ↔ y ≤ z) := by simpa [basic, Term.le] using! axiom_ 30 x y z
  have b32 (x y : M) : x = s.funMap .half ![y] ↔ S 1 * x = y ∨ S (S 1 * x) = y := by simpa [basic] using! axiom_ 32 x y y
  have succ (x : M) : S x = x + 1 := ((b23 x 0).trans (congrArg S (b22 x))).symm
  have zero_add (x : M) : 0 + x = x := by rw [b21, b22]
  have mul_one (x : M) : x * 1 = x := (b27 x 0).trans (by rw [b26, zero_add])
  let : NonAssocCommSemiring M :=
    { add_assoc := b24, zero_add, add_zero := b22, add_comm := b21, nsmul := nsmulRec
      left_distrib := b29, right_distrib x y z := by rw [b28, b29, b28 z, b28 z]
      zero_mul x := by rw [b28, b26]
      mul_zero := b26, mul_one, mul_comm := b28
      one_mul x := by rw [b28, mul_one] }
  let : LinearOrder M :=
    { le_refl x := (b6 x x).elim id id, le_trans := b8, le_antisymm := b7, le_total := b6, toDecidableLE := Classical.decRel _ }
  refine ⟨{ half x := s.funMap .half ![x], len x := s.funMap .len ![x], smash x y := s.funMap .smash ![x, y]
            add_le_add_left x y h z := by rwa [b21 x, b21 y, b25]
            isBot_zero := b3
            mul_mono x y z h := ?_
            add_one_le_iff {x y} := by rw [← succ, ← b4, lt_iff_le_and_ne]
            eq_half_iff {x y} := by rw [b32, succ, succ, one_add_one_eq_two] }, fun x => s.RelMap .oracle ![x], ?_⟩
  · obtain rfl | ne := eq_or_ne 0 x
    · simp
    · exact (b30 x y z ((b4 0 x).1 ⟨b3 x, ne⟩)).2 h
  · ext _ f x
    · cases f <;> rw [← FinVec.etaExpand_eq x] <;> first | rfl | exact succ _
    · cases f <;> rw [← FinVec.etaExpand_eq x] <;> rfl

/-- To show that Tⁱ₂(α) proves a sentence, argue about arbitrary numbers and an oracle for which induction holds. -/
theorem proves_of_sat {φ : Formula n} (h : ∀ (M : Type) [Numbers M] (α : M → Prop), Induction i α → ∀ v, Sat α φ v) :
    T₂ i ⊨ᵇ φ := by
  rintro @⟨M, s, model, _⟩ e v
  obtain ⟨basic, induction⟩ := model_T₂_iff.1 model
  obtain ⟨_, α, rfl⟩ := exists_numbers basic
  let := withOracle α
  rw [Subsingleton.elim e Empty.elim]
  exact h M α (fun n φ hφ v => realize_inductionAxiom.1 (induction n φ hφ v)) v

end DepthHierarchy.Arithmetic
