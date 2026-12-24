import ThreeXors.Pads.TwoPartDecomposition.FunctionsOfView
import Foundations.Bits.Strings

/-! # Short sums of cylinder intersections

All functions go from some set Ω of points to F₂. `Via v` is the space of the functions that are determined by the
value of v; the paper writes 𝒟(v). Player i sees `see i`, and a cylinder intersection is a product of one function of
each player. The paper's Cyl(Λ) is `(Cyl see).At Λ`. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Finset Pke Pke.NormalForm

variable {Ω Ω' ι ι' Y Y' : Type} {S S' S'' : (Ω → F2) → Prop} {g g' : Ω → F2} {n n' a b : ℕ}

/-- g is a sum of at most n functions with the property S. -/
def SumOf (S : (Ω → F2) → Prop) (n : ℕ) (g : Ω → F2) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → Ω → F2), Fintype.card J ≤ n ∧ (∀ j, S (c j)) ∧ g = ∑ j, c j

namespace SumOf

theorem zero : SumOf S n 0 := ⟨Fin 0, inferInstance, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

theorem single (h : S g) : SumOf S 1 g := ⟨Fin 1, inferInstance, fun _ => g, by simp, fun _ => h, by simp⟩

theorem mono (h : SumOf S n g) (le : n ≤ n') : SumOf S n' g :=
  let ⟨J, _, c, few, mem, eq⟩ := h
  ⟨J, _, c, few.trans le, mem, eq⟩

theorem imp (h : SumOf S n g) (sub : ∀ c, S c → S' c) : SumOf S' n g :=
  let ⟨J, _, c, few, mem, eq⟩ := h
  ⟨J, _, c, few, fun j => sub _ (mem j), eq⟩

theorem comp {S' : (Ω' → F2) → Prop} (h : SumOf S n g) (φ : Ω' → Ω) (sub : ∀ c, S c → S' fun ω => c (φ ω)) :
    SumOf S' n fun ω => g (φ ω) := by
  obtain ⟨J, _, c, few, mem, rfl⟩ := h
  exact ⟨J, _, fun j ω => c j (φ ω), few, fun j => sub _ (mem j), funext fun ω => by simp only [Finset.sum_apply]⟩

theorem add (h : SumOf S n g) (h' : SumOf S n' g') : SumOf S (n + n') (g + g') := by
  obtain ⟨J, _, c, few, mem, rfl⟩ := h
  obtain ⟨J', _, c', few', mem', rfl⟩ := h'
  exact ⟨J ⊕ J', inferInstance, Sum.elim c c', by rw [Fintype.card_sum]; omega, fun j => j.casesOn mem mem',
    by rw [Fintype.sum_sum_type]; rfl⟩

theorem sum [Fintype ι] {g : ι → Ω → F2} (h : ∀ i, SumOf S n (g i)) : SumOf S (Fintype.card ι * n) (∑ i, g i) := by
  classical
  rw [← card_univ]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | insert i s hi ih => rw [sum_insert hi, card_insert_of_notMem hi, add_one_mul, add_comm _ n]; exact (h i).add ih

theorem mul (h : SumOf S n g) (h' : SumOf S' n' g') (closed : ∀ c c', S c → S' c' → S'' (c * c')) :
    SumOf S'' (n * n') (g * g') := by
  obtain ⟨J, _, c, few, mem, rfl⟩ := h
  obtain ⟨J', _, c', few', mem', rfl⟩ := h'
  exact ⟨J × J', inferInstance, fun j => c j.1 * c' j.2, by rw [Fintype.card_prod]; exact Nat.mul_le_mul few few',
    fun j => closed _ _ (mem _) (mem' _), by rw [Fintype.sum_prod_type, sum_mul_sum]⟩

end SumOf

/-- A measure of cost for functions. Costs add in products, and a sum of 2^j functions costs j more than one of them. -/
structure Filtration (Ω : Type) : Type where
  /-- The function costs at most a. -/
  At : (a : ℕ) → (Ω → F2) → Prop
  one : At 0 1
  mono {a b : ℕ} {g : Ω → F2} : At a g → a ≤ b → At b g
  mul {a b : ℕ} {g g' : Ω → F2} : At a g → At b g' → At (a + b) (g * g')
  sum {J : Type} [Fintype J] {a j : ℕ} {g : J → Ω → F2} : Fintype.card J ≤ 2 ^ j → (∀ i, At a (g i)) → At (a + j) (∑ i, g i)

namespace Filtration
variable (F : Filtration Ω)

theorem zero : F.At a 0 := by
  simpa using F.sum (J := Fin 0) (a := a) (j := 0) (g := Fin.elim0) (by simp) fun i => i.elim0

theorem add (h : F.At a g) (h' : F.At a g') : F.At (a + 1) (g + g') := by
  simpa using F.sum (J := Fin 2) (a := a) (j := 1) (g := fun i => if i = 0 then g else g') (by simp) fun i => by
    split <;> assumption

theorem prod (s : Finset ι) {g : ι → Ω → F2} (h : ∀ i ∈ s, F.At a (g i)) : F.At (#s * a) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact F.mono F.one (Nat.zero_le _)
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, add_one_mul, add_comm]
    exact F.mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The sums of 2^a functions in `S a`, where the numbers a add in products. -/
def ofProducts (S : ℕ → (Ω → F2) → Prop) (one : S 0 1) (mono : ∀ {a b g}, S a g → a ≤ b → S b g)
    (mul : ∀ {a b g g'}, S a g → S b g' → S (a + b) (g * g')) : Filtration Ω where
  At a := SumOf (S a) (2 ^ a)
  one := .single one
  mono h le := (h.imp fun _ hc => mono hc le).mono (Nat.pow_le_pow_right two_pos le)
  mul h h' := (h.mul h' fun _ _ => mul).mono (pow_add ..).ge
  sum few h := ((SumOf.sum h).imp fun _ hc => mono hc (Nat.le_add_right ..)).mono
    (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ few)

end Filtration

/-- A product of one function of each player. -/
def IsCylinder [Fintype ι] (see : ι → Ω → Y) (g : Ω → F2) : Prop :=
  ∃ φ : ι → Ω → F2, (∀ i, φ i ∈ Via (see i)) ∧ g = ∏ i, φ i

variable [Fintype ι] [Fintype ι'] {see : ι → Ω → Y}

theorem IsCylinder.one : IsCylinder see 1 := ⟨fun _ => 1, fun _ _ _ _ => rfl, prod_const_one.symm⟩

theorem IsCylinder.mul (h : IsCylinder see g) (h' : IsCylinder see g') : IsCylinder see (g * g') := by
  obtain ⟨φ, known, rfl⟩ := h
  obtain ⟨φ', known', rfl⟩ := h'
  exact ⟨fun i => φ i * φ' i, fun i => Via.mul_mem (known i) (known' i), prod_mul_distrib.symm⟩

theorem IsCylinder.of_player (i : ι) (h : g ∈ Via (see i)) : IsCylinder see g := by
  classical
  refine ⟨fun j => if j = i then g else 1, fun j => ?_, by simp⟩
  by_cases e : j = i
  · simpa [e] using h
  · simp only [e, ite_false]
    exact fun _ _ _ => rfl

/-- Substitution: each of the old players is replaced by a new one who sees at least as much. -/
theorem IsCylinder.comp {see' : ι' → Ω' → Y'} (h : IsCylinder see g) (φ : Ω' → Ω)
    (sees : ∀ i, ∃ i', ∀ ω ω', see' i' ω = see' i' ω' → see i (φ ω) = see i (φ ω')) : IsCylinder see' fun ω => g (φ ω) := by
  obtain ⟨ψ, known, rfl⟩ := h
  rw [show (fun ω => (∏ i, ψ i) (φ ω)) = ∏ i, fun ω => ψ i (φ ω) from funext fun ω => by simp only [Finset.prod_apply]]
  refine prod_induction _ (IsCylinder see') (fun _ _ => .mul) .one fun i _ => ?_
  obtain ⟨i', hi⟩ := sees i
  exact .of_player i' fun ω ω' e => known i _ _ (hi ω ω' e)

/-- Cost Λ means a sum of at most 2^Λ cylinder intersections. -/
def Cyl (see : ι → Ω → Y) : Filtration Ω := .ofProducts (fun _ => IsCylinder see) .one (fun h _ => h) .mul

theorem Cyl.comp {see' : ι' → Ω' → Y'} (h : (Cyl see).At a g) (φ : Ω' → Ω)
    (sees : ∀ i, ∃ i', ∀ ω ω', see' i' ω = see' i' ω' → see i (φ ω) = see i (φ ω')) : (Cyl see').At a fun ω => g (φ ω) :=
  SumOf.comp h φ fun _ hc => IsCylinder.comp hc φ sees

/-! ## Rows with short and long blocks -/

/-- There are T short blocks of f bits and T' long blocks of f' bits. -/
structure Layout : Type where
  (T f T' f' : ℕ)

/-- The short blocks and the long blocks. -/
abbrev Layout.Row (L : Layout) : Type := (Fin L.T → V L.f) × (Fin L.T' → V L.f')

variable {L : Layout} {A : Type}

/-- The player of a short block sees the address and the whole row except for that block. -/
def withoutShort (i : Fin L.T) (ω : A × L.Row) : A × L.Row := (ω.1, Function.update ω.2.1 i 0, ω.2.2)
/-- The same for a long block. -/
def withoutLong (i : Fin L.T') (ω : A × L.Row) : A × L.Row := (ω.1, ω.2.1, Function.update ω.2.2 i 0)

/-- The sums of functions that each ignore a long block. -/
def Lin (A : Type) (L : Layout) : Submodule F2 (A × L.Row → F2) := ⨆ i, Via (withoutLong i)

/-- A function of an address and a row is *simple* if it lies in Cyl(Λ) + Lin. -/
def IsSimple (Λ : ℕ) (g : A × L.Row → F2) : Prop := ∃ C, (Cyl withoutShort).At Λ C ∧ ∃ R ∈ Lin A L, g = C + R

end NearLinearGoldreich
