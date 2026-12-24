import DecodingToLWE.Attackers.UnarySize

/-! # The cells of a program as wires

A circuit holds a cell in unary: there is one wire for each possible value, and it says whether the cell has that value. A
program of polynomial cost meets only polynomially many values altogether, those of its input, its constants and its tables.
They form an *alphabet* `D`. This file gives small circuits for the operations on cells. -/

noncomputable section
namespace DecodingToLWE
open Classical Complexity Cryptography
variable {Z Z' X Y ι : Type} [Bits Z] [Bits Z'] {s t T : ℕ}

/-! ## Conditions -/

/-- A circuit with `s` gates decides the condition `P`. -/
def Decides (P : Z → Prop) (s : ℕ) : Prop := ∃ f : Z → F2, HasCirc f s ∧ ∀ z, P z ↔ f z = 1

namespace Decides
variable {P Q : Z → Prop}

theorem congr (h : Decides P s) (same : ∀ z, Q z ↔ P z) : Decides Q s := h.imp fun _ h => ⟨h.1, fun z => (same z).trans (h.2 z)⟩

theorem mono (h : Decides P s) (le : s ≤ t) : Decides P t := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem hasCirc {f : Z → F2} (h : Decides (f · = 1) s) : HasCirc f s :=
  let ⟨_, circuit, spec⟩ := h
  circuit.congr fun z => (by decide : ∀ a b : F2, (a = 1 ↔ b = 1) → a = b) _ _ (spec z)

theorem const (p : Prop) : Decides (fun _ : Z => p) s :=
  ⟨fun _ => if p then 1 else 0, (IsProj.const _).hasCirc, fun _ => by by_cases h : p <;> simp [h]⟩

theorem comp_proj (h : Decides P s) {π : Z' → Z} (hπ : IsProj π) : Decides (fun z => P (π z)) s :=
  let ⟨_, circuit, spec⟩ := h; ⟨_, circuit.comp_proj hπ, fun _ => spec _⟩

/-- One gate combines two conditions in any way. -/
theorem op (R : Prop → Prop → Prop) (hP : Decides P s) (hQ : Decides Q t) : Decides (fun z => R (P z) (Q z)) (s + t + 1) := by
  obtain ⟨f, hf, specP⟩ := hP
  obtain ⟨g, hg, specQ⟩ := hQ
  refine ⟨_, hf.op (fun a b => if R (a = 1) (b = 1) then 1 else 0) hg, fun z => ?_⟩
  by_cases h : R (f z = 1) (g z = 1) <;> simp [specP, specQ, h]

/-- A disjunction of conditions. -/
theorem any (S : Finset ι) {P : ι → Z → Prop} (h : ∀ i, Decides (P i) s) :
    Decides (fun z => ∃ i ∈ S, P i z) (S.card * (s + 1)) := by
  induction S using Finset.induction_on with
  | empty => exact (const False).congr (by simp)
  | insert i S new ih =>
    exact (((h i).op Or ih).congr (by simp)).mono (by rw [Finset.card_insert_of_notMem new, Nat.succ_mul]; omega)

/-- Any condition on a value in unary is a disjunction. -/
theorem of_unary [Fintype X] {v : Z → X} (h : ∀ x, Decides (v · = x) s) (P : X → Prop) :
    Decides (fun z => P (v z)) (Fintype.card X * (s + 1)) :=
  ((any (Finset.univ.filter P) h).congr (by simp)).mono (Nat.mul_le_mul_right _ (Finset.card_le_univ _))

/-- Comparing a value in binary with a constant. -/
theorem eq_const [Bits X] [Faithful X] {v : Z → X} (h : IsProj v) (x : X) : Decides (v · = x) (2 * len X) :=
  ⟨_, ((h.hasCirc (s := 0)).eqTest ((IsProj.const x).hasCirc (s := 0))).mono (by omega),
    fun z => by by_cases e : v z = x <;> simp [e]⟩

end Decides

/-! ## Alphabets -/

/-- A finite set of values that cells may hold. They may be of different types. -/
abbrev Alphabet := Finset (Σ A : Type, A)

variable {D : Alphabet}

/-- The values of the type `A` in an alphabet. -/
theorem Alphabet.exists_values (D : Alphabet) (A : Type) : ∃ S : Finset A, S.card ≤ D.card ∧ ∀ a, a ∈ S ↔ ⟨A, a⟩ ∈ D :=
  ⟨D.preimage (Sigma.mk (β := fun A => A) A) sigma_mk_injective.injOn,
    (Finset.card_preimage ..).trans_le (Finset.card_filter_le ..), fun _ => Finset.mem_preimage⟩

/-- Every cell of `x` holds a value from `D`. -/
def Spelt (D : Alphabet) : {X : Type} → [Layout X] → X → Prop
  | _, .atom A, a => ⟨A, a⟩ ∈ D
  | _, @Layout.prod _ _ _ _, p => Spelt D p.1 ∧ Spelt D p.2
  | _, @Layout.array _ _ _ _, v => ∀ i, Spelt D (v i)

/-- `P` holds for every alphabet that contains certain `n` values. -/
def WithValues (n : ℕ) (P : Alphabet → Prop) : Prop := ∃ E : Alphabet, E.card ≤ n ∧ ∀ D, E ⊆ D → P D

namespace WithValues
variable {P Q : Alphabet → Prop}

theorem none (h : ∀ D, P D) : WithValues s P := ⟨∅, s.zero_le, fun D _ => h D⟩

theorem mono (h : WithValues s P) (le : s ≤ t) (imp : ∀ D, P D → Q D) : WithValues t Q :=
  h.imp fun _ h => ⟨h.1.trans le, fun D sub => imp D (h.2 D sub)⟩

theorem and (hP : WithValues s P) (hQ : WithValues t Q) : WithValues (s + t) fun D => P D ∧ Q D :=
  let ⟨E, a, p⟩ := hP; let ⟨F, b, q⟩ := hQ
  ⟨E ∪ F, (Finset.card_union_le _ _).trans (Nat.add_le_add a b), fun D sub =>
    ⟨p D (Finset.subset_union_left.trans sub), q D (Finset.subset_union_right.trans sub)⟩⟩

theorem all [Fintype ι] {n : ι → ℕ} {P : ι → Alphabet → Prop} (h : ∀ i, WithValues (n i) (P i)) :
    WithValues (∑ i, n i) fun D => ∀ i, P i D := by
  choose E small spec using h
  exact ⟨Finset.univ.biUnion E, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => small i),
    fun D sub i => spec i D (Finset.biUnion_subset.1 sub i (Finset.mem_univ i))⟩

/-- A constant needs one value for each of its cells. -/
theorem spelt [l : Layout X] (x : X) : WithValues (cells X) (Spelt · x) := by
  induction l with
  | atom A => exact ⟨{⟨A, x⟩}, le_rfl, fun D sub => sub (Finset.mem_singleton_self _)⟩
  | prod _ _ a b => exact (a x.1).and (b x.2)
  | array ι A a =>
    have := Fintype.ofFinite ι
    exact (all fun i => a (x i)).mono (show _ ≤ Nat.card ι * cells A by simp) fun _ => id

end WithValues

/-! ## Values in unary -/

/-- The cells of `v z` take their values in `D`, and for each cell and each value a circuit with `s` gates decides from `z`
whether the cell has that value. For `s = 0` this says that `z` contains `v z` in unary. -/
def Unary (D : Alphabet) (s : ℕ) : {X : Type} → [Layout X] → (Z → X) → Prop
  | _, .atom A, v => (∀ z, ⟨A, v z⟩ ∈ D) ∧ ∀ a, Decides (v · = a) s
  | _, @Layout.prod _ _ _ _, v => Unary D s (fun z => (v z).1) ∧ Unary D s fun z => (v z).2
  | _, @Layout.array _ _ _ _, v => ∀ i, Unary D s fun z => v z i

namespace Unary

theorem comp_proj [l : Layout X] {v : Z → X} (h : Unary D s v) {π : Z' → Z} (hπ : IsProj π) :
    Unary D s fun z => v (π z) := by
  induction l with
  | atom => exact ⟨fun _ => h.1 _, fun a => (h.2 a).comp_proj hπ⟩
  | prod _ _ a b => exact ⟨a h.1, b h.2⟩
  | array _ _ a => exact fun i => a (h i)

/-- Comparing with a constant takes one gate for each cell. -/
theorem and_eq [l : Layout X] {v : Z → X} (h : Unary D 0 v) (x : X) {P : Z → Prop} (hP : Decides P s) :
    Decides (fun z => P z ∧ v z = x) (s + cells X) := by
  induction l generalizing P s with
  | atom => exact hP.op And (h.2 x)
  | prod _ _ a b =>
    exact ((b h.2 x.2 (a h.1 x.1 hP)).congr fun z => by rw [Prod.ext_iff, and_assoc]).mono (Nat.add_assoc _ _ _).le
  | array ι A a =>
    have := Fintype.ofFinite ι
    have some (S : Finset ι) : Decides (fun z => P z ∧ ∀ i ∈ S, v z i = x i) (s + S.card * cells A) := by
      induction S using Finset.induction_on with
      | empty => simpa using hP
      | insert i S new ih =>
        exact ((a (h i) (x i) ih).congr fun z => by simp only [Finset.mem_insert, forall_eq_or_imp]; tauto).mono
          (by rw [Finset.card_insert_of_notMem new, Nat.succ_mul]; omega)
    exact ((some Finset.univ).congr (by simp [funext_iff])).mono (show _ ≤ s + Nat.card ι * cells A by simp)

/-- A table, indexed by a value in unary. -/
theorem table [Fintype X] [l : Layout Y] {v : Z → X} (h : ∀ x, Decides (v · = x) s) {g : X → Y} (spelt : ∀ x, Spelt D (g x)) :
    Unary D (Fintype.card X * (s + 1)) fun z => g (v z) := by
  induction l with
  | atom => exact ⟨fun _ => spelt _, fun a => .of_unary h (g · = a)⟩
  | prod _ _ a b => exact ⟨a fun x => (spelt x).1, b fun x => (spelt x).2⟩
  | array _ _ a => exact fun i => a fun x => spelt x i

/-- Reading an array. Only the indices in the alphabet can occur. -/
theorem lookup [l : Layout Y] {v : ι → Z → Y} (entries : ∀ i, Unary D 0 (v i)) {k : Z → ι} (index : Unary D 0 k) :
    Unary D (D.card * 2) fun z => v (k z) z := by
  induction l with
  | atom =>
    obtain ⟨S, few, mem⟩ := D.exists_values ι
    refine ⟨fun z => (entries _).1 z, fun a => ?_⟩
    exact ((Decides.any S fun i => (index.2 i).op And ((entries i).2 a)).congr fun z =>
      ⟨fun h => ⟨_, (mem _).2 (index.1 z), rfl, h⟩, fun ⟨_, _, e, h⟩ => by subst e; exact h⟩).mono (Nat.mul_le_mul_right 2 few)
  | prod _ _ a b => exact ⟨a fun i => (entries i).1, b fun i => (entries i).2⟩
  | array _ _ a => exact fun j => a fun i => entries i j

end Unary

/-! ## Between binary and unary -/

namespace UnarySize
variable [Layout X] [Bits X]

theorem part_le [Fintype ι] (i : ι) (h : Fintype.card ι * (s + 1) ≤ T) : s ≤ T :=
  s.le_succ.trans ((Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨i⟩)).trans h)

theorem cells_le (h : UnarySize X s) : cells X ≤ s := by
  induction h with
  | cell A => exact Fintype.card_pos
  | prod _ _ a b => exact Nat.add_le_add a b
  | array ι _ a => exact Nat.mul_le_mul Nat.card_eq_fintype_card.le (a.trans (Nat.le_succ _))

/-- From binary to unary. -/
theorem unary (h : UnarySize X s) (size : s ≤ T) :
    WithValues s fun D => ∀ (Z : Type) [Bits Z] (v : Z → X), IsProj v → Unary D (2 * T) v := by
  induction h with
  | cell A short =>
    exact (WithValues.all fun a : A => .spelt a).mono (show ∑ _a : A, 1 ≤ _ by simp) fun D spelt Z _ v hv =>
      ⟨fun _ => spelt _, fun a => (Decides.eq_const hv a).mono (by omega)⟩
  | prod _ _ a b =>
    exact ((a (by omega)).and (b (by omega))).mono le_rfl fun D h Z _ v hv => ⟨h.1 Z _ hv.fst, h.2 Z _ hv.snd⟩
  | array ι _ a =>
    exact (WithValues.all fun i : ι => a (part_le i size)).mono (by simp [Nat.mul_succ]) fun D h Z _ v hv i =>
      h i Z _ ((IsProj.apply i).comp hv)

/-- From unary to binary. -/
theorem binary (h : UnarySize X s) (size : s ≤ T) {v : Z → X} (hv : Unary D 0 v) : HasCirc v (len X * T) := by
  refine HasCirc.of_bits fun j => ?_
  induction h with
  | cell A => exact (Decides.of_unary hv.2 (bit j · = 1)).hasCirc.mono (by omega)
  | prod _ _ a b => exact j.rec (a (by omega) hv.1) (b (by omega) hv.2)
  | array ι _ a => exact a (part_le j.1 size) (hv j.1) j.2

/-- A circuit turns any string into a valid code, and leaves valid codes as they are. -/
theorem repair (h : UnarySize X s) (size : s ≤ T) {r : Idx X → Z → F2} (wires : ∀ j, IsProj (r j)) :
    ∃ g : Z → X, (∀ j, HasCirc (fun z => bit j (g z)) (T * (2 * T + 1) + 1)) ∧ ∀ z x, (∀ j, r j z = bit j x) → g z = x := by
  induction h with
  | cell A short =>
    have a₀ : A := Classical.arbitrary A
    have valid := Decides.any Finset.univ fun a : A => Decides.eq_const (v := fun z j => r j z) (.pi wires) (bits a)
    refine ⟨fun z => if h : ∃ a : A, (r · z) = bits a then h.choose else a₀, fun j => ?_, fun z a spec => ?_⟩
    · refine ((valid.op (fun ok b => ok ∧ b ∨ ¬ok ∧ bit j a₀ = 1) (t := 0)
        ⟨r j, (wires j).hasCirc, fun _ => Iff.rfl⟩).congr fun z => ?_).hasCirc.mono
        (Nat.succ_le_succ (Nat.mul_le_mul size (by rw [len_fun, card_idx, len_F2]; omega)))
      by_cases h : ∃ a : A, (r · z) = bits a
      · have : r j z = bit j h.choose := congrFun h.choose_spec j
        simp [h, this]
      · simp [h]
    · have h : ∃ a : A, (r · z) = bits a := ⟨a, funext spec⟩
      exact (dite_eq_left h).trans (Faithful.inj (h.choose_spec.symm.trans (funext spec)))
  | prod _ _ a b =>
    obtain ⟨f, hf, specF⟩ := a (by omega) fun j => wires (.inl j)
    obtain ⟨g, hg, specG⟩ := b (by omega) fun j => wires (.inr j)
    exact ⟨fun z => (f z, g z), Sum.rec hf hg,
      fun z x h => Prod.ext (specF z _ fun j => h (.inl j)) (specG z _ fun j => h (.inr j))⟩
  | array ι _ a =>
    choose g hg spec using fun i : ι => a (part_le i size) fun j => wires ⟨i, j⟩
    exact ⟨fun z i => g i z, fun j => hg j.1 j.2, fun z x h => funext fun i => spec i z _ fun j => h ⟨i, j⟩⟩

end UnarySize
end DecodingToLWE
