import QuantumSponge.Circuit.Arrays

/-! # Computing with numbers that belong to items

Each item `k` has a row, and `Held e place f` says that a cheap array has the number `f k` in that row. A single number, a
`Scalar`, is held in every row. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable {P : Type} [Scale P] {X α ι : P → Type} [∀ p, Bits (α p)] (e : ∀ p, X p → α p) (place : ∀ p, X p → ι p → ℕ → Prop)

def Held (f : ∀ p, X p → ι p → ℕ) : Prop := ∃ a, Arr e a ∧ ∀ p x k, ∀ i ≤ rows p, place p x k i → a p x i = f p x k

open Classical in
/-- 1 for true and 0 for false. -/
def flag (Q : Prop) : ℕ := if Q then 1 else 0

theorem flag_eq (Q : Prop) [Decidable Q] : flag Q = if Q then 1 else 0 := by by_cases h : Q <;> simp [flag, h]

/-- A condition on the items is cheap to test. -/
structure Tested (Q : ∀ p, X p → ι p → Prop) : Prop where
  held : Held e place fun p x k => flag (Q p x k)

def everywhere (p : P) (_ : X p) (_ : Unit) (_ : ℕ) : Prop := True

/-- Item `i` is in row `i`. -/
def byIndex (p : P) (_ : X p) (k i : ℕ) : Prop := k = i

abbrev Scalar (g : ∀ p, X p → ℕ) : Prop := Held e everywhere fun p x _ => g p x

abbrev Test (Q : ∀ p, X p → Prop) : Prop := Tested e everywhere fun p x _ => Q p x

variable {e place} {f g h : ∀ p, X p → ι p → ℕ} {Q R : ∀ p, X p → ι p → Prop} {a : ∀ p, X p → ℕ → ℕ} {s : ∀ p, X p → ℕ} {w : P → ℕ}

theorem Arr.held (ha : Arr e a) : Held e byIndex a := ⟨a, ha, fun p x _ _ _ eq => congrArg (a p x) eq.symm⟩

namespace Held

theorem arr (h : Held e byIndex a) : Arr e a := h.elim fun _ h => h.1.congr fun p x i hi => h.2 p x i i hi rfl

theorem congrOn (hf : Held e place f) (eq : ∀ p x k i, place p x k i → f p x k = g p x k) : Held e place g :=
  hf.imp fun _ h => ⟨h.1, fun p x k i hi at' => (h.2 p x k i hi at').trans (eq p x k i at')⟩

theorem congr (hf : Held e place f) (eq : ∀ p x k, f p x k = g p x k) : Held e place g := hf.congrOn fun p x k _ _ => eq p x k

/-- A scalar is known to every item. -/
theorem spread (hs : Scalar e s) : Held e place fun p x _ => s p x :=
  Exists.imp (fun _ h => ⟨h.1, fun p x _ i hi _ => h.2 p x () i hi trivial⟩) hs

theorem const (c : P → ℕ) (hw : Narrow w) (fits : ∀ p, c p < 2 ^ w p) : Held e place fun p _ _ => c p :=
  ⟨_, .const (fun p _ => c p) hw fun p _ _ => fits p, fun _ _ _ _ _ _ => rfl⟩

theorem numeral (n : ℕ) : Held e place fun _ _ _ => n := const (fun _ => n) (narrow_const n) fun _ => Nat.lt_two_pow_self

theorem lastRow : Held e place fun p _ _ => rows p := const rows narrow_log rows_lt_two_pow

theorem op {o : ℕ → ℕ → ℕ → ℕ} (ho : WordOp o) : Held e place f → Held e place g → Held e place h →
    Held e place fun p x k => o (f p x k) (g p x k) (h p x k)
  | ⟨_, ha, ea⟩, ⟨_, hb, eb⟩, ⟨_, hc, ec⟩ =>
    ⟨_, .op ho ha hb hc, fun p x k i hi at' => by simp only [ea p x k i hi at', eb p x k i hi at', ec p x k i hi at']⟩

theorem add (hf : Held e place f) (hg : Held e place g) : Held e place fun p x k => f p x k + g p x k := op .add hf hg hg

theorem sub (hf : Held e place f) (hg : Held e place g) : Held e place fun p x k => f p x k - g p x k := op .sub hf hg hg

theorem le (hf : Held e place f) (hg : Held e place g) : Tested e place fun p x k => f p x k ≤ g p x k :=
  ⟨((numeral 1).sub (hf.sub hg)).congr fun _ _ _ => by rw [flag_eq]; split_ifs <;> omega⟩

theorem lt (hf : Held e place f) (hg : Held e place g) : Tested e place fun p x k => f p x k < g p x k := (hf.add (numeral 1)).le hg

theorem eq (hf : Held e place f) (hg : Held e place g) : Tested e place fun p x k => f p x k = g p x k :=
  ⟨(((numeral 1).sub (hf.sub hg)).sub (hg.sub hf)).congr fun _ _ _ => by rw [flag_eq]; split_ifs <;> omega⟩

end Held

namespace Tested

theorem congrOn (hQ : Tested e place Q) (iff : ∀ p x k i, place p x k i → (Q p x k ↔ R p x k)) : Tested e place R :=
  ⟨hQ.held.congrOn fun p x k i at' => congrArg flag (propext (iff p x k i at'))⟩

theorem congr (hQ : Tested e place Q) (iff : ∀ p x k, Q p x k ↔ R p x k) : Tested e place R := hQ.congrOn fun p x k _ _ => iff p x k

theorem spread {Q : ∀ p, X p → Prop} (hQ : Test e Q) : Tested e place fun p x _ => Q p x := ⟨hQ.held.spread⟩

theorem const (c : P → Prop) : Tested e place fun p _ _ => c p :=
  ⟨.const (fun p => flag (c p)) (narrow_const 1) fun p => by by_cases h : c p <;> simp [flag, h]⟩

theorem ite [∀ p x k, Decidable (Q p x k)] (hQ : Tested e place Q) (hf : Held e place f) (hg : Held e place g) :
    Held e place fun p x k => if Q p x k then f p x k else g p x k :=
  ((Held.op .replace hQ.held (.numeral 1) hf).add (.op .replace ((Held.numeral 1).sub hQ.held) (.numeral 1) hg)).congr
    fun p x k => by by_cases h : Q p x k <;> simp [flag, h]

theorem not (hQ : Tested e place Q) : Tested e place fun p x k => ¬Q p x k :=
  ⟨((Held.numeral 1).sub hQ.held).congr fun p x k => by by_cases h : Q p x k <;> simp [flag, h]⟩

theorem and (hQ : Tested e place Q) (hR : Tested e place R) : Tested e place fun p x k => Q p x k ∧ R p x k :=
  ⟨((hQ.held.add hR.held).sub (.numeral 1)).congr fun p x k => by by_cases h : Q p x k <;> by_cases h' : R p x k <;> simp [flag, h, h']⟩

theorem or (hQ : Tested e place Q) (hR : Tested e place R) : Tested e place fun p x k => Q p x k ∨ R p x k :=
  (hQ.not.and hR.not).not.congr fun _ _ _ => by tauto

theorem imp (hQ : Tested e place Q) (hR : Tested e place R) : Tested e place fun p x k => Q p x k → R p x k :=
  (hQ.not.or hR).congr fun _ _ _ => imp_iff_not_or.symm

/-- A fixed number of conditions. -/
theorem all {S : ℕ → ∀ p, X p → ι p → Prop} (h : ∀ i, Tested e place (S i)) : ∀ n, Tested e place fun p x k => ∀ i < n, S i p x k
  | 0 => (const fun _ => True).congr (by simp)
  | n + 1 => ((all h n).and (h n)).congr fun _ _ _ => Nat.forall_lt_succ_right.symm

end Tested

/-! ## Passes over all rows -/

namespace Held

theorem prefixSums (ha : Held e byIndex a) : Held e byIndex fun p x i => ∑ j ∈ range i, a p x j :=
  (Arr.scan .add (numeral 0).arr ha.arr ha.arr (fun _ _ => sum_range_zero _) fun _ _ _ _ => sum_range_succ _ _).held

theorem last (ha : Held e byIndex a) : Scalar e fun p x => a p x (rows p) :=
  ⟨_, ha.arr.reindex (fun p _ => rows p) fun _ _ => le_rfl, fun _ _ _ _ _ _ => rfl⟩

theorem total (ha : Held e byIndex a) : Scalar e fun p x => ∑ j ∈ range (rows p + 1), a p x j :=
  (ha.prefixSums.add ha).last.congr fun _ _ _ => (sum_range_succ _ _).symm

/-- To read one row, pass over all of them. -/
theorem lookup (ha : Held e byIndex a) (hs : Scalar e s) (le : ∀ p x, s p x ≤ rows p) : Scalar e fun p x => a p x (s p x) :=
  ((Arr.index.held.eq hs.spread).ite ha (numeral 0)).total.congr fun p x _ =>
    (sum_ite_eq' _ _ _).trans (ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (le p x))))

theorem word (hs : Scalar e s) (w : P → ℕ) : Cheap e fun p x => bin (w p) (s p x) := by
  obtain ⟨a, ha, eq⟩ := hs
  exact ((ha.words w).wire (fun _ y => y 0) fun _ => .apply 0).congr fun p x => congrArg _ (eq p x () 0 (Nat.zero_le _) trivial)

/-- A scalar can also be computed from any data from which `e` can. -/
theorem via {Y β : P → Type} [∀ p, Bits (β p)] {e' : ∀ p, Y p → β p} (hs : Scalar e s) (u : ∀ p, Y p → X p)
    (hu : Cheap e' fun p y => e p (u p y)) : Scalar e' fun p y => s p (u p y) := by
  obtain ⟨a, ha, eq⟩ := hs
  exact ⟨fun p y => a p (u p y), ⟨ha.narrow.imp fun _ h => ⟨h.1, fun p _ => h.2 p _⟩, fun w => hu.trans ((ha.words w).comap u)⟩,
    fun p _ => eq p _⟩

theorem cheap {f : ∀ p, X p → Word (w p)} (hs : Scalar e fun p x => num (f p x)) : Cheap e f :=
  (hs.word w).congr fun _ _ => bin_num _

end Held

/-! ## Conditions on the rows -/

namespace Tested
variable {Q : ∀ p, X p → ℕ → Prop}

/-- A condition that is fixed when the circuit is built. -/
theorem table (c : P → ℕ → Prop) : Tested e byIndex fun p _ i => c p i :=
  ⟨(Arr.const (fun p i => flag (c p i)) (narrow_const 1) fun p i _ => by by_cases h : c p i <;> simp [flag, h]).held⟩

theorem lookup (hQ : Tested e byIndex Q) (hs : Scalar e s) (le : ∀ p x, s p x ≤ rows p) : Test e fun p x => Q p x (s p x) :=
  ⟨hQ.held.lookup hs le⟩

theorem allRows (hQ : Tested e byIndex Q) : Test e fun p x => ∀ i ≤ rows p, Q p x i :=
  (hQ.not.held.total.eq (.numeral 0)).congr fun _ _ _ => by simp [flag, Nat.lt_succ_iff]

/-- If at most one row passes a test, then that row can be found. -/
theorem find (hQ : Tested e byIndex Q) (unique : ∀ p x i j, Q p x i → Q p x j → i = j) :
    ∃ s, Scalar e s ∧ (∀ p x, s p x ≤ rows p) ∧ ∀ p x, ∀ i ≤ rows p, Q p x i → s p x = i := by
  classical
  have sum := (hQ.ite Arr.index.held (.numeral 0)).total
  refine ⟨fun p x => min (∑ j ∈ range (rows p + 1), if Q p x j then j else 0) (rows p),
    (sum.sub (sum.sub .lastRow)).congr fun _ _ _ => Nat.sub_sub_eq_min _ _, fun _ _ => min_le_right _ _, fun p x i hi yes => ?_⟩
  beta_reduce
  rw [sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi)) fun j _ ne => ite_eq_right fun h => ne (unique p x j i h yes), ite_eq_left yes]
  omega

end Tested

/-! ## From bits to numbers, and back -/

theorem Cheap.scalar {f : ∀ p, X p → Word (w p)} (hf : Cheap e f) (hw : Narrow w) : Scalar e fun p x => num (f p x) :=
  ⟨_, .ofWords (f := fun p x _ => f p x) hw (hf.wire (fun p y (_ : Fin (rows p + 1)) => y) fun _ => .pi fun _ => .id),
    fun _ _ _ _ _ _ => rfl⟩

theorem Cheap.lookup {f : ∀ p, X p → ℕ → Word (w p)} (hf : Cheap e fun p x (i : Fin (rows p + 1)) => f p x i) (hw : Narrow w)
    (hs : Scalar e s) (le : ∀ p x, s p x ≤ rows p) : Cheap e fun p x => f p x (s p x) := ((Arr.ofWords hw hf).held.lookup hs le).cheap

theorem Cheap.testEq {f g : ∀ p, X p → Word (w p)} (hw : Narrow w) (hf : Cheap e f) (hg : Cheap e g) : Test e fun p x => f p x = g p x :=
  ((hf.scalar hw).eq (hg.scalar hw)).congr fun _ _ _ => num_injective.eq_iff

theorem Cheap.test {d : ∀ p, X p → Bool} (hd : Cheap e d) : Test e fun p x => d p x = true :=
  (Cheap.testEq (narrow_const 1) (hd.wire (fun _ b (_ : Fin 1) => F2.ofBool b) fun _ => by fun_prop)
    (.const fun _ _ => 1)).congr fun p x _ => by simp [funext_iff]

/-- Each row can look at one bit. -/
theorem Cheap.testBits {β : P → Type} [∀ p, Bits (β p)] {f : ∀ p, X p → β p} (hf : Cheap e f) (u : ∀ p, β p → ℕ → Bit)
    (hu : ∀ p i, IsProj (u p · i)) : Tested e byIndex fun p x i => u p (f p x) i = 1 :=
  have bits := Arr.ofWords (f := fun p x i _ => u p (f p x) i) (narrow_const 1)
    (hf.wire (fun p y (i : Fin (rows p + 1)) (_ : Fin 1) => u p y i) fun p => .pi fun i => .pi fun _ => hu p i)
  (bits.held.eq (.numeral (num (1 : Word 1)))).congr fun _ _ _ => num_injective.eq_iff.trans (by simp [funext_iff])

theorem Tested.bits {Q : ∀ p, X p → ℕ → Prop} [∀ p x i, Decidable (Q p x i)] (hQ : Tested e byIndex Q) :
    Cheap e fun p x (i : Fin (rows p + 1)) => (if Q p x i then 1 else 0 : Bit) :=
  ((hQ.held.arr.words fun _ => 1).wire (fun p y (i : Fin (rows p + 1)) => y i 0) fun _ => by fun_prop).congr
    fun p x => funext fun i => by by_cases h : Q p x i <;> simp [bin, binDigit, flag, h]

theorem Tested.bool {Q : ∀ p, X p → Prop} [∀ p x, Decidable (Q p x)] (hQ : Test e Q) : Cheap e fun p x => decide (Q p x) :=
  ((hQ.held.word fun _ => 1).wire (fun _ y => F2.toBool (y 0)) fun _ => by fun_prop).congr fun p x => by
    by_cases h : Q p x <;> simp [bin, binDigit, flag, h, F2.toBool]

/-- A choice between two words. -/
theorem Tested.choose {Q : ∀ p, X p → Prop} [∀ p x, Decidable (Q p x)] {f g : ∀ p, X p → Word (w p)} (hQ : Test e Q) (hw : Narrow w)
    (hf : Cheap e f) (hg : Cheap e g) : Cheap e fun p x => if Q p x then f p x else g p x :=
  ((hQ.ite (hf.scalar hw) (hg.scalar hw)).congr fun _ _ _ => (apply_ite num _ _ _).symm).cheap

/-- A number that depends on a bit is computed for both of its values. -/
theorem Tested.choice {s : Bool → ∀ p, X p → ℕ} {d : ∀ p, X p → Bool} (hd : Test e fun p x => d p x = true) (h : ∀ v, Scalar e (s v)) :
    Scalar e fun p x => s (d p x) p x := (hd.ite (h true) (h false)).congr fun p x _ => by by_cases h : d p x = true <;> simp [h]

end QuantumSponge.Circuit
