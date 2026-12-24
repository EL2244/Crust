import Vrf.Symmetric.Rows.Statement.AesRows
/-! # One relation for ring maps and for degrees -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Vole Polynomial
/-- A relation between two rings, graded by degree. -/
structure Lr (A B : Type) [CommRing A] [CommRing B] where
  r : ℕ → A → B → Prop
  (zero : ∀ d, r d 0 0) (one : r 0 1 1) (mono : ∀ {d e a b}, r d a b → d ≤ e → r e a b)
  (add : ∀ {d a b a' b'}, r d a b → r d a' b' → r d (a + a') (b + b'))
  (mul : ∀ {d e a b a' b'}, r d a b → r e a' b' → r (d + e) (a * a') (b * b'))
variable {A B : Type} [CommRing A] [CommRing B] (L : Lr A B) {d e D : ℕ}
namespace Lr
def hom (f : A →+* B) : Lr A B :=
  ⟨fun _ a b => f a = b, fun _ => map_zero f, map_one f, fun h _ => h, fun h h' => by rw [map_add, h, h'], fun h h' => by rw [map_mul, h, h']⟩
def deg {K : Type} [Field K] (e : ℕ) : Lr K[X] K[X] :=
  ⟨fun d a _ => a.natDegree ≤ d * e, by simp, by simp, fun h l => h.trans (Nat.mul_le_mul_right _ l),
    fun h h' => natDegree_add_le_of_degree_le h h', fun h h' => natDegree_mul_le.trans (by rw [add_mul]; omega)⟩
abbrev v {ι : Type} (d : ℕ) (x : ι → A) (y : ι → B) : Prop := ∀ i, L.r d (x i) (y i)
abbrev s {κ : Type} (d : ℕ) (x : κ → Byte A) (y : κ → Byte B) : Prop := ∀ i, L.v d (x i) (y i)
abbrev l (d : ℕ) := List.Forall₂ (L.r d)
variable {L}
theorem sum {ι : Type} (S : Finset ι) {f g} (h : L.v d f g) : L.r d (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact L.zero _
  | insert _ _ n ih => rw [Finset.sum_insert n, Finset.sum_insert n]; exact L.add (h _) ih
theorem ite {c : Prop} [Decidable c] {a b a' b'} (h : L.r d a b) (h' : L.r d a' b') : L.r d (if c then a else a') (if c then b else b') := by
  split <;> assumption
theorem bit [Algebra F2 A] [Algebra F2 B] (c : F2) : L.r d (algebraMap F2 A c) (algebraMap F2 B c) := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
  · simpa using L.zero d
  · simpa using L.mono L.one d.zero_le
variable {x x' : Byte A} {y y' : Byte B}
theorem const (c) : L.v d (const c) (const c) := fun _ => ite (L.mono L.one d.zero_le) (L.zero _)
theorem vadd (h : L.v d x y) (h' : L.v d x' y') : L.v d (x + x') (y + y') := fun i => L.add (h i) (h' i)
theorem vmono (h : L.v d x y) (l : d ≤ e) : L.v e x y := fun i => L.mono (h i) l
theorem lin (f) (h : L.v d x y) : L.v d (lin f x) (lin f y) := fun _ => sum _ fun j => ite (h j) (L.zero _)
theorem bmul (h : L.v d x y) (h' : L.v e x' y') : L.v (d + e) (bmul x x') (bmul y y') :=
  fun _ => sum _ fun i => sum _ fun j => ite (L.mul (h i) (h' j)) (L.zero _)
theorem frob (n) (h : L.v d x y) : L.v d (frob n x) (frob n y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih (lin _ h)
theorem binv (h : L.v d x y) : L.v (7 * d) (binv x) (binv y) :=
  have h3 := bmul h (frob 1 h)
  vmono (frob 1 (bmul (bmul h3 (frob 2 h3)) (frob 4 (bmul h (frob 1 h3))))) (by omega)
theorem half (h : L.v d x y) (h' : L.v e x' y') : L.v (d + e) (half x x') (half y y') := vadd (bmul (frob 1 h) h') (vmono h (by omega))
theorem ofFn {n} {f : Fin n → A} {g} (h : L.v d f g) : L.l d (List.ofFn f) (List.ofFn g) :=
  List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simpa using h _⟩
theorem append {a b a' b'} (h : L.l d a b) (h' : L.l d a' b') : L.l d (a ++ a') (b ++ b') := List.rel_append h h'
theorem flat {n} {f : Fin n → List A} {g} (h : ∀ i, L.l d (f i) (g i)) : L.l d (flat f) (flat g) :=
  List.rel_flatten (List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simpa using h _⟩)
theorem pair (h : L.v d x y) (h' : L.v e x' y') (l : d + e ≤ D) : L.l D (pair x x') (pair y y') :=
  append (ofFn (vmono (half h h') l)) (ofFn (vmono (half h' h) (by omega)))
theorem hinted {u u'} (h : L.v d x y) (h' : L.v 1 u u') : L.v (d + 1) (hinted x u) (hinted y u') :=
  bmul (frob 4 h) fun _ => sum _ fun j => ite (h' j) (L.zero _)
theorem getD {a b} (h : L.l d a b) (n) : L.r d (a.getD n 0) (b.getD n 0) := by
  induction h generalizing n with
  | nil => exact L.zero _
  | cons h _ ih => cases n; exacts [h, ih _]
theorem vsum {ι : Type} (S : Finset ι) {f : ι → Byte A} {g} (h : L.s d f g) : L.v d (∑ i ∈ S, f i) (∑ i ∈ S, g i) := fun o => by
  rw [Finset.sum_apply, Finset.sum_apply]; exact sum _ fun i => h i o
variable {w : ℕ → A} {w' : ℕ → B} {k : ℕ → State A} {k' : ℕ → State B} {R : ℕ} {z : State A} {z' : State B}
theorem grid (h : L.v d w w') (a n m) : ∀ i, L.v d (grid w a n m i) (grid w' a n m i) := fun _ _ => h _
theorem wire {n} {x : Fin n → A} {y} (h : L.v d x y) : L.v d (wire x) (wire y) := fun i => by
  unfold Aes.wire; split; exacts [h _, L.zero _]
theorem known [Algebra F2 A] [Algebra F2 B] (b) : L.s d (known b) (known b) := grid (wire fun _ => bit _) _ _ _
theorem mix (c) (h : L.s d z z') : L.s d (mix c z) (mix c z') := fun _ => vsum _ fun _ => lin _ (h _)
theorem sadd {κ} {x x' : κ → Byte A} {y y'} (h : L.s d x y) (h' : L.s d x' y') : L.s d (x + x') (y + y') := fun i => vadd (h i) (h' i)
theorem site {κ} {c : Prop} [Decidable c] {x x' : κ → Byte A} {y y'} (h : L.s d x y) (h' : L.s d x' y') :
    L.s d (if c then x else x') (if c then y else y') := by split <;> assumption
theorem words (n) {key key' inv inv'} (h : L.v 1 key key') (hi : ∀ j t t', L.s 1 (inv j t) (inv' j t')) (i) :
    L.s 1 (words n key inv i) (words n key' inv' i) := by
  induction i using Nat.strong_induction_on with | _ i ih =>
  rw [Aes.words, Aes.words.eq_1 n key']
  split
  · exact grid h _ _ _
  · refine sadd (ih (i - n) (by omega)) (site (fun b => vadd (vadd (lin _ (hi _ _ _ b)) (const _)) ?_) (ih (i - 1) (by omega)))
    split; exacts [const _, fun _ => L.zero _]
theorem wiredKeys {key key'} (hw : L.v 1 w w') (h : L.v 1 key key') (a r) : L.s 1 (wiredKeys w key a r) (wiredKeys w' key' a r) :=
  fun _ => words 4 (inv := fun j _ => Aes.grid w (a + 32 * j) 4 8) (inv' := fun j _ => Aes.grid w' (a + 32 * j) 4 8) h (fun _ _ _ => grid hw _ _ _) _ _
theorem keyChecks {key key'} (hw : L.v 1 w w') (h : L.v 1 key key') (a) : L.l 2 (keyChecks w key a) (keyChecks w' key' a) :=
  flat fun _ => flat fun _ => pair (wiredKeys hw h _ _ _) (grid hw _ _ _ _) le_rfl
variable (hk : ∀ r, L.s 1 (k r) (k' r)) (hw : L.v 1 w w')
include hk
theorem up (r) (h : L.s d z z') (l : 1 ≤ d) : L.s d (up k R r z) (up k' R r z') :=
  sadd (sadd (site (fun _ => lin _ (h _)) (mix _ fun _ => lin _ (h _))) fun _ => const _) fun i => vmono (hk _ i) l
theorem down (r) (h : L.s d z z') (l : 1 ≤ d) : L.s d (down k R r z) (down k' R r z') :=
  have : L.s d (z + (fun _ => Aes.const 0x63) + k (r + 1)) (z' + (fun _ => Aes.const 0x63) + k' (r + 1)) :=
    sadd (sadd h fun _ => const 0x63) fun i => vmono (hk (r + 1) i) l
  fun i => lin (fun x => Faest.pmod (Faest.clmul x 0x4a) 0x101) (site (c := r + 1 = R) this (mix ![14, 11, 13, 9] this) (13 * i))
end Lr
/-- The degree after the layers, from degree d. -/
def grown : List Bool → ℕ → ℕ | [], d => d | false :: l, d => grown l (7 * d) | true :: l, d => grown l (d + 1)
def Fits (D : ℕ) : List Bool → ℕ → Prop | [], _ => True | false :: l, d => Fits D l (7 * d) | true :: l, d => 2 * d + 1 ≤ D ∧ Fits D l (d + 1)
def Step.Fits (D : ℕ) (p : Step) : Prop := Aes.Fits D p.before 1 ∧ grown p.before 1 + (if p.after then 7 else 1) ≤ D
namespace Lr
variable {L} {w : ℕ → A} {w' : ℕ → B} {k : ℕ → State A} {k' : ℕ → State B} {R : ℕ} {z : State A} {z' : State B}
  (hk : ∀ r, L.s 1 (k r) (k' r)) (hw : L.v 1 w w')
include hk hw
theorem layers (l) (h : L.s d z z') (p : 1 ≤ d) (f : Fits D l d) (r n) :
    L.s (grown l d) (layers k R w l z r n).1 (layers k' R w' l z' r n).1 ∧ L.l D (layers k R w l z r n).2 (layers k' R w' l z' r n).2 := by
  induction l generalizing d z z' r n with
  | nil => exact ⟨h, .nil⟩
  | cons b l ih =>
    cases b
    · exact ih (up hk r (fun i => binv (h i)) (by omega)) (by omega) f _ _
    · have v := fun i => hinted (h i) (grid hw n 16 4 i)
      have := ih (up (R := R) hk r v (by omega)) (by omega) f.2 (r + 1) (n + 64)
      exact ⟨this.1, append (flat fun i => ofFn (vmono (half (h i) (v i)) (by have := f.1; omega))) this.2⟩
theorem encrypt {a b} (ha : Option.Rel (L.s 1) a b) (l) (f : ∀ p ∈ l, p.Fits D) (h : L.s 1 z z') (r n) :
    L.s 1 (encrypt k R w a l z r n).1 (encrypt k' R w' b l z' r n).1 ∧ L.l D (encrypt k R w a l z r n).2 (encrypt k' R w' b l z' r n).2 := by
  induction l generalizing z z' r n with
  | nil => exact ⟨h, .nil⟩
  | cons p l ih =>
    have e : (a.filter fun _ => r + p.len = R).isSome = (b.filter fun _ => r + p.len = R).isSome ∧
        L.s 1 ((a.filter fun _ => r + p.len = R).getD (Aes.grid w n 16 8)) ((b.filter fun _ => r + p.len = R).getD (Aes.grid w' n 16 8)) := by
      cases ha with
      | none => exact ⟨rfl, grid hw _ _ _⟩
      | some h => by_cases c : r + p.len = R <;> simp only [Option.filter, c, decide_true, decide_false] <;> first | exact ⟨rfl, h⟩ | exact ⟨rfl, grid hw _ _ _⟩
    have fp := f p List.mem_cons_self
    simp only [Aes.encrypt, e.1]
    have y := fun n => layers (R := R) hk hw p.before h le_rfl fp.1 r n
    have ih := fun n => ih (fun q hq => f q (List.mem_cons_of_mem _ hq)) e.2 (r + p.len) n
    refine ⟨(ih _).1, append (append (y _).2 (flat fun i => pair ((y _).1 i) (down hk _ (d := if p.after then 7 else 1) ?_ ?_ i) fp.2)) (ih _).2⟩
    · split
      · exact fun i => binv (down hk _ e.2 le_rfl i)
      · exact e.2
    · split <;> omega
end Lr
end Vrf.Symmetric.Rows.Aes
