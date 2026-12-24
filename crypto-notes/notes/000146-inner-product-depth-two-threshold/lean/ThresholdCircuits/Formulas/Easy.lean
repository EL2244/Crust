import ThresholdCircuits.Formulas.Basic

/-!
# Formulas of bounded depth

A property that can be written with `d` nested connectives and quantifiers, each ranging over at most `n` values, has a
formula whose size and degree are at most `(n + 8) ^ d`. The same goes for sums and products of integers. To use the
rules, state the goal with a generous numeral `d` and follow the shape of the expression.
-/

namespace ThresholdCircuits

open Finset

variable {Ω ι α : Type} {n d d' : ℕ}

/-- The function has a formula of depth about `d` and fan-in `n`. -/
structure Shallow (cells : Ω → ι → ℕ) (n d : ℕ) (f : Ω → ℤ) : Prop where
  cheap : Cheap cells ((n + 8) ^ d) ((n + 8) ^ d) f

open Classical in
/-- The property has a formula of depth about `d` and fan-in `n`. -/
structure Easy (cells : Ω → ι → ℕ) (n d : ℕ) (P : Ω → Prop) : Prop where
  shallow : Shallow cells n d fun ω => if P ω then 1 else 0

/-- Every bit of the word `a` is easy. -/
def EasyWord (cells : Ω → ι → ℕ) (n d : ℕ) (a : Ω → α → Bool) : Prop := ∀ i, Easy cells n d fun ω => a ω i = true

variable {cells : Ω → ι → ℕ} {f g : Ω → ℤ} {P Q : Ω → Prop} {a b : Ω → α → Bool}

namespace Shallow

/-- One more level of depth has room for `k` formulas. -/
theorem room {k : ℕ} (hk : k ≤ n + 7) (d : ℕ) : k * (n + 8) ^ d + 1 ≤ (n + 8) ^ (d + 1) := by
  have : 1 ≤ (n + 8) ^ d := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

theorem congr (h : Shallow cells n d f) (e : ∀ ω, g ω = f ω) : Shallow cells n d g := ⟨h.cheap.congr e⟩

theorem mono (h : Shallow cells n d f) (le : d ≤ d' := by omega) : Shallow cells n d' f :=
  have := Nat.pow_le_pow_right (show 0 < n + 8 by omega) le
  ⟨h.cheap.mono this this⟩

theorem const {c : ℤ} (hc : c.natAbs ≤ 7 := by decide) : Shallow cells n (d + 1) fun _ => c := by
  have := room (n := n) (k := 7) (by omega) d
  have : 1 ≤ (n + 8) ^ d := Nat.one_le_pow _ _ (by omega)
  exact ⟨_, (IsFormula.const c).mono (by omega) (by omega), fun _ => rfl⟩

theorem add (hf : Shallow cells n d f) (hg : Shallow cells n d g) : Shallow cells n (d + 1) fun ω => f ω + g ω :=
  have := room (n := n) (k := 2) (by omega) d
  ⟨(hf.cheap.add hg.cheap).mono (by omega) (by omega)⟩

theorem mul (hf : Shallow cells n d f) (hg : Shallow cells n d g) : Shallow cells n (d + 1) fun ω => f ω * g ω :=
  have := room (n := n) (k := 2) (by omega) d
  ⟨(hf.cheap.mul hg.cheap).mono (by omega) (by omega)⟩

theorem sum [Fintype α] (small : Fintype.card α ≤ n) {f : α → Ω → ℤ} (h : ∀ i, Shallow cells n d (f i)) :
    Shallow cells n (d + 1) fun ω => ∑ i, f i ω :=
  have := room (n := n) (k := 1) (by omega) d
  ⟨(Cheap.sum univ (fun i _ => (h i).cheap) (Nat.one_le_pow _ _ (by omega))).mono
    (room (small.trans (by omega)) d) (by omega)⟩

theorem prod [Fintype α] (small : Fintype.card α ≤ n) {f : α → Ω → ℤ} (h : ∀ i, Shallow cells n d (f i)) :
    Shallow cells n (d + 1) fun ω => ∏ i, f i ω :=
  have := room (n := n) (small.trans (by omega)) d
  ⟨(Cheap.prod_univ fun i => (h i).cheap).mono this this⟩

end Shallow

namespace Easy

theorem of_shallow (h : Shallow cells n d f) (yes : ∀ ω, P ω → f ω = 1) (no : ∀ ω, ¬P ω → f ω = 0) :
    Easy cells n d P :=
  ⟨h.congr fun ω => by by_cases p : P ω <;> simp [p, yes, no]⟩

theorem congr (h : Easy cells n d P) (e : ∀ ω, Q ω ↔ P ω) : Easy cells n d Q :=
  (funext fun ω => propext (e ω) : Q = P) ▸ h

theorem mono (h : Easy cells n d P) (le : d ≤ d' := by omega) : Easy cells n d' P := ⟨h.shallow.mono le⟩

theorem const {p : Prop} : Easy cells n (d + 1) fun _ => p := ⟨.const (by split_ifs <;> decide)⟩

/-- A bit that is stored in a cell. -/
theorem bit {b : Ω → Bool} (i : ι) (h : ∀ ω, cells ω i = (b ω).toNat) : Easy cells n (d + 1) fun ω => b ω = true := by
  have := Shallow.room (n := n) (k := 1) (by omega) d
  have : 1 ≤ (n + 8) ^ d := Nat.one_le_pow _ _ (by omega)
  exact of_shallow ⟨(Cheap.test cells i 1).mono (by omega) (by omega)⟩ (fun ω p => by simp [h, p])
    fun ω p => by simp [h, p]

theorem not (h : Easy cells n (d + 1) P) : Easy cells n (d + 3) fun ω => ¬P ω :=
  of_shallow (.add (.const (c := 1)) (.mul (.const (c := -1)) h.shallow)) (fun ω p => by simp [p])
    fun ω p => by simp [not_not.1 p]

theorem and (hP : Easy cells n d P) (hQ : Easy cells n d Q) : Easy cells n (d + 1) fun ω => P ω ∧ Q ω :=
  of_shallow (hP.shallow.mul hQ.shallow) (fun ω p => by simp [p]) fun ω p => by by_cases q : P ω <;> simp_all

theorem all [Fintype α] (small : Fintype.card α ≤ n) {P : α → Ω → Prop} (h : ∀ i, Easy cells n d (P i)) :
    Easy cells n (d + 1) fun ω => ∀ i, P i ω :=
  of_shallow (.prod small fun i => (h i).shallow) (fun ω p => by simp [p])
    fun _ p => (not_forall.1 p).elim fun i hi => prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem _root_.ThresholdCircuits.Shallow.ite [DecidablePred P] (hP : Easy cells n (d + 1) P)
    (hf : Shallow cells n (d + 1) f) (hg : Shallow cells n (d + 1) g) :
    Shallow cells n (d + 5) fun ω => if P ω then f ω else g ω :=
  ((hP.shallow.mul hf).mono.add (hP.not.shallow.mul hg.mono)).congr fun ω => by by_cases p : P ω <;> simp [p]

theorem or (hP : Easy cells n (d + 1) P) (hQ : Easy cells n (d + 1) Q) : Easy cells n (d + 6) fun ω => P ω ∨ Q ω :=
  (hP.not.and hQ.not).not.congr fun ω => by tauto

theorem imp (hP : Easy cells n (d + 1) P) (hQ : Easy cells n (d + 1) Q) : Easy cells n (d + 6) fun ω => P ω → Q ω :=
  ((hP.mono (d' := d + 3)).and hQ.not).not.congr fun ω => by tauto

theorem ex [Fintype α] (small : Fintype.card α ≤ n) {P : α → Ω → Prop} (h : ∀ i, Easy cells n (d + 1) (P i)) :
    Easy cells n (d + 6) fun ω => ∃ i, P i ω :=
  (all small fun i => (h i).not).not.congr fun ω => by simp

theorem eq {a b : Ω → Bool} (ha : Easy cells n (d + 1) (a · = true)) (hb : Easy cells n (d + 1) (b · = true)) :
    Easy cells n (d + 7) fun ω => a ω = b ω :=
  ((ha.imp hb).and (hb.imp ha)).congr fun ω => by cases a ω <;> cases b ω <;> simp

end Easy

/-- A numbering of the words with letters indexed by `α`. -/
noncomputable def wordKey [Fintype α] (a : α → Bool) : ℕ := Nat.ofBits fun i => a ((Fintype.equivFin α).symm i)

theorem testBit_wordKey [Fintype α] (a : α → Bool) (i : α) : (wordKey a).testBit (Fintype.equivFin α i) = a i := by
  simp [wordKey]

theorem wordKey_injective [Fintype α] : (wordKey (α := α)).Injective := fun a b e =>
  funext fun i => by rw [← testBit_wordKey a, e, testBit_wordKey]

/-- Two words are compared at the highest bit in which they differ. -/
theorem wordKey_lt_iff [Fintype α] (a b : α → Bool) : wordKey a < wordKey b ↔
    ∃ i, (¬a i = true ∧ b i = true) ∧ ∀ j, Fintype.equivFin α i < Fintype.equivFin α j → a j = b j := by
  have lt {a b : α → Bool} (i : α) (hi : ¬a i = true ∧ b i = true)
      (h : ∀ j, Fintype.equivFin α i < Fintype.equivFin α j → a j = b j) : wordKey a < wordKey b := by
    refine Nat.lt_of_testBit (Fintype.equivFin α i) (by simpa [testBit_wordKey] using hi.1)
      (by simpa [testBit_wordKey] using hi.2) fun j hj => ?_
    simp only [wordKey, Nat.testBit_ofBits]
    split_ifs
    exacts [h _ (by rw [Equiv.apply_symm_apply]; exact hj), rfl]
  refine ⟨fun h => ?_, fun ⟨i, hi, h⟩ => lt i hi h⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (mt (congrArg wordKey) h.ne)
  obtain ⟨i, hi, top⟩ := exists_max_image {i | a i ≠ b i} (Fintype.equivFin α) ⟨i₀, by simpa⟩
  have above (j) (hj : Fintype.equivFin α i < Fintype.equivFin α j) : a j = b j :=
    by_contra fun ne => not_le.2 hj (top j (by simpa))
  have : ¬(¬b i = true ∧ a i = true) := fun H => h.asymm (lt i H fun j hj => (above j hj).symm)
  have ne : a i ≠ b i := by simpa using hi
  exact ⟨i, by revert this ne; cases a i <;> cases b i <;> simp, above⟩

namespace EasyWord

theorem const {a : α → Bool} : EasyWord cells n (d + 1) fun _ => a := fun _ => .const

theorem ite [DecidablePred P] (hP : Easy cells n (d + 1) P) (ha : EasyWord cells n (d + 1) a)
    (hb : EasyWord cells n (d + 1) b) : EasyWord cells n (d + 5) fun ω => if P ω then a ω else b ω := fun i =>
  ⟨(Shallow.ite (P := P) hP (ha i).shallow (hb i).shallow).congr fun ω => by by_cases p : P ω <;> simp [p]⟩

variable [Fintype α] (small : Fintype.card α ≤ n) (ha : EasyWord cells n (d + 1) a) (hb : EasyWord cells n (d + 1) b)
include small ha hb

theorem eq : Easy cells n (d + 8) fun ω => a ω = b ω :=
  (Easy.all small fun i => (ha i).eq (hb i)).congr fun _ => funext_iff

theorem lt : Easy cells n (d + 19) fun ω => wordKey (a ω) < wordKey (b ω) := by
  simp only [wordKey_lt_iff]
  exact .ex small fun i => .and (.and (ha i).not.mono (hb i).mono) (.all small fun j => .imp .const ((ha j).eq (hb j)))

end EasyWord

end ThresholdCircuits
