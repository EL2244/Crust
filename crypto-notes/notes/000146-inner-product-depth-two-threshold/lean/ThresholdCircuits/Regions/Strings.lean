import ThresholdCircuits.Regions.Tokens
import ThresholdCircuits.Formulas.Basic

/-!
# Formulas that read strings

Once the lengths of some strings are fixed, each letter sits in known cells, and a formula can read the strings letter
by letter. Guessing the lengths costs the formula size but no degree. So its degree depends only on how long the strings
really are, and not on how long they might be.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {A Ω Ω' ι ι' κ : Type} {B N n n' s s' m m' : ℕ}

/-- A token is stored one bit to a cell. -/
def bitCode (N : ℕ) : Code (Bits N) := ⟨N, 2, (Equiv.refl _).arrowCongr finTwoEquiv.symm⟩

/-- A token is stored in a single cell. -/
def wordCode (N : ℕ) : Code (Bits N) := ⟨1, 2 ^ N, Fintype.equivOfCardEq (by simp)⟩

/-- `g` is the content of a cell, or a constant. -/
def IsCell (cells : Ω → ι → ℕ) (g : Ω → ℕ) : Prop := (∃ j, ∀ ω, g ω = cells ω j) ∨ ∃ a, ∀ ω, g ω = a

/-- The letter `a` is stored in cells. -/
def IsLetter (code : Code A) (cells : Ω → ι → ℕ) (a : Ω → A) : Prop := ∀ k, IsCell cells fun ω => code.equiv (a ω) k

/-- A string of a known length is stored in cells. -/
inductive IsString (code : Code A) (cells : Ω → ι → ℕ) : ℕ → (Ω → List A) → Prop
  | nil : IsString code cells 0 fun _ => []
  | cons {n a l} : IsLetter code cells a → IsString code cells n l → IsString code cells (n + 1) fun ω => a ω :: l ω

/-- `f` has a formula of size `s` and degree `m`, wherever its input `ω` and its strings are stored. -/
def CheapOnStrings (code : Code A) (cells : Ω → ι → ℕ) (s m : ℕ) (f : Ω → (κ → List A) → ℤ) : Prop :=
  ∀ (Ω' ι' : Type) (cells' : Ω' → ι' → ℕ) (φ : Ω' → Ω) (z : κ → Ω' → List A),
    (∀ i, IsCell cells' fun ω => cells (φ ω) i) → (∀ k, ∃ n, IsString code cells' n (z k)) →
      Cheap cells' s m fun ω => f (φ ω) (z · ω)

/-- The size of a formula that compares two letters. -/
def Code.compare (code : Code A) : ℕ := code.length * (code.base * (code.base + code.base) + 1) + 1

/-- Size `s` and degree `m` are enough to compare two letters, or to sum over one. -/
structure Code.CostsAtMost (code : Code A) (s m : ℕ) : Prop where
  size : code.compare + code.length * code.base ≤ s
  degree : code.length * 2 + 1 ≤ m

variable {code : Code A} {cells : Ω → ι → ℕ} {cells' : Ω' → ι' → ℕ} {l l' : Ω → List A}

theorem Code.CostsAtMost.mono (h : code.CostsAtMost s m) (hs : s ≤ s') (hm : m ≤ m') : code.CostsAtMost s' m' :=
  ⟨h.size.trans hs, h.degree.trans hm⟩

theorem Code.CostsAtMost.size_pos (h : code.CostsAtMost s m) : 0 < s := (le_add_right le_add_self).trans h.size

theorem Code.CostsAtMost.degree_pos (h : code.CostsAtMost s m) : 0 < m := le_add_self.trans h.degree

/-! ## Letters -/

theorem IsCell.comp {g : Ω → ℕ} {φ : Ω' → Ω} (h : IsCell cells g) (hφ : ∀ i, IsCell cells' fun ω => cells (φ ω) i) :
    IsCell cells' fun ω => g (φ ω) := by
  obtain ⟨j, e⟩ | ⟨a, e⟩ := h
  exacts [by simpa only [e] using hφ j, .inr ⟨a, fun _ => e _⟩]

theorem IsLetter.const (a : A) : IsLetter code cells fun _ => a := fun _ => .inr ⟨_, fun _ => rfl⟩

/-- Two letters are compared cell by cell. -/
theorem IsLetter.eq [DecidableEq A] {a b : Ω → A} (ha : IsLetter code cells a) (hb : IsLetter code cells b) :
    Cheap cells code.compare (code.length * 2 + 1) fun ω => if a ω = b ω then 1 else 0 := by
  have test {a : Ω → A} (ha : IsLetter code cells a) (k) (x : Fin code.base) :=
    ((Cheap.test (fun (a : A) k => (code.equiv a k : ℕ)) k x).comp (cells' := cells) a ha).mono x.2 le_rfl
  refine ((Cheap.prod_univ fun k => Cheap.sum univ fun x _ => (test ha k x).mul (test hb k x)).mono
    (by simp [Code.compare]) (by simp)).congr fun ω => ?_
  simp only [Fin.val_inj, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, Fintype.prod_boole, ← funext_iff,
    code.equiv.injective.eq_iff]

/-! ## Strings -/

namespace IsString

theorem length (h : IsString code cells n l) (ω : Ω) : (l ω).length = n := by induction h <;> simp [*]

theorem comp {φ : Ω' → Ω} (h : IsString code cells n l) (hφ : ∀ i, IsCell cells' fun ω => cells (φ ω) i) :
    IsString code cells' n fun ω => l (φ ω) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (fun k => (ha k).comp hφ) ih

theorem append (h : IsString code cells n l) (h' : IsString code cells n' l') :
    IsString code cells (n' + n) fun ω => l ω ++ l' ω := by
  induction h with
  | nil => exact h'
  | cons ha _ ih => exact .cons ha ih

theorem ofFn {a : Fin n → Ω → A} (h : ∀ t, IsLetter code cells (a t)) :
    IsString code cells n fun ω => List.ofFn (a · ω) := by
  induction n with
  | zero => simpa using nil
  | succ n ih => simpa only [List.ofFn_succ] using cons (h 0) (ih fun t => h t.succ)

theorem getD (h : IsString code cells n l) (t : ℕ) (a : A) : IsLetter code cells fun ω => (l ω).getD t a := by
  induction h generalizing t with
  | nil => exact .const a
  | cons ha _ ih => cases t; exacts [ha, ih _]

/-- Packing is free, since the lengths are known. -/
protected theorem pack [Fintype κ] {code : Code (Bits N)} {x : κ → Ω → List (Bits N)}
    (h : ∀ k, ∃ n, IsString code cells n (x k)) : ∃ n, IsString code cells n fun ω => pack (x · ω) := by
  unfold pack
  induction (univ : Finset κ).toList with
  | nil => exact ⟨0, .nil⟩
  | cons k ks ih =>
    obtain ⟨a, hk⟩ := h k
    obtain ⟨b, ih⟩ := ih
    refine ⟨b + a + 1, ?_⟩
    simpa only [List.flatMap_cons, List.cons_append, hk.length] using cons (.const (numeral N a)) (hk.append ih)

/-- Two strings are compared letter by letter. It is enough that one of them is short. -/
theorem eq [DecidableEq A] {ℓ : ℕ} (h : IsString code cells n l) (h' : IsString code cells n' l')
    (short : ∀ ω, (l ω).length ≤ ℓ) :
    Cheap cells (ℓ * code.compare + 1) (ℓ * (code.length * 2 + 1) + 1) fun ω => if l ω = l' ω then 1 else 0 := by
  by_cases le : n ≤ ℓ
  swap
  · exact (Cheap.const 0).congr fun ω => absurd (h.length ω ▸ short ω) le
  refine .mono (s := n * code.compare + 1) (m := n * (code.length * 2 + 1) + 1) ?_ (by gcongr) (by gcongr)
  clear le short
  induction h generalizing n' l' with
  | nil => cases h'; exacts [(Cheap.const 1).congr (by simp), (Cheap.const 0).congr (by simp)]
  | cons ha _ ih =>
    cases h' with
    | nil => exact (Cheap.const 0).congr (by simp)
    | cons hb h' =>
      refine (((ha.eq hb).mul (ih h')).mono (le_of_eq (by ring)) (le_of_eq (by ring))).congr fun ω => ?_
      simp only [List.cons.injEq, ite_and, ite_mul, one_mul, zero_mul]

/-- The cost of `c` comparisons of strings of at most `ℓ` letters. -/
theorem all_eq [DecidableEq A] [Fintype κ] {c ℓ : ℕ} {x y : κ → Ω → List A} (letter : code.CostsAtMost s m)
    (few : Fintype.card κ ≤ c) (hx : ∀ k, ∃ n, IsString code cells n (x k)) (hy : ∀ k, ∃ n, IsString code cells n (y k))
    (short : ∀ k ω, (x k ω).length ≤ ℓ) (hc : 0 < c) (hℓ : 0 < ℓ) :
    Cheap cells (3 * (c * ℓ) * s) (3 * (c * ℓ) * m) fun ω => ∏ k, if x k ω = y k ω then 1 else 0 := by
  have total {a b : ℕ} (le : a ≤ b) (pos : 0 < b) : Fintype.card κ * (ℓ * a + 1) + 1 ≤ 3 * (c * ℓ) * b :=
    calc _ ≤ c * (ℓ * b + ℓ * b) + c * (ℓ * b) := by gcongr <;> exact Nat.succ_le_of_lt (by positivity)
      _ = _ := by ring
  exact (Cheap.prod_univ fun k => (hx k).choose_spec.eq (hy k).choose_spec (short k)).mono
    (total (le_self_add.trans letter.size) letter.size_pos) (total letter.degree letter.degree_pos)

end IsString

/-! ## Functions of strings -/

namespace CheapOnStrings

variable {f : Ω → (κ → List A) → ℤ}

theorem one_le (h : CheapOnStrings code cells s m f) : 1 ≤ s ∧ 1 ≤ m :=
  (h Ω ι cells id (fun _ _ => []) (fun i => .inl ⟨i, fun _ => rfl⟩) fun _ => ⟨_, .nil⟩).one_le

theorem mono (h : CheapOnStrings code cells s m f) (hs : s ≤ s') (hm : m ≤ m') : CheapOnStrings code cells s' m' f :=
  fun _ _ _ φ z hφ hz => (h _ _ _ φ z hφ hz).mono hs hm

theorem comp (h : CheapOnStrings code cells s m f) (φ : Ω' → Ω) (hφ : ∀ i, IsCell cells' fun ω => cells (φ ω) i) :
    CheapOnStrings code cells' s m fun ω => f (φ ω) :=
  fun _ _ _ _ z hψ hz => h _ _ _ _ z (fun i => (hφ i).comp hψ) hz

/-- Summing over strings costs degree only for the letters that they really have. -/
theorem sum [Fintype A] [Fintype κ] [DecidableEq κ] {ℓ : ℕ} (h : CheapOnStrings code cells s m f)
    (short : ∀ ω z, f ω z ≠ 0 → ∀ k, (z k).length ≤ ℓ) (B : ℕ) :
    Cheap cells ((B + 1) ^ Fintype.card κ * (s + Fintype.card κ * ℓ * code.length * code.base) + 1)
      (m + Fintype.card κ * ℓ * code.length) fun ω => ∑ z : κ → Str A B, f ω fun k => (z k).1 := by
  have pos := h.one_le
  have each (n : κ → Fin (B + 1)) :
      Cheap cells (s + Fintype.card κ * ℓ * code.length * code.base) (m + Fintype.card κ * ℓ * code.length)
        fun ω => ∑ y : (Σ k, Fin (n k)) → A, f ω fun k => List.ofFn fun t => y ⟨k, t⟩ := by
    by_cases hn : ∀ k, n k ≤ ℓ
    swap
    · exact (Cheap.const 0).congr fun ω => sum_eq_zero fun y _ => by_contra fun ne => hn (by simpa using short _ _ ne)
    have card : Fintype.card (Σ k, Fin (n k)) ≤ Fintype.card κ * ℓ := by
      simpa using sum_le_sum (s := univ) fun k _ => hn k
    have inner := h (Ω × ((Σ k, Fin (n k)) → A)) _ (fun p => Sum.elim (cells p.1) (code.cells p.2)) Prod.fst
      (fun k p => List.ofFn fun t => p.2 ⟨k, t⟩) (fun i => .inl ⟨.inl i, fun _ => rfl⟩)
      fun k => ⟨_, .ofFn fun t j => .inl ⟨.inr (⟨k, t⟩, j), fun _ => rfl⟩⟩
    exact (Cheap.sum_letters code inner).mono (by gcongr) (by gcongr)
  exact ((Cheap.sum univ fun n _ => each n).mono (by simp) le_rfl).congr fun ω => sum_strings (f ω)

end CheapOnStrings

end ThresholdCircuits
