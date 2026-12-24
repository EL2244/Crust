import ShallowCiphers.Background.Basic

/-! # Rules for depth -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

variable {α β : Type} [Bits α] [Bits β] {f g : α → F2} {d e : ℕ}

theorem HasDepth.congr (h : HasDepth f d) (same : ∀ x, g x = f x) : HasDepth g d := by rwa [funext same]

theorem HasDepth.mono (h : HasDepth f d) (le : d ≤ e) : HasDepth f e := by
  induction h generalizing e with
  | leaf wire => exact .leaf wire
  | gate op _ _ left right =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact .gate op (left (by omega)) (right (by omega))

theorem HasDepth.const (c : F2) : HasDepth (fun _ : α => c) d := .leaf (const_mem_inputs c)

/-- An input bit or a constant has depth 0. -/
theorem HasDepth.of_proj (h : IsProj f) : HasDepth f d := .leaf (h ())

/-- Depths add under substitution. -/
theorem HasDepth.comp {g : β → F2} {f : α → β} (hg : HasDepth g d) (hf : ∀ j, HasDepth (fun x => bit j (f x)) e) :
    HasDepth (fun x => g (f x)) (e + d) := by
  induction hg with
  | leaf wire =>
    rcases wire with ⟨j, rfl⟩ | ⟨c, rfl⟩
    exacts [(hf j).mono (by omega), .const c]
  | gate op _ _ left right => exact .gate op left right

theorem HasDepth.comp_pi {ι : Type} [Finite ι] {g : (ι → F2) → F2} {f : α → ι → F2} (hg : HasDepth g d)
    (hf : ∀ i, HasDepth (fun x => f x i) e) : HasDepth (fun x => g (f x)) (e + d) := hg.comp fun j => hf j.1

/-- Renaming variables and setting them to constants cost nothing. -/
theorem HasDepth.comp_proj {g : β → F2} {f : α → β} (hg : HasDepth g d) (hf : IsProj f) :
    HasDepth (fun x => g (f x)) d := (hg.comp (e := 0) fun j => .leaf (hf j)).mono (by omega)

/-- A balanced tree of gates combines 2^k functions in k more levels. -/
theorem HasDepth.tree {ι : Type} [DecidableEq ι] (op : F2 → F2 → F2) {F : Finset ι → α → F2}
    (empty : HasDepth (F ∅) d) (single : ∀ i, HasDepth (F {i}) d)
    (union : ∀ S S' x, Disjoint S S' → F (S ∪ S') x = op (F S x) (F S' x)) (k : ℕ) :
    ∀ S : Finset ι, S.card ≤ 2 ^ k → HasDepth (F S) (d + k) := by
  induction k with
  | zero =>
    intro S card
    obtain rfl | ⟨i, rfl⟩ := (Nat.le_one_iff_eq_zero_or_eq_one.1 card).imp Finset.card_eq_zero.1 Finset.card_eq_one.1
    exacts [empty, single i]
  | succ k ih =>
    intro S card
    obtain ⟨half, sub, size⟩ := Finset.exists_subset_card_eq (s := S) (n := S.card / 2) (Nat.div_le_self ..)
    have rest := Finset.card_sdiff_add_card_eq_card sub
    refine (HasDepth.gate op (ih half (by omega)) (ih (S \ half) (by omega))).congr fun x => ?_
    rw [← union _ _ _ Finset.disjoint_sdiff, Finset.union_sdiff_of_subset sub]

theorem HasDepth.sum {ι : Type} [Fintype ι] {f : ι → α → F2} {k : ℕ} (card : Fintype.card ι ≤ 2 ^ k)
    (h : ∀ i, HasDepth (f i) d) : HasDepth (fun x => ∑ i, f i x) (d + k) := by
  classical
  exact HasDepth.tree (· + ·) (F := fun S x => ∑ i ∈ S, f i x) (.const 0) (by simpa using h)
    (fun _ _ _ apart => Finset.sum_union apart) k _ card

theorem HasDepth.prod {ι : Type} [Fintype ι] {f : ι → α → F2} {k : ℕ} (card : Fintype.card ι ≤ 2 ^ k)
    (h : ∀ i, HasDepth (f i) d) : HasDepth (fun x => ∏ i, f i x) (d + k) := by
  classical
  exact HasDepth.tree (· * ·) (F := fun S x => ∏ i ∈ S, f i x) (.const 1) (by simpa using h)
    (fun _ _ _ apart => Finset.prod_union apart) k _ card

/-- Splitting on one variable takes two levels. -/
theorem hasDepth_of_dependsOn {ι : Type} [Finite ι] {S : Finset ι} {f : (ι → F2) → F2} (h : DependsOn f S) :
    HasDepth f (2 * S.card) := by
  classical
  induction S using Finset.induction generalizing f with
  | empty => exact (HasDepth.const (f 0)).congr fun x => h (by simp)
  | insert i S new ih =>
    have fixed (b : F2) : DependsOn (fun x => f (Function.update x i b)) S := by
      simpa only [Finset.erase_insert new] using h.update i b
    have slope := ih (f := fun x => f (Function.update x i 0) + f (Function.update x i 1)) fun x y same =>
      congrArg₂ (· + ·) (fixed 0 same) (fixed 1 same)
    rw [Finset.card_insert_of_notMem new]
    refine (HasDepth.gate (· + ·) ((ih (fixed 0)).mono (Nat.le_succ _))
      (.gate (· * ·) slope (.of_proj (IsProj.apply (δ := fun _ => F2) i)))).congr fun x => ?_
    simpa only [Function.update_eq_self] using F2.apply_eq (fun b => f (Function.update x i b)) (x i)

/-- Every function of l bits has depth 2l. -/
theorem hasDepth_any {ι : Type} [Fintype ι] (f : (ι → F2) → F2) : HasDepth f (2 * Fintype.card ι) :=
  hasDepth_of_dependsOn (S := Finset.univ) (by simpa using dependsOn_univ f)

theorem HasDepth.hasCirc (h : HasDepth f d) : HasCirc f (2 ^ d - 1) := by
  induction h with
  | leaf wire => exact IsProj.hasCirc fun _ => wire
  | @gate op _ _ d _ _ left right => exact (left.op op right).mono (by have := Nat.two_pow_pos d; omega)

end ShallowCiphers
