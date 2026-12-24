import Mathlib

/-! # The Coxeter presentation of the symmetric group

The adjacent transpositions generate the symmetric group, and their relations follow from three: each has order two,
distant ones commute, and neighbors satisfy the braid relation. The proof brings every word to a normal form. -/

namespace Equiv.Perm

variable {n : ℕ}

/-- The adjacent transpositions generate the symmetric group. -/
@[elab_as_elim] theorem adjacent_induction {motive : Perm (Fin n) → Prop} (g : Perm (Fin n)) (one : motive 1)
    (adjacent : ∀ i j : Fin n, i.val + 1 = j → motive (swap i j))
    (mul : ∀ g h, motive g → motive h → motive (g * h)) : motive g := by
  obtain _ | n := n
  · exact Subsingleton.elim 1 g ▸ one
  · exact Submonoid.dense_induction _ (mclosure_swap_castSucc_succ n) (by rintro _ ⟨i, rfl⟩; exact adjacent _ _ rfl) one
      mul g

namespace Coxeter

variable {M N : Type*} [Monoid M] [Monoid N] {t : ℕ → M} {i k l m : ℕ}

/-- The relations among the adjacent transpositions of `n` points. -/
structure Relations (n : ℕ) (t : ℕ → M) : Prop where
  sq : ∀ i, i + 1 < n → t i * t i = 1
  comm : ∀ i k, i + 1 < k → k + 1 < n → t i * t k = t k * t i
  braid : ∀ i, i + 2 < n → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1)

/-- The product of `l` consecutive generators, from the `k`th on. -/
def chain (t : ℕ → M) (k : ℕ) : ℕ → M
  | 0 => 1
  | l + 1 => t k * chain t (k + 1) l

/-- A word in normal form on `m + 1` points is a chain that places the last point, times a normal form on `m` points. -/
def IsNormal (t : ℕ → M) : ℕ → M → Prop
  | 0, x => x = 1
  | m + 1, x => ∃ k l y, k + l = m ∧ IsNormal t m y ∧ x = chain t k l * y

theorem Relations.mul_chain_of_lt (h : Relations n t) (hi : i + 1 < k) (hn : k + l < n) :
    t i * chain t k l = chain t k l * t i := by
  induction l generalizing k with
  | zero => simp [chain]
  | succ l ih => rw [chain, ← mul_assoc, h.comm i k hi (by omega), mul_assoc, ih (by omega) (by omega), mul_assoc]

theorem Relations.mul_chain_of_le (h : Relations n t) (hk : k ≤ i) (hi : i + 1 < k + l) (hn : k + l < n) :
    t (i + 1) * chain t k l = chain t k l * t i := by
  induction l generalizing k with
  | zero => omega
  | succ l ih =>
    rcases hk.lt_or_eq with hk | rfl
    · rw [chain, ← mul_assoc, ← h.comm k (i + 1) (by omega) (by omega), mul_assoc, ih hk (by omega) (by omega),
        mul_assoc]
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      simp only [chain, ← mul_assoc]
      rw [← h.braid k (by omega), mul_assoc, h.mul_chain_of_lt (by omega) (by omega), ← mul_assoc]

theorem isNormal_one (t : ℕ → M) : ∀ m, IsNormal t m 1
  | 0 => rfl
  | m + 1 => ⟨m, 0, 1, rfl, isNormal_one t m, (one_mul 1).symm⟩

theorem Relations.isNormal_mul (h : Relations n t) (hm : m ≤ n) (hi : i + 1 < m) {x : M} (hx : IsNormal t m x) :
    IsNormal t m (t i * x) := by
  induction m generalizing i x with
  | zero => omega
  | succ m ih =>
    obtain ⟨k, l, y, hkl, hy, rfl⟩ := hx
    rw [← mul_assoc]
    obtain hik | rfl | rfl | hik : i + 1 < k ∨ i + 1 = k ∨ i = k ∨ k < i := by omega
    · exact ⟨k, l, t i * y, hkl, ih (by omega) (by omega) hy, by rw [h.mul_chain_of_lt hik (by omega), mul_assoc]⟩
    · exact ⟨i, l + 1, y, by omega, hy, rfl⟩
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      exact ⟨i + 1, l, y, by omega, hy, by rw [chain, ← mul_assoc, h.sq i (by omega), one_mul]⟩
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ⟨k, l, t i * y, hkl, ih (by omega) (by omega) hy,
        by rw [h.mul_chain_of_le (by omega) (by omega) (by omega), mul_assoc]⟩

/-- The generators `s i (i + 1)`, indexed by the number `i`. -/
def generators (s : Fin n → Fin n → M) (i : ℕ) : M := if h : i + 1 < n then s ⟨i, by omega⟩ ⟨i + 1, h⟩ else 1

theorem generators_eq (s : Fin n → Fin n → M) {i j : Fin n} (h : i.val + 1 = j) : generators s i = s i j := by
  rw [generators, dite_eq_left (h ▸ j.2)]
  exact congrArg _ (Fin.ext h)

variable (π : M →* Perm (Fin n)) (hπ : ∀ i j : Fin n, i.val + 1 = j → π (t i) = swap i j)
include hπ

theorem chain_apply (a : Fin n) (ha : k + l ≤ a) : (π (chain t k l) a).val = if k + l = a then k else a := by
  induction l generalizing k with
  | zero => simp +contextual [chain]
  | succ l ih =>
    have := ih (k := k + 1) (by omega)
    rw [chain, map_mul, mul_apply, hπ ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl, swap_apply_def]
    simp only [Fin.ext_iff]
    split_ifs at this ⊢ <;> first | rfl | omega

/-- Only the empty normal form gives the identity permutation. -/
theorem IsNormal.eq_one (hm : m ≤ n) {x : M} (hx : IsNormal t m x) :
    (∀ a : Fin n, m ≤ a → π x a = a) ∧ (π x = 1 → x = 1) := by
  induction m generalizing x with
  | zero => obtain rfl : x = 1 := hx; simp
  | succ m ih =>
    obtain ⟨k, l, y, hkl, hy, rfl⟩ := hx
    obtain ⟨hfix, hone⟩ := ih (by omega) hy
    have key (a : Fin n) (ha : m ≤ a) : (π (chain t k l * y) a).val = if m = a then k else a := by
      rw [map_mul, mul_apply, hfix a ha, chain_apply π hπ a (by omega), hkl]
    refine ⟨fun a ha => Fin.ext ((key a (by omega)).trans (ite_eq_right (by omega))), fun h => ?_⟩
    have hk : m = k := by simpa [h] using key ⟨m, hm⟩ le_rfl
    obtain rfl : l = 0 := by omega
    rw [chain, one_mul] at h ⊢
    exact hone h

end Coxeter

open Coxeter in
/-- **The Coxeter presentation.** Elements `s i (i + 1)` that satisfy the three relations are the images of the adjacent
transpositions under a homomorphism. -/
theorem exists_monoidHom_of_coxeter {M : Type*} [Monoid M] (s : Fin n → Fin n → M)
    (sq : ∀ i j : Fin n, i.val + 1 = j → s i j * s i j = 1)
    (comm : ∀ i j k l : Fin n, i.val + 1 = j → j.val < k → k.val + 1 = l → s i j * s k l = s k l * s i j)
    (braid : ∀ i j k : Fin n, i.val + 1 = j → j.val + 1 = k → s i j * s j k * s i j = s j k * s i j * s j k) :
    ∃ f : Perm (Fin n) →* M, ∀ i j : Fin n, i.val + 1 = j → f (swap i j) = s i j := by
  -- The pairs of a transposition and its image generate the graph of the homomorphism.
  obtain ⟨t, hrel, ht⟩ : ∃ t : ℕ → Perm (Fin n) × M, Relations n t ∧
      ∀ i j : Fin n, i.val + 1 = j → t i = (swap i j, s i j) := by
    refine ⟨generators fun i j => (swap i j, s i j), ⟨fun i h => ?_, fun i k h hk => ?_, fun i h => ?_⟩,
      fun i j h => generators_eq _ h⟩
    · rw [generators, dite_eq_left h]
      exact Prod.ext (swap_mul_self _ _) (sq _ _ rfl)
    · rw [generators, generators, dite_eq_left hk, dite_eq_left (by omega)]
      refine Prod.ext ?_ (comm _ _ _ _ rfl h rfl)
      show swap _ _ * swap _ _ = swap _ _ * swap _ _
      rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne, swap_apply_of_ne_of_ne] <;> simp <;> omega
    · rw [generators, generators, dite_eq_left h, dite_eq_left (by omega)]
      refine Prod.ext ?_ (braid _ _ _ rfl rfl)
      have (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
          swap a b * swap b c * swap a b = swap b c * swap a b * swap b c := by
        rw [swap_mul_swap_mul_swap hab hac, swap_comm a b, swap_comm b c, swap_mul_swap_mul_swap hbc.symm hac.symm,
          swap_comm]
      apply this <;> simp only [Ne, Fin.ext_iff] <;> omega
  let graph (x : Perm (Fin n) × M) : Prop := ∀ y, IsNormal t n y → IsNormal t n (x * y)
  have hone : graph (1, 1) := fun y hy => (one_mul y).symm ▸ hy
  have hmul {x y} (hx : graph x) (hy : graph y) : graph (x * y) := fun z hz => mul_assoc x y z ▸ hx _ (hy z hz)
  have hgen (i j : Fin n) (h : i.val + 1 = j) : graph (swap i j, s i j) := fun y hy =>
    ht i j h ▸ hrel.isNormal_mul le_rfl (by omega) hy
  have hker {x} (hx : graph x) (h : x.1 = 1) : x.2 = 1 := congrArg Prod.snd <|
    (IsNormal.eq_one (MonoidHom.fst _ _) (fun i j h => congrArg Prod.fst (ht i j h)) le_rfl
      (mul_one x ▸ hx 1 (isNormal_one t n))).2 h
  have hex (g) : ∃ a, graph (g, a) := adjacent_induction g ⟨1, hone⟩ (fun i j h => ⟨_, hgen i j h⟩)
    fun g h ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, hmul ha hb⟩
  choose f hf using hex
  have huniq {g a} (h : graph (g, a)) : f g = a :=
    left_inv_eq_right_inv (hker (hmul (hf g) (hf g⁻¹)) (mul_inv_cancel g)) (hker (hmul (hf g⁻¹) h) (inv_mul_cancel g))
  exact ⟨⟨⟨f, huniq hone⟩, fun g h => huniq (hmul (hf g) (hf h))⟩, fun i j h => huniq (hgen i j h)⟩

end Equiv.Perm
