import Mathlib
import Shared.Cryptography.Efficient
import Shared.Cryptography.Ideal.Transcripts
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Independence

/-!
# Limited independence in polynomial time

For every `k` there is a `k`-wise uniform function with a short seed that can be evaluated in polynomial time, and `k` queries
cannot tell it from a random oracle at all.

The construction needs no finite field. Read an input as a polynomial `x` over F₂. By Vandermonde's argument, the vectors of all
coefficients of `1, x, …, x ^ (k - 1)` are linearly independent for any `k` inputs. The function applies a random matrix to them.
-/

noncomputable section
namespace Cryptography
open Complexity Polynomial Finset

/-- `k` adaptive queries cannot tell a `k`-wise uniform function from a random one. -/
theorem queryIndist_of_kWiseUniform {Q R : Type} [Finite Q] [Finite R] [Nonempty R] {μ : Law (Q → R)} {k : ℕ}
    (h : μ.KWiseUniform k) : QueryIndist k 0 μ (randomOracle Q R) := by
  classical
  refine .of_agrees le_rfl fun τ short _ _ _ => ?_
  have same := h.map_eq_law (S := (τ.map Prod.fst).toFinset) (f := (Agrees · τ))
    ((List.toFinset_card_le _).trans (by simpa using short)) fun O O' agree =>
      propext (forall₂_congr fun p hp => by rw [agree p.1 (List.mem_toFinset.2 (List.mem_map_of_mem hp))])
  rw [sub_zero, one_mul]
  exact (congrArg (Law.pr · id) same).ge

namespace PowerHash

/-- Vandermonde's argument, for any finite set of indices. -/
theorem eq_zero_of_power_sums {ι A : Type} [CommRing A] [IsDomain A] {x : ι → A} (inj : Function.Injective x) (s : Finset ι)
    {c : ι → A} (h : ∀ j < s.card, ∑ i ∈ s, c i * x i ^ j = 0) : ∀ i ∈ s, c i = 0 := by
  have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun k => c (s.equivFin.symm k))
    (inj.comp (Subtype.val_injective.comp s.equivFin.symm.injective)) fun j =>
      (s.equivFin.symm.sum_comp fun i => c i * x i ^ j.val).trans ((s.sum_coe_sort fun i => c i * x i ^ j.val).trans (h j j.2))
  exact fun i hi => by simpa using congrFun zero (s.equivFin ⟨i, hi⟩)

/-- The polynomial whose coefficients are the bits of `w`. -/
def poly (w : List Bool) : F2[X] := ∑ i ∈ range w.length, monomial i (if w.getD i false = true then 1 else 0)

theorem coeff_poly (w : List Bool) (i : ℕ) : (poly w).coeff i = if w.getD i false = true then 1 else 0 := by
  rw [poly, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  by_cases h : i < w.length <;> simp [h]

theorem natDegree_poly (w : List Bool) : (poly w).natDegree ≤ w.length :=
  natDegree_le_iff_coeff_eq_zero.2 fun i h => by simp [coeff_poly, h.le]

variable {Q : Type} [Coded Q]

/-- No code is a prefix of another, so trailing zeros do no harm. -/
theorem poly_encode_injective : Function.Injective fun x : Q => poly (encode x) := by
  intro x y h
  have pad (w : List Bool) (m i : ℕ) : (w ++ List.replicate m false).getD i false = w.getD i false := by grind
  refine enc_injective (Tree.word_append_inj (u := List.replicate (encode y).length false)
    (v := List.replicate (encode x).length false) (List.ext_getElem (by simp [encode, add_comm]) fun i hx hy => ?_)).1
  have same : (encode x).getD i false = (encode y).getD i false := by
    have := congrArg (coeff · i) h
    simp only [coeff_poly] at this
    revert this
    cases (encode x).getD i false <;> cases (encode y).getD i false <;> simp
  rw [List.getElem_eq_getD false, List.getElem_eq_getD false, pad, pad]
  exact same

/-- The function with the given seed, for inputs whose codes have at most `B` bits. -/
def eval {k B n : ℕ} (seed : Fin n → Fin k × Fin (k * B + 1) → F2) (x : Q) : Str n :=
  fun b => ∑ p, (poly (encode x) ^ p.1.val).coeff p.2.val * seed b p

theorem kWiseUniform {k B n : ℕ} (short : ∀ x : Q, codeLength x ≤ B) :
    (law (eval (Q := Q) (k := k) (B := B) (n := n))).KWiseUniform k := by
  classical
  intro S few
  rw [law_map]
  refine law_of_surjective (AddMonoidHom.mk' (fun seed (x : S) => eval (k := k) (B := B) (n := n) seed x.1)
    fun _ _ => by ext; simp [eval, mul_add, sum_add_distrib]) fun y => ?_
  let M : Matrix S (Fin k × Fin (k * B + 1)) F2 := .of fun x p => (poly (encode x.1) ^ p.1.val).coeff p.2.val
  have independent (c : S → F2) (h : M.vecMul c = 0) : c = 0 := by
    refine funext fun x => C_eq_zero.1 (eq_zero_of_power_sums (c := fun x => C (c x))
      (poly_encode_injective.comp Subtype.val_injective) univ (fun j hj => ?_) x (mem_univ x))
    have hj : j < k := by simp at hj; omega
    ext l
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero, Function.comp]
    by_cases hl : l < k * B + 1
    · exact congrFun h (⟨j, hj⟩, ⟨l, hl⟩)
    · refine sum_eq_zero fun x _ => ?_
      have := (natDegree_pow_le_of_le j ((natDegree_poly (encode x.1)).trans (short x.1))).trans (Nat.mul_le_mul_right B hj.le)
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  choose seed hseed using fun b => (M.exists_mulVec_eq_iff fun x => y x b).2 fun c h => by simp [independent c h]
  exact ⟨seed, funext fun x => funext fun b => congrFun (hseed b) x⟩

universe u
variable {α : Type u} {e : α → Tree}

theorem ptime_coeff {w : α → List Bool} {j l : α → ℕ} (hw : PTime e w) (hj : PTime e j) (hl : PTime e l) :
    PTime e fun a => (poly (w a) ^ j a).coeff (l a) := by
  have table : PTime e fun a (i : Fin (l a + 1)) => (poly (w a) ^ j a).coeff i := by
    refine PTime.recurrence (σ := fun a j (i : Fin (l a + 1)) => (poly (w a) ^ j).coeff i)
      (f := fun a _ c i => ∑ m : Fin (l a + 1),
        if m.val ≤ i.val then c m * (if (w a).getD (i.val - m.val) false = true then 1 else 0) else 0)
      (by ptime) (fun a j _ => funext fun i => ?_) hj (by simp only [pow_zero, coeff_one]; ptime) (by ptime)
    simp only [← coeff_poly]
    rw [pow_succ, coeff_mul, ← sum_filter]
    symm
    refine sum_bij (fun m _ => (m.val, i.val - m.val)) (fun m hm => ?_) (fun _ _ _ _ h => Fin.ext (Prod.mk.inj h).1)
      (fun p hp => ?_) fun _ _ => rfl
    · exact mem_antidiagonal.2 (Nat.add_sub_cancel' (mem_filter.1 hm).2)
    · have := mem_antidiagonal.1 hp
      exact ⟨⟨p.1, by omega⟩, mem_filter.2 ⟨mem_univ _, by dsimp only; omega⟩, Prod.ext rfl (by dsimp only; omega)⟩
  exact PTime.app _ (fun a => Fin.last (l a)) table hl

end PowerHash

/-- There are `k`-wise uniform functions that can be evaluated from a seed of polynomial length in polynomial time. -/
theorem exists_ptime_kWiseUniform.{u} {α : Type u} {e : α → Tree} {Q : α → Type} [∀ a, Coded (Q a)] {k n : α → ℕ}
    (hQ : Bounded e Q) (hk : PTime e k) (hn : PTime e n) :
    ∃ (m : α → ℕ) (h : ∀ a, Str (m a) → Q a → Str (n a)), PTime e m ∧
      PTime (ext e fun a => Str (m a) × Q a) (fun p => h p.1 p.2.1 p.2.2) ∧ ∀ a, (law (h a)).KWiseUniform (k a) := by
  obtain ⟨b, hb, short⟩ := hQ
  obtain ⟨B, hB, le⟩ := hb.exists_ptime
  obtain ⟨m, seed, hm, hseed, uniform⟩ : PSample e fun a => unif (Fin (n a) → Fin (k a) × Fin (k a * B a + 1) → F2) := by
    ptime
  refine ⟨m, fun a ρ => PowerHash.eval (seed a ρ), hm, ?_, fun a => ?_⟩
  · unfold PowerHash.eval
    ptime [PowerHash.ptime_coeff]
  · rw [law_comp (uniform a).symm]
    exact PowerHash.kWiseUniform fun x => (codeLength_eq x).trans_le ((short a x).trans (le a))

end Cryptography
