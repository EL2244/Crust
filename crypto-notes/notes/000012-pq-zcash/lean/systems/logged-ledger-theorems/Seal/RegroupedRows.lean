import Seal.WirePlan
/-! Lists with regrouped rows, and the wires that carry them in both modes. -/
open Finset Module
open scoped Classical
namespace Seal
variable {F : Type} [Field F] [Fintype F]
namespace Circ
variable {Wi Cv I : Type} [Fintype Wi] [Fintype Cv] [Fintype I] (C : Circ F Wi Cv) (y : I → Wi) (d e : ℕ) (on : F)
  (hd : ∀ t, C.dep (y t) ≤ d ∧ (on ≠ 0 → C.dep (y t) < d ∧ e = d))
/-- Extra wires: words P_t of depth 0 and ρ = Σ (P_t or s_t) y_t. Batched: on = 1, s = 0, the P_t are public. Thin: on = 0,
the depth does not rise and the entries go to a depth e that is never run. -/
noncomputable def grow (s : I → F) : Circ F (Wi ⊕ Option I) (Cv ⊕ I) where
  dep := Sum.elim C.dep fun o => o.elim d 0
  rank := Sum.elim C.rank fun _ => univ.sup C.rank + 1
  k := Sum.elim C.k 0
  lin := Sum.elim (fun w => Sum.elim (C.lin w) 0) fun o => o.elim (Sum.elim (fun w => ∑ t with y t = w, s t) 0) 0
  cov := Sum.map C.cov some
  cd := Sum.elim C.cd fun _ => e
  b := Sum.elim (fun w => Sum.elim (fun c => Sum.elim (C.b w c) 0) 0)
    fun o => o.elim (Sum.elim 0 fun t => Sum.elim (fun w => if y t = w then on else 0) 0) 0
  hl := by
    rintro (w | _ | _) (z | z) h <;> try exact absurd rfl h
    · exact C.hl _ _ h
    · obtain ⟨t, m, -⟩ := exists_ne_zero_of_sum_ne_zero h
      exact ⟨(mem_filter.1 m).2 ▸ (hd t).1, Nat.lt_succ_of_le (le_sup (mem_univ z))⟩
  hb := by
    rintro (w | _ | _) (c | c) (z | z) h <;> try exact absurd rfl h
    · exact C.hb _ _ _ h
    · obtain ⟨rfl, o⟩ := ite_ne_right_iff.1 h
      exact ⟨((hd c).2 o).2, Nat.zero_lt_of_lt ((hd c).2 o).1, ((hd c).2 o).1⟩
theorem grow_sat {s} {base : Wi → F} {P : I → F} {x} (h : (C.grow y d e on hd s).Sat (Sum.elim base fun o => o.elim 0 P) x) :
    (∀ w, x (.inl w) = C.val base w) ∧ x (.inr none) = ∑ t, (s t + on * P t) * C.val base (y t) := by
  have a : ∀ w, x (.inl w) = C.val base w :=
    congrFun (Sat.eq C (x := fun w => x (.inl w)) fun w => (h _).trans (by simp [rhs, grow]))
  have p : ∀ t, x (.inr (some t)) = P t := fun t => (h _).trans (by simp [rhs, grow])
  refine ⟨a, (h _).trans ?_⟩
  simp only [rhs, grow, Fintype.sum_sum_type, Sum.elim_inr, Sum.elim_inl, Option.elim_none, Pi.zero_apply, zero_mul, mul_zero,
    sum_const_zero, add_zero, zero_add, Sum.map_inr, p, a, ite_mul, sum_ite_eq, mem_univ, if_true, add_mul, sum_add_distrib, sum_mul]
  rw [← sum_fiberwise univ y fun t => s t * C.val base (y t)]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun t m => by rw [(mem_filter.1 m).2])
    (sum_congr rfl fun _ _ => by ring)
end Circ

namespace Wired
theorem weigh {R J V : Type} [Fintype R] [Fintype J] (o : R → F) (a : R → Dual F (V → F)) (p : R → J → F) (y : J → V) (v : V → F)
    {x : V ⊕ Option J → F} (h : (∀ w, x (.inl w) = v w) ∧ x (.inr none) = ∑ t, (∑ j, o j * p j t) * v (y t)) :
    ((∑ j, o j • a j) ∘ₗ LinearMap.funLeft F F .inl + LinearMap.proj (.inr none) : Dual F (V ⊕ Option J → F)) x =
      ∑ j, o j * (a j v + ∑ t, p j t * v (y t)) := by
  rw [LinearMap.add_apply, LinearMap.proj_apply, h.2, LinearMap.comp_apply, show LinearMap.funLeft F F .inl x = v from funext h.1]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
end Wired
end Seal
