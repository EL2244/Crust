import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
/-! Seed count for the seeded polynomial pin: moment-curve seeds hit a fixed class with probability ≤ (w/Q)^ρ. -/
namespace SeededPinCounts
open Polynomial Finset
variable {F E M : Type*} [Field F] [Fintype F] [Field E] [AddCommGroup M] [Module E M] {w : ℕ}

/-- the row at the moment-curve point a -/
def mom (φ : F →+* E) (v : Fin w → M) (a : F) : M := ∑ i : Fin w, φ a ^ (i : ℕ) • v i

open Classical in
/-- the moment curve meets a subspace missing some combination in ≤ w-1 points -/
lemma mom_bad (φ : F →+* E) (v : Fin w → M) (H : Submodule E M) (c : Fin w → E)
    (hc : ∑ i, c i • v i ∉ H) : #{a : F | mom φ v a ∈ H} + 1 ≤ w := by
  obtain ⟨f, hf, hH⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hker : ∀ x ∈ H, f x = 0 := fun x hx => by
    have : f x ∈ H.map f := Submodule.mem_map_of_mem hx
    rwa [hH, Submodule.mem_bot] at this
  obtain ⟨i0, hi0⟩ : ∃ i, f (v i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (by simp [map_sum, h])
  let p : E[X] := ∑ i : Fin w, C (f (v i)) * X ^ (i : ℕ)
  have hp : p ≠ 0 := by
    intro h
    have : p.coeff i0 = f (v i0) := by
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i0] <;> simp +contextual [Fin.val_inj, eq_comm]
    rw [h] at this; exact hi0 (by simpa using this.symm)
  have hdeg : p.natDegree < w := by
    rw [natDegree_lt_iff_degree_lt hp]; exact degree_sum_fin_lt _
  have : #{a : F | mom φ v a ∈ H} ≤ #p.roots.toFinset := by
    refine card_le_card_of_injOn φ ?_ φ.injective.injOn
    intro a ha
    have ha : mom φ v a ∈ H := by simpa using ha
    have := hker _ ha
    simp only [mom, map_sum, map_smul, smul_eq_mul] at this
    simp only [Multiset.coe_toFinset, Set.mem_ofPred_eq, mem_roots hp, IsRoot, p,
      eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X]
    rw [← this]; exact sum_congr rfl fun i _ => mul_comm _ _
  have h2 := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
  omega

open Classical in
/-- If some specialisation of the ρ rows (over the big field E) is independent modulo N, at most
(wQ)^ρ of the Q^(2ρ) seeds (y_j, a_j) put ∑ y_j ∑ a_j^i v_{j,i} + b in N. -/
theorem seed_count (φ : F →+* E) (ρ : ℕ) : ∀ (v : Fin ρ → Fin w → M) (c : Fin ρ → Fin w → E)
    (N : Submodule E M) (b : M),
    (∀ d : Fin ρ → E, ∑ j, d j • ∑ i, c j i • v j i ∈ N → d = 0) →
    #{s : Fin ρ → F × F | b + ∑ j, φ (s j).1 • mom φ (v j) (s j).2 ∈ N}
      ≤ (w * Fintype.card F) ^ ρ := by
  induction ρ with
  | zero => intro v c N b _; exact (card_filter_le _ _).trans (by simp)
  | succ n ih =>
    intro v c N b hind
    set u : Fin (n+1) → M := fun j => ∑ i, c j i • v j i with hu
    let H : Submodule E M := N ⊔ Submodule.span E (Set.range fun j : Fin n => u j.succ)
    have hH : ∀ x ∈ H, ∃ d : Fin n → E, x - ∑ j, d j • u j.succ ∈ N := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hz
      exact ⟨d, by simpa using hy⟩
    have hu0 : u 0 ∉ H := by
      intro h
      obtain ⟨d, hd⟩ := hH _ h
      have := hind (Fin.cons 1 fun j => - d j) (by
        rw [Fin.sum_univ_succ]; simpa [sub_eq_add_neg, hu] using hd)
      simpa using congrFun this 0
    have htail : ∀ d : Fin n → E, ∑ j, d j • u j.succ ∈ N → d = 0 := by
      intro d hd
      have := hind (Fin.cons 0 d) (by rw [Fin.sum_univ_succ]; simpa [hu] using hd)
      funext j; simpa using congrFun this j.succ
    have hbad := mom_bad φ (v 0) H (c 0) hu0
    set B := (w * Fintype.card F) ^ n
    let G : F → Finset (Fin (n+1) → F × F) := fun a =>
      {s | (b + ∑ j, φ (s j).1 • mom φ (v j) (s j).2 ∈ N) ∧ (s 0).2 = a}
    have hG1 : ∀ a, #(G a) ≤ Fintype.card F * B := by
      intro a
      refine (card_le_mul_card_image (f := fun s => (s 0).1) (G a) B ?_).trans ?_
      · intro y _
        refine le_trans ?_ (ih (fun j => v j.succ) (fun j => c j.succ) N
          (b + φ y • mom φ (v 0) a) htail)
        refine card_le_card_of_injOn (fun s => Fin.tail s) ?_ ?_
        · intro s hs
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
          obtain ⟨⟨h1, rfl⟩, rfl⟩ := hs
          rw [Fin.sum_univ_succ, ← add_assoc] at h1; exact h1
        · intro s hs t ht hst
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
          funext j
          refine Fin.cases ?_ (fun j => congrFun hst j) j
          exact Prod.ext (hs.2.trans ht.2.symm) (hs.1.2.trans ht.1.2.symm)
      · rw [mul_comm]; exact Nat.mul_le_mul_right _ (card_le_univ _)
    have hG2 : ∀ a, mom φ (v 0) a ∉ H → #(G a) ≤ B := by
      intro a ha
      refine le_trans ?_ (ih (fun j => v j.succ) (fun j => c j.succ)
        (N ⊔ Submodule.span E {mom φ (v 0) a}) b ?_)
      · refine card_le_card_of_injOn (fun s => Fin.tail s) ?_ ?_
        · intro s hs
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
          obtain ⟨h1, rfl⟩ := hs
          rw [Fin.sum_univ_succ] at h1
          refine Submodule.mem_sup.2 ⟨_, h1, -(φ (s 0).1 • mom φ (v 0) (s 0).2),
            neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)), ?_⟩
          simp only [Fin.tail]; abel
        · intro s hs t ht hst
          simp only [G, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
          obtain ⟨h1, e1⟩ := hs
          obtain ⟨h2, e2⟩ := ht
          have hst' : ∀ j : Fin n, s j.succ = t j.succ := fun j => congrFun hst j
          rw [Fin.sum_univ_succ] at h1 h2
          simp only [hst', e1] at h1
          simp only [e2] at h2
          have h3 := N.sub_mem h1 h2
          have h4 : (φ (s 0).1 - φ (t 0).1) • mom φ (v 0) a ∈ N := by
            convert h3 using 1; rw [sub_smul]; abel
          have h5 : φ (s 0).1 - φ (t 0).1 = 0 := by
            by_contra hne
            exact ha (Submodule.mem_sup_left ((N.smul_mem_iff hne).1 h4))
          funext j
          refine Fin.cases ?_ hst' j
          exact Prod.ext (φ.injective (sub_eq_zero.1 h5)) (e1.trans e2.symm)
      · intro d hd
        obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hd
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
        by_cases ht : t = 0
        · apply htail; subst ht
          have : y = ∑ j, d j • u j.succ := by simpa [hu] using e
          rwa [← this]
        · exfalso
          apply ha
          rw [← H.smul_mem_iff ht, eq_sub_of_add_eq' e]
          refine H.sub_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left hy)
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    calc _ = ∑ a : F, #(G a) := by
            rw [card_eq_sum_card_fiberwise (f := fun s => (s 0).2) (t := univ) (by simp)]
            exact sum_congr rfl fun a _ => by rw [filter_filter]
      _ ≤ ∑ a : F, (B + if mom φ (v 0) a ∈ H then Fintype.card F * B else 0) := by
            refine sum_le_sum fun a _ => ?_
            split_ifs with h
            · exact (hG1 a).trans (Nat.le_add_left _ _)
            · exact hG2 a h
      _ = (#{a : F | mom φ (v 0) a ∈ H} + 1) * (Fintype.card F * B) := by
            rw [sum_add_distrib, ← sum_filter]; simp; ring
      _ ≤ w * (Fintype.card F * B) := Nat.mul_le_mul_right _ hbad
      _ = _ := by rw [pow_succ]; ring

#print axioms seed_count
end SeededPinCounts
