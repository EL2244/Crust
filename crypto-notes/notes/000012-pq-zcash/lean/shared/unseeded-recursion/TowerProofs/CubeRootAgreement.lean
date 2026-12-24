import Mathlib
/-! Mutual agreement of lines at the cube-root radius: any field, any alphabet, any linear code. Bounds at this radius (one-and-a-half Johnson) are due to Gao, Kan and Li (ePrint 2024/1810) and to Zeilberger (ePrint 2024/1843). -/
open Finset
open scoped Classical
namespace Cube
variable {F V X : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype X]

/-- Some codeword fits u + z v on a set of A points on which no pair of codewords fits (u, v). -/
def Bad (C : Submodule F (X → V)) (u v : X → V) (A : ℕ) (z : F) : Prop :=
  ∃ P ∈ C, ∃ S : Finset X, A ≤ #S ∧ (∀ x ∈ S, P x = u x + z • v x) ∧
    ¬ ∃ f ∈ C, ∃ g ∈ C, ∀ x ∈ S, f x = u x ∧ g x = v x

lemma line {u v f g : X → V} (T : Finset F)
    (h : ∀ z ∈ T, ∃ x, f x + z • g x = u x + z • v x ∧ ¬ (f x = u x ∧ g x = v x)) :
    #T ≤ Fintype.card X := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · simp
  have : Nonempty X := ⟨(h z0 hz0).choose⟩
  choose! p hp using h
  refine card_le_card_of_injOn p (fun _ _ => mem_univ _) fun a ha b hb e => ?_
  obtain ⟨h1, n1⟩ := hp a ha
  obtain ⟨h2, -⟩ := hp b hb
  rw [← e] at h2
  by_contra ne
  have k : (a - b) • (g (p a) - v (p a)) = 0 := by
    have : (a - b) • (g (p a) - v (p a)) = (f (p a) + a • g (p a) - (u (p a) + a • v (p a))) -
      (f (p a) + b • g (p a) - (u (p a) + b • v (p a))) := by module
    rw [this, h1, h2]; simp
  have gv : g (p a) = v (p a) := sub_eq_zero.1 ((smul_eq_zero.1 k).resolve_left (sub_ne_zero.2 ne))
  exact n1 ⟨by rw [gv] at h1; exact add_right_cancel h1, gv⟩

theorem cube (C : Submodule F (X → V)) {D A : ℕ} (hD : ∀ c ∈ C, c ≠ 0 → #{x | c x = 0} ≤ D)
    (u v : X → V) (Z : Finset F) (hZ : ∀ z ∈ Z, Bad C u v A z) :
    #Z * A ^ 3 ≤ (Fintype.card X + 1) * Fintype.card X ^ 3 + #Z * (D * Fintype.card X ^ 2) := by
  choose! P hP S hA hS hN using hZ
  set n := Fintype.card X
  have third : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → #{c ∈ Z | D < #(S a ∩ S b ∩ S c)} ≤ n := by
    intro a ha b hb ne
    have ab : a - b ≠ 0 := sub_ne_zero.2 ne
    set g := (a - b)⁻¹ • (P a - P b) with hg
    have gC : g ∈ C := C.smul_mem _ (C.sub_mem (hP a ha) (hP b hb))
    have fC : P a - a • g ∈ C := C.sub_mem (hP a ha) (C.smul_mem _ gC)
    refine line (u := u) (v := v) (f := P a - a • g) (g := g) _ fun c hc => ?_
    obtain ⟨cZ, big⟩ := mem_filter.1 hc
    have on : P c - (P a - a • g + c • g) = 0 := by
      by_contra nz
      refine absurd (hD _ (C.sub_mem (hP c cZ) (C.add_mem fC (C.smul_mem _ gC))) nz) (not_le.2 (big.trans_le (card_le_card fun x hx => ?_)))
      simp only [mem_inter] at hx
      have gx : g x = v x := by
        simp only [hg, Pi.smul_apply, Pi.sub_apply, hS a ha x hx.1.1, hS b hb x hx.1.2]
        rw [show u x + a • v x - (u x + b • v x) = (a - b) • v x by module, smul_smul, inv_mul_cancel₀ ab, one_smul]
      simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, gx, hS a ha x hx.1.1, hS c cZ x hx.2]
      module
    by_contra no
    refine hN c cZ ⟨_, fC, _, gC, fun x hx => ?_⟩
    by_contra nx
    refine no ⟨x, ?_, nx⟩
    rw [← hS c cZ x hx, sub_eq_zero.1 on]; simp
  have inner : ∀ a ∈ Z, ∀ b ∈ Z, ∑ c ∈ Z, #(S a ∩ S b ∩ S c) ≤ #Z * D + n * n + if a = b then #Z * n else 0 := by
    intro a ha b hb
    have le : ∀ c, #(S a ∩ S b ∩ S c) ≤ n := fun c => card_le_univ _
    split_ifs with e
    · exact (sum_le_card_nsmul _ _ _ fun c _ => le c).trans (by simp)
    · calc _ ≤ ∑ c ∈ Z, (D + if D < #(S a ∩ S b ∩ S c) then n else 0) :=
            sum_le_sum fun c _ => by have := le c; split_ifs <;> omega
        _ = #Z * D + #{c ∈ Z | D < #(S a ∩ S b ∩ S c)} * n := by
            rw [sum_add_distrib, ← sum_filter]; simp
        _ ≤ _ := by have := Nat.mul_le_mul_right n (third a ha b hb e); omega
  have up : ∑ a ∈ Z, ∑ b ∈ Z, ∑ c ∈ Z, #(S a ∩ S b ∩ S c) ≤ #Z * (#Z * (#Z * D + n * n) + #Z * n) := by
    refine (sum_le_card_nsmul _ _ _ fun a ha => ?_).trans (smul_eq_mul _ _).le
    refine (sum_le_sum (inner a ha)).trans ?_
    rw [sum_add_distrib, sum_ite_eq]; simp [ha]
  let i : F → X → ℕ := fun z x => if x ∈ S z then 1 else 0
  have ci : ∀ T : Finset X, #T = ∑ x, if x ∈ T then 1 else 0 := fun T => by simp
  have cube : ∑ x, (∑ z ∈ Z, i z x) ^ 3 = ∑ a ∈ Z, ∑ b ∈ Z, ∑ c ∈ Z, #(S a ∩ S b ∩ S c) := by
    simp only [pow_three, mul_sum, sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
    rw [ci]; refine sum_congr rfl fun x _ => ?_
    by_cases h1 : x ∈ S a <;> by_cases h2 : x ∈ S b <;> by_cases h3 : x ∈ S c <;> simp [i, h1, h2, h3]
  have lo : #Z * A ≤ ∑ x, ∑ z ∈ Z, i z x := by
    rw [sum_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun z hz => (hA z hz).trans (ci _).le
  have pm : (∑ x, ∑ z ∈ Z, i z x) ^ 3 ≤ n ^ 2 * ∑ x, (∑ z ∈ Z, i z x) ^ 3 :=
    pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.zero_le _) 2
  have all : (#Z * A) ^ 3 ≤ n ^ 2 * (#Z * (#Z * (#Z * D + n * n) + #Z * n)) :=
    (Nat.pow_le_pow_left lo 3).trans (pm.trans (Nat.mul_le_mul_left _ (cube.le.trans up)))
  rcases Nat.eq_zero_or_pos #Z with z | pos
  · simp [z]
  · refine Nat.le_of_mul_le_mul_left (c := #Z ^ 2) ?_ (by positivity)
    calc _ = (#Z * A) ^ 3 := by ring
      _ ≤ _ := all
      _ = _ := by ring

/-- Tuples of polynomials of degree at most D, evaluated at the points. -/
def RS (I : Type) (pt : X → F) (D : ℕ) : Submodule F (X → I → F) where
  carrier := {w | ∀ i, ∃ p : Polynomial F, p.natDegree ≤ D ∧ ∀ x, w x i = p.eval (pt x)}
  zero_mem' _ := ⟨0, by simp, by simp⟩
  add_mem' h h' i := by
    obtain ⟨p, d, e⟩ := h i; obtain ⟨p', d', e'⟩ := h' i
    exact ⟨p + p', (Polynomial.natDegree_add_le _ _).trans (max_le d d'), fun x => by simp [e, e']⟩
  smul_mem' a _ h i := by
    obtain ⟨p, d, e⟩ := h i
    exact ⟨a • p, (Polynomial.natDegree_smul_le _ _).trans d, fun x => by simp [e]⟩

/-- Any width, any field, any distinct points: at most E bad coins once (n+1) n^3 < (E+1)(A^3 - D n^2). -/
theorem rs_cube {I : Type} {pt : X → F} (inj : Function.Injective pt) {n D A E : ℕ} (hn : Fintype.card X = n)
    (hE : (n + 1) * n ^ 3 + (E + 1) * (D * n ^ 2) < (E + 1) * A ^ 3)
    (u v : X → I → F) (Z : Finset F) (hZ : ∀ z ∈ Z, Bad (RS I pt D) u v A z) : #Z ≤ E := by
  by_contra big
  obtain ⟨Y, sub, hY⟩ := exists_subset_card_eq (not_le.1 big : E + 1 ≤ #Z)
  have := cube (RS I pt D) (D := D) (fun c hc nz => by
    obtain ⟨x0, hx⟩ := Function.ne_iff.1 nz
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    obtain ⟨p, d, e⟩ := hc i
    have p0 : p ≠ 0 := by rintro rfl; exact hi (by simp [e])
    refine le_trans (card_le_card_of_injOn pt (t := p.roots.toFinset) (fun x hx => ?_) inj.injOn)
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans d))
    have : c x = 0 := by simpa using hx
    simp [p0, ← e, this]) u v Y fun z hz => hZ z (sub hz)
  rw [hY, hn] at this
  exact absurd this (not_le.2 hE)

end Cube
#print axioms Cube.cube
#print axioms Cube.rs_cube
