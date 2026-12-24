import Mathlib
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset
namespace ZeroErrorEncodings
/-- second-moment (leftover hash) bound for pairwise independent events of density 1/p. -/
theorem lhl {Ω J : Type*} [Fintype Ω] [DecidableEq J] (𝒮 : Finset J) (hne : 𝒮.Nonempty) (p : ℝ)
    (I : J → Ω → ℝ) (hI : ∀ s ω, I s ω * I s ω = I s ω)
    (h1 : ∀ s ∈ 𝒮, p * ∑ ω, I s ω = Fintype.card Ω)
    (h2 : ∀ s ∈ 𝒮, ∀ t ∈ 𝒮, s ≠ t → p ^ 2 * ∑ ω, I s ω * I t ω = Fintype.card Ω)
    (g : Ω → ℝ) (g0 : ∀ ω, 0 ≤ g ω) (g1 : ∀ ω, g ω ≤ 1) :
    |(∑ s ∈ 𝒮, p * ∑ ω, I s ω * g ω) / #𝒮 - ∑ ω, g ω|
      ≤ Fintype.card Ω * (√((p - 1) / #𝒮) / 2) := by
  have M0 : (0:ℝ) < #𝒮 := by exact_mod_cast hne.card_pos
  set d : Ω → ℝ := fun ω => ∑ s ∈ 𝒮, (p * I s ω - 1) with hd
  have d0 : ∑ ω, d ω = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun s hs => ?_
    simp [sum_sub_distrib, ← mul_sum, h1 s hs]
  have d2 : ∑ ω, d ω ^ 2 = #𝒮 * ((p - 1) * Fintype.card Ω) := by
    simp only [hd, sq, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun s hs => ?_
    rw [sum_comm]
    have e : ∀ t ∈ 𝒮, ∑ ω, (p * I s ω - 1) * (p * I t ω - 1)
        = p ^ 2 * ∑ ω, I s ω * I t ω - Fintype.card Ω := by
      intro t ht
      have : ∀ ω, (p * I s ω - 1) * (p * I t ω - 1)
        = p ^ 2 * (I s ω * I t ω) - p * I s ω - p * I t ω + 1 := by intro ω; ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1 s hs, h1 t ht]
      simp
    rw [sum_eq_single_of_mem s hs, e s hs]
    · simp only [hI]; rw [sq, mul_assoc, h1 s hs]; ring
    · intro t ht hts; rw [e t ht, h2 s hs t ht hts.symm, sub_self]
  have eq : (∑ s ∈ 𝒮, p * ∑ ω, I s ω * g ω) / #𝒮 - ∑ ω, g ω
      = (∑ ω, (g ω - 1/2) * d ω) / #𝒮 := by
    have : ∑ ω, (g ω - 1/2) * d ω = ∑ ω, g ω * d ω := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, d0]; simp
    rw [this, eq_div_iff M0.ne', sub_mul, div_mul_cancel₀ _ M0.ne']
    simp only [hd, mul_sum, sum_mul]
    rw [sum_comm (s := 𝒮), ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [mul_sub, sum_sub_distrib, mul_one, sum_const, nsmul_eq_mul]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun ω => g ω - 1/2) d
  have q : ∑ ω, (g ω - 1/2) ^ 2 ≤ Fintype.card Ω * (1/4 : ℝ) := by
    rw [← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun ω _ => by nlinarith [g0 ω, g1 ω]
  have dn : 0 ≤ ∑ ω, d ω ^ 2 := by positivity
  have cs2 := cs.trans (mul_le_mul_of_nonneg_right q dn)
  rw [eq]
  have R : (Fintype.card Ω : ℝ) * (√((p - 1) / #𝒮) / 2)
      = √((Fintype.card Ω / 2) ^ 2 * ((p - 1) / #𝒮)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [R]; apply Real.abs_le_sqrt
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine cs2.trans (le_of_eq ?_); rw [d2]; field_simp; ring

lemma fiber {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) (b : B) :
    Fintype.card B * #{a | f a = b} = Fintype.card A := by
  rw [← card_univ (α := A), card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp),
    ← smul_eq_mul, ← card_univ, ← sum_const]
  exact sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf y)

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
def ss (S : Finset ι) : (ι → G) →+ G where
  toFun c := ∑ e ∈ S, c e
  map_zero' := by simp
  map_add' := by simp [sum_add_distrib]
lemma ss_single (S : Finset ι) (a) (x : G) : ss S (Pi.single a x) = if a ∈ S then x else 0 := by
  simp [ss, Pi.single_apply]

/-- universality of S ↦ sum_S c: collision probability exactly 1/|G| -/
theorem universal (S T : Finset ι) (h : S ≠ T) :
    Fintype.card G * #{c : ι → G | ∑ e ∈ S, c e = ∑ e ∈ T, c e} = Fintype.card (ι → G) := by
  rw [← fiber (ss S - ss T : (ι → G) →+ G) ?_ 0]
  · simp only [AddMonoidHom.sub_apply, sub_eq_zero]; rfl
  obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ S ↔ a ∈ T) := by by_contra! h'; exact h (Finset.ext h')
  intro x
  by_cases hs : a ∈ S
  · exact ⟨Pi.single a x, by simp_all [ss_single]⟩
  · exact ⟨Pi.single a (-x), by simp_all [ss_single]⟩

theorem uniform (S : Finset ι) (h : S.Nonempty) (b : G) :
    Fintype.card G * #{c : ι → G | ∑ e ∈ S, c e = b} = Fintype.card (ι → G) := by
  obtain ⟨a, ha⟩ := h
  exact fiber (ss (G := G) S) (fun x => ⟨Pi.single a x, by simp [ss_single, ha]⟩) b

theorem pairwise (S T : Finset ι) (h : S ≠ T) (hc : #S = #T) (b b' : G) :
    Fintype.card G ^ 2 * #{c : ι → G | ∑ e ∈ S, c e = b ∧ ∑ e ∈ T, c e = b'}
      = Fintype.card (ι → G) := by
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ S, a ∉ T := by
    by_contra! h'; exact h (eq_of_subset_of_card_le h' hc.ge)
  obtain ⟨a', hb, hb'⟩ : ∃ a ∈ T, a ∉ S := by
    by_contra! h'; exact h (eq_of_subset_of_card_le h' hc.le).symm
  rw [← fiber ((ss S).prod (ss T)) ?_ (b, b')]
  · simp [ss, sq]
  rintro ⟨x, y⟩
  exact ⟨Pi.single a x + Pi.single a' y, by simp [ss_single, *]⟩

/-- birthday bound -/
theorem collide : Fintype.card G * #{c : ι → G | ¬ Function.Injective c}
    ≤ (Fintype.card ι).choose 2 * Fintype.card (ι → G) := by
  have : ({c : ι → G | ¬ Function.Injective c} : Finset _) ⊆ (powersetCard 2 (univ : Finset ι)).biUnion
      fun P => {c | ∀ a ∈ P, ∀ b ∈ P, c a = c b} := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hc
    obtain ⟨a, b, h, hab⟩ := hc
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    exact ⟨{a, b}, ⟨subset_univ _, card_pair hab⟩, by simp [h]⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card this).trans card_biUnion_le)).trans ?_
  rw [mul_sum, ← card_univ (α := ι), ← card_powersetCard, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun P hP => ?_
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hP).2
  rw [← universal (G := G) {a} {b} (by simpa using hab)]
  refine Nat.mul_le_mul_left _ (card_le_card fun c hc => ?_)
  simp only [mem_filter, mem_univ, true_and, sum_singleton] at hc ⊢
  exact hc a (by simp) b (by simp)

/-- the multiset law: any symmetric [0,1]-test sees (c | sum_S c = b) and uniform c within
(1/2) sqrt((|G|-1)/C(|ι|,|S|)), for every b (no averaging over b, any finite abelian group). -/
theorem sym_lhl (S : Finset ι) (hS : S.Nonempty) (b : G) (g : (ι → G) → ℝ)
    (g0 : ∀ c, 0 ≤ g c) (g1 : ∀ c, g c ≤ 1) (hg : ∀ (σ : Equiv.Perm ι) c, g (c ∘ σ) = g c) :
    |Fintype.card G * ∑ c with ∑ e ∈ S, c e = b, g c - ∑ c, g c|
      ≤ Fintype.card (ι → G) * (√((Fintype.card G - 1) / (Fintype.card ι).choose #S) / 2) := by
  have hm : S ∈ powersetCard #S (univ : Finset ι) := by simp
  have H := lhl (powersetCard #S (univ : Finset ι)) ⟨S, hm⟩ (Fintype.card G)
    (fun T (c : ι → G) => if ∑ e ∈ T, c e = b then 1 else 0) (by intro s c; split_ifs <;> simp)
    (by
      intro T hT
      have : T.Nonempty := by rw [← card_pos, (mem_powersetCard.1 hT).2]; exact hS.card_pos
      rw [sum_boole]; exact_mod_cast uniform T this b)
    (by
      intro T hT T' hT' h
      simp only [ite_zero_mul_ite_zero, mul_one, sum_boole]
      exact_mod_cast pairwise T T' h
        ((mem_powersetCard.1 hT).2.trans (mem_powersetCard.1 hT').2.symm) b b) g g0 g1
  have E : ∀ T ∈ powersetCard #S (univ : Finset ι),
      (Fintype.card G : ℝ) * ∑ c : ι → G, (if ∑ e ∈ T, c e = b then 1 else 0) * g c
       = Fintype.card G * ∑ c with ∑ e ∈ S, c e = b, g c := by
    intro T hT
    obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_map_finset_eq S T (mem_powersetCard.1 hT).2.symm
    congr 1
    rw [sum_filter]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl G)) _ _ fun c => ?_
    have : (Equiv.arrowCongr σ.symm (Equiv.refl G)) c = c ∘ σ := by ext; simp
    rw [this, hg]; simp
  rw [sum_congr rfl E, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (by
    exact_mod_cast (card_pos.2 ⟨S, hm⟩).ne'), card_powersetCard, card_univ] at H
  exact H
example := sym_lhl (G := ZMod 5) ({0, 1} : Finset (Fin 4)) (by simp) 3
  (fun c => if ∑ e, c e ^ 2 = 0 then 1 else 0) (by intro; positivity)
  (by intro; split_ifs <;> simp) (by intro σ c; simp [Equiv.sum_comp σ fun e => c e ^ 2])
end ZeroErrorEncodings
#print axioms ZeroErrorEncodings.sym_lhl
#print axioms ZeroErrorEncodings.lhl
#print axioms ZeroErrorEncodings.universal
#print axioms ZeroErrorEncodings.uniform
#print axioms ZeroErrorEncodings.pairwise
#print axioms ZeroErrorEncodings.collide
