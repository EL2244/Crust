import AlgebraicRounds
import BackEndCommonLemmas

/-! Digest-first coset leaves.  (sh + Ts, sh + Ts') is uniform on pairs, so for ANY f
and any column digest u the leaf digest given the key has mean χ² ≤ |D|/|S| against f's law. -/
open Finset
namespace SampledLists
open UniformProbability (Pr)
variable {K : Type} [Field K] [Fintype K] {l : ℕ}
/-- key (al_0..al_l, sh): sh_i + Σ_n al_(i+n) s_n, i < 2 -/
def coset (k : (Fin (l + 1) → K) × K × K) (s : Fin l → K) : K × K :=
  (k.2.1 + ∑ n, k.1 n.castSucc * s n, k.2.2 + ∑ n, k.1 n.succ * s n)

lemma Pr_surj {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] (f : A →+ B)
    (h : Function.Surjective f) (p : B → Prop) : Pr (fun a => p (f a)) = Pr p := by
  choose g hg using h
  refine Bal.pr ⟨f.ker, inferInstance, ⟨0⟩, fun a => ⟨a - g (f a), by simp [hg]⟩, fun a b e => ?_,
    fun z => ⟨z.2.1 + g z.1, ?_⟩⟩ p
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    have := e.2; rwa [e.1, sub_left_inj] at this
  · have : f z.2.1 = 0 := z.2.2
    ext <;> simp [this, hg]

theorem coset_pair {s s' : Fin l → K} (h : s ≠ s') (p : (K × K) × K × K → Prop) :
    Pr (fun k => p (coset k s, coset k s')) = Pr p := by
  classical
  obtain ⟨n, hn, mx⟩ := exists_max_image (univ.filter fun n => s n - s' n ≠ 0) id
    (by obtain ⟨n, e⟩ := Function.ne_iff.1 h; exact ⟨n, by simpa [sub_eq_zero] using e⟩)
  have d0 : s n - s' n ≠ 0 := (mem_filter.1 hn).2
  refine Pr_surj (AddMonoidHom.mk' (fun k => (coset k s, coset k s')) fun a b => by
    ext <;> simp [coset, add_mul, sum_add_distrib] <;> ring) (fun ⟨⟨a, b⟩, c, d⟩ => ?_) p
  let e : Fin (l + 1) → K := Pi.single n.castSucc ((a - c) / (s n - s' n))
  let al := e + Pi.single n.succ ((b - d - ∑ m, e m.succ * (s m - s' m)) / (s n - s' n))
  have h1 : ∑ m, al m.castSucc * (s m - s' m) = a - c := by
    rw [sum_eq_single n (fun m _ c => ?_) (by simp)]
    · simp [al, e, (Fin.castSucc_lt_succ (i := n)).ne, d0]
    by_cases z : s m - s' m = 0
    · rw [z, mul_zero]
    have : m.castSucc ≠ n.succ := fun w => by
      have := congrArg Fin.val w; have : m.1 ≤ n.1 := mx m (by simpa using z); simp at *; omega
    simp [al, e, c, this]
  have h2 : ∑ m, al m.succ * (s m - s' m) = b - d := by
    simp [al, add_mul, sum_add_distrib, Pi.single_apply, d0]
  simp only [mul_sub, sum_sub_distrib] at h1 h2
  refine ⟨(al, a - ∑ m, al m.castSucc * s m, b - ∑ m, al m.succ * s m), ?_⟩
  ext <;> simp only [AddMonoidHom.mk'_apply, coset]
  exacts [by ring, by ring, by linear_combination -h1, by linear_combination -h2]

/-- mean χ² (written Σ P²/μ - 1) for any pairwise uniform family h -/
theorem chi_sq {Ky S C D : Type} [Fintype Ky] [Fintype S] [Fintype C] [Fintype D] [Nonempty S]
    (h : Ky → S → C) (h1 : ∀ s (p : C → Prop), Pr (fun k => p (h k s)) = Pr p)
    (h2 : ∀ s s', s ≠ s' → ∀ p : C × C → Prop, Pr (fun k => p (h k s, h k s')) = Pr p) (f : S → C → D) :
    Ex (fun k => ∑ d, Pr (fun s => f s (h k s) = d) ^ 2 / Pr fun z : S × C => f z.1 z.2 = d) ≤
      1 + Fintype.card D / Fintype.card S := by
  classical
  have sp : (0 : ℚ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have sw : ∀ {A B : Type} [Fintype A] [Fintype B] (g : A → B → ℚ),
      (Ex fun a => Ex fun b => g a b) = Ex fun b => Ex fun a => g a b := fun g => by
    unfold Ex; simp only [← sum_div]; rw [sum_comm, div_right_comm]
  have mu : ∀ d, Pr (fun z : S × C => f z.1 z.2 = d) = Ex fun s => Pr fun c => f s c = d := fun d => by
    simp only [Pr_eq_Ex, Ex_prod]
  have pm : ∀ {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (r : B → Prop),
      Pr (fun z : A × B => p z.1 ∧ r z.2) = Pr p * Pr r := fun p r => by
    rw [Pr_eq_Ex, Ex_prod, Pr_eq_Ex p, mul_comm, ← Ex_mul]
    congr 1; funext a
    by_cases c : p a
    · simp [c, Pr_eq_Ex]
    · simp [c, Ex]
  have k : ∀ d, Ex (fun k => Pr (fun s => f s (h k s) = d) ^ 2) ≤ Pr (fun z : S × C => f z.1 z.2 = d) *
      (Pr (fun z : S × C => f z.1 z.2 = d) + 1 / Fintype.card S) := fun d => by
    simp only [sq, ← pm, Pr_eq_Ex (Ω := S × S)]
    rw [sw, Ex_prod, mul_comm]
    nth_rewrite 2 [mu]
    rw [← Ex_mul]
    refine Ex_mono fun s => ?_
    have o : (1 : ℚ) / Fintype.card S = Ex fun s' => if s = s' then 1 else 0 := by simp [Ex]
    rw [mu, o, ← Ex_add, mul_comm, ← Ex_mul]
    refine Ex_mono fun s' => (Pr_eq_Ex _).ge.trans ?_
    by_cases c : s = s'
    · subst c
      simp only [and_self, ite_true, h1 s fun c => f s c = d]
      exact le_mul_of_one_le_right (UniformProbability.Pr_nonneg _) (le_add_of_nonneg_left (UniformProbability.Pr_nonneg _))
    · rw [ite_eq_right c, add_zero, ← pm]
      exact (h2 s s' c fun z => f s z.1 = d ∧ f s' z.2 = d).le
  rw [Ex_sum]
  refine (sum_le_sum (g := fun d => Pr (fun z : S × C => f z.1 z.2 = d) + 1 / Fintype.card S)
    fun d _ => ?_).trans ?_
  · simp only [div_eq_inv_mul _ (Pr _), Ex_mul]
    exact inv_mul_le_of_le_mul₀ (UniformProbability.Pr_nonneg _) (add_nonneg (UniformProbability.Pr_nonneg _) (by positivity)) (k d)
  · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one_div]
    simp only [Pr_eq_Ex, ← Ex_sum, sum_ite_eq, mem_univ, ite_true]
    exact add_le_add (Ex_const_le zero_le_one) le_rfl

theorem coset_chi {D : Type} [Fintype D] (u : K × K) (f : (Fin l → K) → K × K → D) :
    Ex (fun k => ∑ d, Pr (fun s => f s (u + coset k s) = d) ^ 2 /
      Pr fun z : (Fin l → K) × K × K => f z.1 z.2 = d) ≤ 1 + Fintype.card D / Fintype.card K ^ l := by
  have := chi_sq (fun k s => u + coset k s) (fun s p => (Pr_surj (AddMonoidHom.mk' (fun k => coset k s)
      fun a b => by ext <;> simp [coset, add_mul, sum_add_distrib] <;> ring)
      (fun c => ⟨(0, c), by simp [coset]⟩) fun c => p (u + c)).trans (Pr_equiv (Equiv.addLeft u) p))
    (fun s s' n p => (coset_pair n fun c => p ((u, u) + c)).trans (Pr_equiv (Equiv.addLeft (u, u)) p)) f
  simpa using this
end SampledLists
#print axioms SampledLists.coset_chi
