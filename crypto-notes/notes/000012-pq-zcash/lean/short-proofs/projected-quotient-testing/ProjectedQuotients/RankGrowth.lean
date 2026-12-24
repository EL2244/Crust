import ProjectedQuotients.ClaimDefinitions
/-! `grow_two`, without an algebraic closure. -/
open Polynomial Finset Module
namespace ProjQuotientTest
variable {B V : Type} [Field B] [AddCommGroup V] [Module B V] [Module B[X] V] [IsScalarTower B B[X] V]
  (tf : ∀ (f : B[X]) (u : V), f • u = 0 → f = 0 ∨ u = 0)

/-- the vectors in `B(X) a` -/
def Tor (B : Type) [Field B] [Module B[X] V] (a : V) : Submodule B[X] V where
  carrier := {b | ∃ s : B[X], s ≠ 0 ∧ ∃ t : B[X], s • b = t • a}
  zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
  add_mem' := by
    rintro b b' ⟨s, s0, t, e⟩ ⟨s', s0', t', e'⟩
    exact ⟨s * s', mul_ne_zero s0 s0', s' * t + s * t', by
      rw [smul_add, add_smul, mul_smul s s' b', e', mul_comm s s', mul_smul s' s b, e, mul_smul, mul_smul]⟩
  smul_mem' := by
    rintro c b ⟨s, s0, t, e⟩
    exact ⟨s, s0, c * t, by rw [smul_comm, e, mul_smul]⟩

include tf
lemma stable_bot {I : Submodule B V} [FiniteDimensional B I] (hI : I.map (Algebra.lsmul B B V (X : B[X])) ≤ I) :
    I = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
  have st : ∀ f : B[X], f • u ∈ I := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul]; exact I.add_mem hp hq
    | monomial n a =>
      rw [← smul_X_eq_monomial, smul_assoc]
      refine I.smul_mem _ ?_
      induction n with
      | zero => simpa using hu
      | succ n ih => rw [pow_succ', mul_smul]; exact hI ⟨_, ih, rfl⟩
  have e := degreeLTEquiv B (finrank B I + 1)
  have : FiniteDimensional B (degreeLT B (finrank B I + 1)) := e.symm.finiteDimensional
  let g : degreeLT B (finrank B I + 1) →ₗ[B] I := LinearMap.codRestrict I
    ((LinearMap.toSpanSingleton B[X] V u).restrictScalars B ∘ₗ Submodule.subtype _) fun f => st f.1
  obtain ⟨f, f1, f2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (g.ker_ne_bot_of_finrank_lt (by rw [e.finrank_eq]; simp))
  exact (tf f.1 u (congrArg Subtype.val (LinearMap.mem_ker.1 f1))).resolve_left fun z => f2 (Subtype.ext z)

lemma slow_growth : ∀ (n : ℕ) (𝒦 : Submodule B V) [FiniteDimensional B 𝒦], finrank B 𝒦 = n →
    finrank B (𝒦 ⊔ 𝒦.map (Algebra.lsmul B B V (X : B[X])) : Submodule B V) ≤ n + 1 →
    ∃ a, 𝒦 ≤ (Tor B a).restrictScalars B := by
  set mX : V →ₗ[B] V := Algebra.lsmul B B V (X : B[X]) with hX
  have inj : Function.Injective mX := (injective_iff_map_eq_zero _).2 fun u h => (tf X u h).resolve_left X_ne_zero
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro 𝒦 _ hn h
  set 𝒦' := 𝒦 ⊓ 𝒦.comap mX with hK
  have l1 : 𝒦' ≤ 𝒦 := inf_le_left
  have l2 : 𝒦'.map mX ≤ 𝒦 := Submodule.map_le_iff_le_comap.2 inf_le_right
  have := Submodule.finiteDimensional_of_le l1
  have r1 := Submodule.finrank_sup_add_finrank_inf_eq 𝒦 (𝒦.map mX)
  have r2 : finrank B (𝒦.map mX) = finrank B 𝒦 := (Submodule.equivMapOfInjective _ inj _).finrank_eq.symm
  have r3 : finrank B (𝒦 ⊓ 𝒦.map mX : Submodule B V) ≤ finrank B 𝒦' :=
    le_trans (Submodule.finrank_mono (by rintro _ ⟨h1, a, h2, rfl⟩; exact ⟨a, ⟨h2, h1⟩, rfl⟩))
      (Submodule.finrank_map_le mX 𝒦')
  by_cases st : 𝒦'.map mX ≤ 𝒦'
  · rw [stable_bot tf st, finrank_bot] at r3
    obtain ⟨a, ha⟩ := finrank_le_one_iff.1 (show finrank B 𝒦 ≤ 1 by omega)
    refine ⟨a, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := ha ⟨b, hb⟩
    exact ⟨1, one_ne_zero, C c, by rw [one_smul, C_eq_algebraMap, algebraMap_smul]; exact (congrArg Subtype.val hc).symm⟩
  · have r4 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left : 𝒦' ≤ 𝒦' ⊔ 𝒦'.map mX)
      fun z => st (le_sup_right.trans z.ge))
    have r5 := Submodule.finrank_mono (sup_le l1 l2)
    obtain ⟨a, ha⟩ := ih _ (by omega) 𝒦' rfl (by omega)
    refine ⟨a, (Submodule.eq_of_le_of_finrank_le (sup_le l1 l2) (by omega)).ge.trans (sup_le ha ?_)⟩
    rintro _ ⟨b, hb, rfl⟩
    exact (Tor B a).smul_mem X (ha hb)

omit tf in
theorem grow_two {W : Type} [Fintype W] (𝒦 : Submodule B (Vec B W)) [FiniteDimensional B 𝒦] (h : Rank2 𝒦) :
    finrank B 𝒦 + 2 ≤
      finrank B (𝒦 ⊔ 𝒦.map (Algebra.lsmul B B (Vec B W) (X : B[X])) : Submodule B (Vec B W)) := by
  by_contra hn
  obtain ⟨a, ha⟩ := slow_growth (fun f u => smul_eq_zero.1) _ 𝒦 rfl (by omega)
  obtain ⟨b, hb, b', hb', e⟩ := h
  obtain ⟨s, s0, t, e1⟩ := ha hb
  obtain ⟨s', s0', t', e2⟩ := ha hb'
  rw [LinearIndependent.pair_iff] at e
  have := (e (t' * s) (-(t * s')) (by
    rw [neg_smul, mul_smul, mul_smul, e1, e2, smul_comm, add_neg_cancel])).1
  have t0 := (mul_eq_zero.1 this).resolve_right s0
  exact s0' (e 0 s' (by rw [e2, t0]; simp)).2
end ProjQuotientTest
