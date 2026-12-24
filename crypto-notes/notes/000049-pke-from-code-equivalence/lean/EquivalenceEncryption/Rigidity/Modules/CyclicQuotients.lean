import EquivalenceEncryption.Rigidity.Modules.Weyr

/-! # Factoring out a cyclic submodule (Lemma 10.2)

The difference `u(v) = μ(V) - μ(V / ⟨v⟩)` has only zeros and ones. The paper sees this over the algebraic closure. Here it comes
from counting homomorphisms: the squares of the entries add up to at most `dim ⟨v⟩`, which is also the sum of the entries. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset
open scoped Classical
variable {F U V Q : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [AddCommGroup Q] [Module F Q]
  {A : V →ₗ[F] V} {v : V} {R : Q →ₗ[F] Q} {q : V →ₗ[F] Q}

/-- The map `q` presents `(Q, R)` as the quotient `V / ⟨v⟩`. -/
structure IsQuotient (A : V →ₗ[F] V) (v : V) (R : Q →ₗ[F] Q) (q : V →ₗ[F] Q) : Prop where
  surjective : Function.Surjective q
  hom : q ∈ Hom A R
  ker : LinearMap.ker q = cyclic A v

/-- The operator of `V / ⟨v⟩`. -/
def quotientOperator (A : V →ₗ[F] V) (v : V) : V ⧸ cyclic A v →ₗ[F] V ⧸ cyclic A v :=
  (cyclic A v).mapQ (cyclic A v) A (invariant_cyclic A v)

theorem isQuotient_mkQ (A : V →ₗ[F] V) (v : V) : IsQuotient A v (quotientOperator A v) (cyclic A v).mkQ :=
  ⟨Submodule.mkQ_surjective _, mem_Hom.2 fun _ => rfl, Submodule.ker_mkQ _⟩

namespace IsQuotient

theorem eq_zero_iff (h : IsQuotient A v R q) {x : V} : q x = 0 ↔ x ∈ cyclic A v := SetLike.ext_iff.1 h.ker x

theorem exists_section (h : IsQuotient A v R q) : ∃ s : Q →ₗ[F] V, ∀ x, s (q x) - x ∈ cyclic A v := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h.surjective)
  exact ⟨s, fun x => h.eq_zero_iff.1 (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hs _)⟩

/-- The homomorphisms that kill `v` are those of the quotient. -/
theorem hom_inf_ker (h : IsQuotient A v R q) (B : U →ₗ[F] U) :
    Hom A B ⊓ LinearMap.ker (LinearMap.applyₗ v) = (Hom R B).map (LinearMap.lcomp F U q) := by
  ext τ
  constructor
  · rintro ⟨hom, kills⟩
    obtain ⟨s, hs⟩ := h.exists_section
    have same (x : V) : τ (s (q x)) = τ x := sub_eq_zero.1 <| by
      rw [← map_sub]
      exact cyclic_le (S := LinearMap.ker τ) kills (invariant_ker hom) (hs x)
    exact ⟨τ ∘ₗ s, h.surjective.forall.2 fun x => by simp [← h.hom x, same, hom x], LinearMap.ext same⟩
  · rintro ⟨σ, hom, rfl⟩
    exact ⟨fun x => by simp [h.hom x, hom _], show σ (q v) = 0 by rw [h.eq_zero_iff.2 (self_mem_cyclic A v), map_zero]⟩

variable [FiniteDimensional F V] [FiniteDimensional F Q] [FiniteDimensional F U]

omit [FiniteDimensional F Q] in
theorem finrank_add (h : IsQuotient A v R q) : finrank F Q + finrank F (cyclic A v) = finrank F V := by
  rw [← LinearMap.finrank_range_add_finrank_ker q, h.ker, LinearMap.range_eq_top.2 h.surjective, finrank_top]

theorem nullity_add (h : IsQuotient A v R q) (f : F[X]) :
    nullity R f + finrank F (cyclic A v) = nullity A f + finrank F ↥(LinearMap.range (aeval A f) ⊓ cyclic A v) := by
  have image : (LinearMap.range (aeval A f)).map q = LinearMap.range (aeval R f) := by
    ext y
    simp [h.surjective.exists, map_aeval h.hom]
  have split := Submodule.finrank_map_add_finrank_inf_ker q (LinearMap.range (aeval A f))
  rw [image, h.ker] at split
  linarith [rank_add_nullity A f, rank_add_nullity R f, h.finrank_add]

omit [FiniteDimensional F Q] in
theorem homDim_eq (h : IsQuotient A v R q) (B : U →ₗ[F] U) : homDim A B = homDim R B + finrank F (homImages A B v) := by
  rw [homDim, ← Submodule.finrank_map_add_finrank_inf_ker (LinearMap.applyₗ v) (Hom A B), h.hom_inf_ker, add_comm,
    Submodule.finrank_map_of_injective (LinearMap.lcomp_injective_of_surjective q h.surjective)]
  rfl

/-- The squared distance between `μ(V)` and `μ(V / ⟨v⟩)` is at most `dim ⟨v⟩`. -/
theorem homDim_add_le (h : IsQuotient A v R q) :
    homDim A A + homDim R R ≤ 2 * homDim A R + finrank F (cyclic A v) := by
  have image : (homImages A A v).map q ≤ homImages A R v := by
    rintro _ ⟨_, ⟨τ, hom, rfl⟩, rfl⟩
    exact ⟨q ∘ₗ τ, fun x => by simp [hom x, h.hom _], rfl⟩
  have kernel : homImages A A v ⊓ LinearMap.ker q ≤ cyclic A v := inf_le_right.trans h.ker.le
  linarith [h.homDim_eq A, h.homDim_eq R, homDim_comm A R, Submodule.finrank_mono image, Submodule.finrank_mono kernel,
    Submodule.finrank_map_add_finrank_inf_ker q (homImages A A v)]

end IsQuotient

/-- An integer vector whose squares add up to at most its sum has only zeros and ones. -/
theorem zero_or_one_of_sum_sq_le {ι : Type} {Z : Finset ι} {u : ι → ℤ} (h : ∑ i ∈ Z, u i ^ 2 ≤ ∑ i ∈ Z, u i) {i : ι}
    (hi : i ∈ Z) : u i = 0 ∨ u i = 1 := by
  have le (a : ℤ) : a ≤ a ^ 2 := Int.le_self_sq a
  have tight : u i ^ 2 ≤ u i := not_lt.1 fun lt => h.not_gt (sum_lt_sum (fun j _ => le _) ⟨i, hi, lt⟩)
  have root : u i * (u i - 1) = 0 := by linarith [le (u i)]
  exact (mul_eq_zero.1 root).imp_right sub_eq_zero.1

variable [FiniteDimensional F V] [FiniteDimensional F Q] [FiniteDimensional F U]

theorem IsQuotient.weyr_sub_weyr (h : IsQuotient A v R q) (ν : Index F) :
    (weyr A ν - weyr R ν : ℤ) = 0 ∨ (weyr A ν - weyr R ν : ℤ) = 1 := by
  obtain ⟨Z, hA, hR, mem⟩ : ∃ Z, (weyr A).support ⊆ Z ∧ (weyr R).support ⊆ Z ∧ ν ∈ Z :=
    ⟨(weyr A).support ∪ (weyr R).support ∪ {ν}, by simp +contextual [subset_iff]⟩
  refine zero_or_one_of_sum_sq_le (u := fun ν => weyr A ν - weyr R ν) ?_ mem
  have squares := h.homDim_add_le
  have entries := h.finrank_add
  rw [homDim_eq_sum hA, homDim_eq_sum hA, homDim_eq_sum hR] at squares
  rw [← sum_weyr hA, ← sum_weyr hR] at entries
  zify at squares entries
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp only [sq]
  linarith

/-- The indices at which `u(v) = μ(V) - μ(V / ⟨v⟩)` is not zero. -/
def weyrDrop (A : V →ₗ[F] V) (v : V) : Finset (Index F) := {ν ∈ (weyr A).support | weyr (quotientOperator A v) ν < weyr A ν}

theorem weyrDrop_subset (A : V →ₗ[F] V) (v : V) : weyrDrop A v ⊆ (weyr A).support := filter_subset ..

/-- **Lemma 10.2(a).** The entries of `u(v)` are 0 and 1. -/
theorem IsQuotient.weyr_eq (h : IsQuotient A v R q) (ν : Index F) : weyr A ν = weyr R ν + if ν ∈ weyrDrop A v then 1 else 0 := by
  have same : weyr (quotientOperator A v) = weyr R :=
    weyr_congr fun f => Nat.add_right_cancel (((isQuotient_mkQ A v).nullity_add f).trans (h.nullity_add f).symm)
  have difference := h.weyr_sub_weyr ν
  simp only [weyrDrop, mem_filter, Finsupp.mem_support_iff, same]
  split_ifs <;> omega

theorem IsQuotient.support_subset (h : IsQuotient A v R q) : (weyr R).support ⊆ (weyr A).support := fun ν => by
  simp only [Finsupp.mem_support_iff, h.weyr_eq ν]
  omega

theorem IsQuotient.sum_weyr_mul (h : IsQuotient A v R q) (Z : Finset (Index F)) (f : Index F → ℕ) :
    ∑ ν ∈ Z, weyr A ν * f ν = ∑ ν ∈ Z, weyr R ν * f ν + ∑ ν ∈ Z ∩ weyrDrop A v, f ν := by
  simp only [h.weyr_eq, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_mem]

theorem IsQuotient.sum_weyr_eq (h : IsQuotient A v R q) (Z : Finset (Index F)) :
    ∑ ν ∈ Z, weyr A ν = ∑ ν ∈ Z, weyr R ν + #(Z ∩ weyrDrop A v) := by
  simpa using h.sum_weyr_mul Z fun _ => 1

/-- **Lemma 10.2(a).** There are `dim ⟨v⟩` ones. -/
theorem card_weyrDrop (A : V →ₗ[F] V) (v : V) : #(weyrDrop A v) = finrank F (cyclic A v) := by
  have h := isQuotient_mkQ A v
  have sum := h.sum_weyr_eq (weyr A).support
  rw [sum_weyr subset_rfl, sum_weyr h.support_subset, inter_eq_right.2 (weyrDrop_subset A v), ← h.finrank_add] at sum
  omega

theorem weyrDrop_nonempty (A : V →ₗ[F] V) (nonzero : v ≠ 0) : (weyrDrop A v).Nonempty := by
  rw [← card_ne_zero, card_weyrDrop, Ne, Submodule.finrank_eq_zero]
  exact fun bot => nonzero (by simpa [bot] using self_mem_cyclic A v)

/-- **Lemma 10.2(b).** `u(v) · μ(U)` is the dimension of the space of images of `v` in `U`. -/
theorem sum_weyrDrop (A : V →ₗ[F] V) (B : U →ₗ[F] U) (v : V) : ∑ ν ∈ weyrDrop A v, weyr B ν = finrank F (homImages A B v) := by
  have h := isQuotient_mkQ A v
  have sum := h.sum_weyr_mul (weyr A).support (weyr B)
  rw [← homDim_eq_sum subset_rfl, ← homDim_eq_sum h.support_subset, inter_eq_right.2 (weyrDrop_subset A v), h.homDim_eq] at sum
  omega

/-- The ones among the indices of `F[X] / (π ^ a)` count the dimensions of `⟨v⟩` outside the image of `π(A) ^ a`. -/
theorem card_block_inter_weyrDrop (A : V →ₗ[F] V) (v : V) {π : F[X]} (hπ : MonicIrreducible π) (a : ℕ) :
    #(block π a ∩ weyrDrop A v) + finrank F ↥(LinearMap.range (aeval A (π ^ a)) ⊓ cyclic A v) = finrank F (cyclic A v) := by
  have h := isQuotient_mkQ A v
  have sum := h.sum_weyr_eq (block π a)
  rw [sum_weyr_block _ hπ, sum_weyr_block _ hπ] at sum
  linarith [h.nullity_add (π ^ a)]

end EquivalenceEncryption.Rigidity
