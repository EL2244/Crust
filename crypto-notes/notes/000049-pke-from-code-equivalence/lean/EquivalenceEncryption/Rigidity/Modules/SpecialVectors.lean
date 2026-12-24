import EquivalenceEncryption.Rigidity.Modules.CyclicQuotients

/-! # Each zero of `u(v)` puts linear conditions on `v` (Lemma 10.3)

If `u(v)` vanishes at many indices of a summand `F[X] / (π ^ e)`, then the component of `v` in that summand is divisible by a high
power of `π`. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset
open scoped Classical
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : V →ₗ[F] V}

namespace Decomposition
variable (D : Decomposition A)

/-- The projection on one summand, described by its kernel. -/
theorem exists_projection (i : D.Summand) :
    ∃ τ : V →ₗ[F] V, ∀ f, τ (combination A D.generator f) = 0 ↔ D.prime i ^ D.exponent i ∣ f i := by
  obtain ⟨τ, hom, value⟩ := D.exists_hom (B := A) (fun j => if j = i then D.generator j else 0) fun j => by
    split_ifs
    exacts [D.order j, map_zero _]
  refine ⟨τ, fun f => ?_⟩
  have image : τ (combination A D.generator f) = combination A D.generator fun j => if j = i then f j else 0 :=
    (map_combination hom f).trans (sum_congr rfl fun j _ => by simp only [value]; split_ifs <;> simp)
  rw [image, D.combination_eq_zero_iff]
  exact ⟨fun all => by simpa using all i, fun dvd j => by split_ifs with h; exacts [h ▸ dvd, dvd_zero _]⟩

/-- The vectors whose component in each summand `i` is divisible by `prime i ^ a i`. -/
def divisible (a : D.Summand → ℕ) : Submodule F V :=
  LinearMap.range (combination A fun i => aeval A (D.prime i ^ a i) (D.generator i))

theorem combination_shifted (a : D.Summand → ℕ) (f : D.Summand → F[X]) :
    combination A (fun i => aeval A (D.prime i ^ a i) (D.generator i)) f =
      combination A D.generator fun i => D.prime i ^ a i * f i := by
  simp only [combination_apply, mul_comm _ (f _), aeval_mul_apply]

theorem finrank_divisible (a : D.Summand → ℕ) : finrank F (D.divisible a) = ∑ i, (D.exponent i - a i) * (D.prime i).natDegree := by
  rw [divisible, finrank_range_of_ker _ (fun i => D.prime i ^ (D.exponent i - a i)) fun i => (D.irreducible i).pow_ne_zero _]
  · simp only [natDegree_pow]
  · simp only [combination_shifted, combination_eq_zero_iff, (D.irreducible _).pow_dvd_pow_mul, implies_true]

variable [FiniteDimensional F V]

/-- If `π` divides the component of `v` only `a` times, then `u(v)` is 1 at all but `a deg π` indices of the summand. -/
theorem le_card_inter_weyrDrop {f : D.Summand → F[X]} {i : D.Summand} {a : ℕ} {u : F[X]} (component : f i = D.prime i ^ a * u)
    (coprime : IsCoprime (D.prime i) u) :
    (D.exponent i - a) * (D.prime i).natDegree ≤ #(D.indices i ∩ weyrDrop A (combination A D.generator f)) := by
  obtain ⟨τ, kernel⟩ := D.exists_projection i
  generalize hv : combination A D.generator f = v
  have multiple (s : Unit → F[X]) : combination A (fun _ => v) s = aeval A (s ()) v := by simp [combination_apply]
  -- The projection of `⟨v⟩` is cyclic of order `π ^ (e - a)`.
  have order := finrank_range_of_ker (τ.comp (combination A fun _ : Unit => v)) (fun _ => D.prime i ^ (D.exponent i - a))
    (fun _ => (D.irreducible i).pow_ne_zero _) fun s => by
      rw [LinearMap.comp_apply, multiple, ← hv, aeval_combination, kernel, component, mul_left_comm,
        (D.irreducible i).pow_dvd_pow_mul]
      exact ⟨fun dvd _ => coprime.pow_left.dvd_of_dvd_mul_right dvd, fun dvd => (dvd ()).mul_right _⟩
  rw [Fintype.sum_unique, natDegree_pow] at order
  have image : LinearMap.range (τ.comp (combination A fun _ : Unit => v)) ≤ (cyclic A v).map τ := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, aeval_mem_cyclic A (s ()) v, congrArg τ (multiple s).symm⟩
  -- The projection kills the image of `π(A) ^ e`.
  have killed : LinearMap.range (aeval A (D.prime i ^ D.exponent i)) ⊓ cyclic A v ≤ cyclic A v ⊓ LinearMap.ker τ := by
    rintro _ ⟨⟨x, rfl⟩, mem⟩
    obtain ⟨g, rfl⟩ := D.spans x
    exact ⟨mem, LinearMap.mem_ker.2 (by rw [aeval_combination, kernel]; exact dvd_mul_right _ _)⟩
  linarith [Submodule.finrank_mono image, Submodule.finrank_mono killed, Submodule.finrank_map_add_finrank_inf_ker τ (cyclic A v),
    card_block_inter_weyrDrop A v (D.irreducible i) (D.exponent i)]

end Decomposition

/-- **Lemma 10.3.** The vectors `v` for which `u(v)` vanishes on `J` lie in one subspace of codimension at least `μ_J`. -/
theorem exists_subspace_of_disjoint [FiniteDimensional F V] (A : V →ₗ[F] V) (J : Finset (Index F)) :
    ∃ W : Submodule F V, finrank F W + ∑ ν ∈ J, weyr A ν ≤ finrank F V ∧ ∀ v, Disjoint (weyrDrop A v) J → v ∈ W := by
  obtain ⟨D⟩ := nonempty_decomposition A
  -- In each summand, take the largest submodule whose codimension `a deg π` is at least its share of `μ_J`.
  have whole (i : D.Summand) : #(J ∩ D.indices i) ≤ D.exponent i * (D.prime i).natDegree :=
    (card_le_card inter_subset_right).trans (card_block ..).le
  have enough (i : D.Summand) : ∃ a, #(J ∩ D.indices i) ≤ a * (D.prime i).natDegree := ⟨_, whole i⟩
  refine ⟨D.divisible fun i => Nat.find (enough i), ?_, D.spans.forall.2 fun f disjoint => ?_⟩
  · rw [D.finrank_divisible, D.sum_weyr, D.finrank_eq, ← sum_add_distrib]
    refine sum_le_sum fun i _ => (Nat.add_le_add_left (Nat.find_spec (enough i)) _).trans ?_
    rw [← add_mul, Nat.sub_add_cancel (Nat.find_min' (enough i) (whole i))]
  have divides (i : D.Summand) : D.prime i ^ Nat.find (enough i) ∣ f i := by
    by_contra fails
    obtain ⟨a, lt, u, component, coprime⟩ := (D.irreducible i).exists_eq_pow_mul fails
    have ones := D.le_card_inter_weyrDrop component coprime
    have room : #(D.indices i ∩ weyrDrop A (combination A D.generator f) ∪ J ∩ D.indices i) ≤ #(D.indices i) :=
      card_le_card (union_subset inter_subset_left inter_subset_right)
    rw [card_union_of_disjoint (disjoint.mono inter_subset_right inter_subset_left), card_block] at room
    rw [Nat.sub_mul] at ones
    exact Nat.find_min (enough i) lt (by omega)
  choose s hs using divides
  exact ⟨s, (D.combination_shifted _ s).trans (congrArg _ (funext hs).symm)⟩

end EquivalenceEncryption.Rigidity
