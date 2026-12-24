import ThreeXors.Compression.Noise.NoisePolynomial

/-! # The noise is thin

Lemma 13.11(a): if each of two separated specifications is thin in U relative to the other, then their noise lies in U
(`block_mem`). Also, the noise is symmetric in the two specifications (`E_comm`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Chart

open Pke.Keys

variable {X G : Type} {A B : Chart X G} {U : Keys.Sub X} {g₀ : G} {m₀ : Table X}

namespace Tables
variable (T : Tables A B)

open Classical in
theorem withFrame_m (g : G) : (T.withFrame g₀ m₀).m g = if g = g₀ then m₀ else T.m g := by
  simp [withFrame, Function.update_apply]

@[simp] theorem withFrame_inr (j) : T.withFrame g₀ m₀ (.inr j) = T (.inr j) := by
  simp [withFrame]

variable {T}

/-- All tables stay in their spaces if the argument lies in M(g₀). -/
theorem withFrame_mem (hT : ∀ j, T j ∈ A.space B j) (hm : m₀ ∈ A.M B g₀) (j : Draw A B) :
    T.withFrame g₀ m₀ j ∈ A.space B j := by
  by_cases h : j = .inl g₀
  · simpa [h, withFrame, space] using hm
  · simpa [h, withFrame] using hT j

/-- The noise factor z_l lies in R(l). -/
theorem lane_mem (hA : A.Thin B U) (hT : ∀ j, T j ∈ A.space B j) {p : A.Lane → Table X} (hp : ∀ l, p l ∈ A.L l)
    (l : A.Lane) : T.lane p l ∈ A.R l :=
  add_mem
    (add_mem (Submodule.mem_sup_left (hT (.inr (.inl l)))) (Submodule.sum_mem _ fun e _ =>
      hA.helper l e (Submodule.mul_mem_mul (hT (.inl _)) (hT (.inr (.inr (.inl (l, e))))))))
    (Submodule.mem_sup_right (hA.leg l (Submodule.mul_mem_mul (hT (.inl _)) (hp l))))

end Tables

/-- The noise products lie in U if their factors lie in the spaces R(l). -/
theorem Thin.pairs_mem (hA : A.Thin B U) {z : A.Lane → Table X} (hz : ∀ l, z l ∈ A.R l) : pairs z ∈ U :=
  U.sum_mem fun π _ => hA.range π (Submodule.mul_mem_mul (hz _) (hz _))

theorem M_eq {g : G} (h : A.H g = ⊥) : A.M B g = B.S := by rw [M, h, sup_bot_eq]

variable [Fintype G]

/-- The noise, written as in formula (13.4). -/
theorem E_eq (T : Tables A B) (T' : Tables B A) :
    E T T' = ∑ g, T.m g * T'.m g + pairs (T.lane T'.w) + pairs (T'.lane T.w) := rfl

/-- Exchanging the given and the hidden tables does not change the noise. -/
theorem E_comm (T : Tables A B) (T' : Tables B A) : E T T' = E T' T := by
  rw [E_eq, E_eq, add_right_comm, Finset.sum_congr rfl fun g _ => mul_comm (T.m g) _]

/-- The polynomial lies in U if all its tables lie in their spaces. Since the pair is separated (`disj`), one factor of
each product m_g f_g lies in S or S'. -/
theorem E_mem (hA : A.Thin B U) (hB : B.Thin A U) (disj : ∀ g, A.H g = ⊥ ∨ B.H g = ⊥) {T : Tables A B}
    {T' : Tables B A} (hT : ∀ j, T j ∈ A.space B j) (hT' : ∀ j, T' j ∈ B.space A j) : E T T' ∈ U := by
  refine add_mem (add_mem (U.sum_mem fun g _ => ?_)
    (hA.pairs_mem (Tables.lane_mem hA hT fun l => hT' (.inr (.inr (.inr l))))))
    (hB.pairs_mem (Tables.lane_mem hB hT' fun l => hT (.inr (.inr (.inr l)))))
  have hm : T.m g ∈ A.M B g := hT (.inl g)
  have hf : T'.m g ∈ B.M A g := hT' (.inl g)
  rcases disj g with h | h
  · exact mul_comm (T.m g) _ ▸ hB.frame g (Submodule.mul_mem_mul hf ((M_eq h).le hm))
  · exact hA.frame g (Submodule.mul_mem_mul hm ((M_eq h).le hf))

/-- **Lemma 13.11(a).** The noise lies in U for every argument from S'. -/
theorem block_mem (hA : A.Thin B U) (hB : B.Thin A U) (disj : ∀ g, A.H g = ⊥ ∨ B.H g = ⊥) (hm : m₀ ∈ B.S)
    (ω : Coins A B × Coins B A) : block A B g₀ m₀ ω ∈ U :=
  E_mem hA hB disj (Tables.withFrame_mem (fun j => (ω.1 j).2) (Submodule.mem_sup_left hm)) fun j => (ω.2 j).2

end Pke.BiasedNoise.Chart
