import EKEM.Straight.Subspaces

/-! # Dot products, dual codes and exhaustive search in a straight line -/

noncomputable section
namespace EKEM
open Complexity Submodule

variable {α β ι : Type} [Bits α] [Bits β] {s t N : ℕ}

theorem coords_vector (v : Fin N → F) (i : Fin N) : coords v i = v i := rfl

theorem unit_vector (i : Fin N) : unit (V := Fin N → F) i = Pi.single i 1 := rfl

theorem Straight.dot {u v : α → Fin N → F} (hu : Straight u s) (hv : Straight v t) :
    Straight (fun x => u x ⬝ᵥ v x) (s + t + productCost 1 N 1) :=
  (((hu.then_free fun u (_ : Fin 1) => u).product (hv.then_free fun v i (_ : Fin 1) => v i)).then_free (· 0 0)).congr
    fun x => by simp [Finset.sum_apply, dotProduct]

theorem mem_dual_iff_generators {C : Code N} {v : Fin N → F} : v ∈ C.dual ↔ ∀ i, generators C i ⬝ᵥ v = 0 := by
  refine ⟨fun h i => h _ (generators_mem C i), fun h c hc => ?_⟩
  rw [← sum_generators hc]
  simp [sum_dotProduct, h]

theorem Straight.dual {C : α → Code N} (hC : Straight C s) (small : N ≤ 2 ^ 15) :
    Straight (fun x => (C x).dual) (s + 2 ^ 53) := by
  have products := (hC.generators.then_free fun g (j : Fin N) (i : Fin N) => g i j).ofRows (V := Fin N → F)
  refine (((const ⊥).comap products (by add_up)).congr fun x => Submodule.ext fun v => ?_).mono ?_
  · rw [mem_dual_iff_generators, mem_comap, mem_bot, ofRows_apply, funext_iff]
    refine forall_congr' fun i => Eq.congr_left ((Finset.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp only [dim_vector, productCost, eliminationCost]
    grw [small]
    omega

/-- Try all the candidates `v x i`, and return one that satisfies `P x` if there is one. -/
theorem exists_search [Fintype ι] [Nonempty ι] {v : α → ι → β} (P : α → β → Prop) (hv : ∀ i, Straight (v · i) s)
    (hP : Straight (fun p : α × β => P p.1 p.2) t) :
    ∃ f, Straight f (s + Fintype.card ι * (2 * s + t + 3 * len β + 7)) ∧
      ∀ x, (∃ i, f x = v x i) ∧ ∀ i, P x (v x i) → P x (f x) := by
  classical
  suffices ∀ I : Finset ι, ∃ f, Straight f (s + I.card * (2 * s + t + 3 * len β + 7)) ∧
      ∀ x, (∃ i, f x = v x i) ∧ ∀ i ∈ I, P x (v x i) → P x (f x) by simpa using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨_, (hv (Classical.arbitrary ι)).mono (by omega), fun x => ⟨⟨_, rfl⟩, by simp⟩⟩
  | insert i I new ih =>
    obtain ⟨f, cost, spec⟩ := ih
    refine ⟨_, (((hv i).bind hP).ite (hv i) cost).mono ?_, fun x => ?_⟩
    · rw [Finset.card_insert_of_notMem new, Nat.succ_mul I.card]
      omega
    · dsimp only
      split_ifs with h
      · exact ⟨⟨i, rfl⟩, fun _ _ _ => h⟩
      · simpa [h] using spec x

end EKEM
