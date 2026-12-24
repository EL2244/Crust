import QuantumEvenMansour.Ties
import QuantumEvenMansour.Majority.Laplacian
import QuantumEvenMansour.Majority.Query

/-! # The influence in a segment is bounded by the risk of a tie

This is Proposition 12.4 (a) for one key. The two Laplacians keep only the databases that have seen the paths in both
rounds. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset Function Ties Majority
open Fintype (card)
open scoped BigOperators
variable {ℓ w : ℕ} {R : Finset (Fin ℓ)}

/-- There are five swap rounds, and any three of them span at least `w` rounds. -/
structure Spaced (w : ℕ) (R : Finset (Fin ℓ)) : Prop where
  five : #R = 5
  fits : w ≤ ℓ
  span : ∀ j ∈ R, ∀ c ∈ R, ∀ c' ∈ R, j ≠ c → j ≠ c' → c ≠ c' →
    min j.val (min c.val c'.val) + w ≤ max j.val (max c.val c'.val) + 1

/-- The rounds of the line that belong to a path. The closing rounds are not used. -/
def OnPath (ℓ i : ℕ) : Prop := i % (ℓ + 1) ≠ ℓ

theorem onPath_index (a : ℕ) (c : Fin ℓ) : OnPath ℓ (index ℓ a c) := (index_mod c.2.le).trans_ne c.2.ne

theorem Spaced.apart (h : Spaced w R) {j c c' : Fin ℓ} (hj : j ∈ R) (hc : c ∈ R.erase j) (hc' : c' ∈ R.erase j) (ne : c ≠ c')
    (a b b' : ℕ) : Apart w (OnPath ℓ) (index ℓ a j) (index ℓ b c) (index ℓ b' c') := by
  have distinct {a b : ℕ} {c d : Fin ℓ} (ne : c ≠ d) : index ℓ a c ≠ index ℓ b d :=
    fun same => ne (Fin.ext (by rw [← index_mod (a := a) c.2.le, same, index_mod d.2.le]))
  have between {a b : ℕ} (ne : a ≠ b) (c d : Fin ℓ) :
      ∃ i, min (index ℓ a c) (index ℓ b d) < i ∧ i < max (index ℓ a c) (index ℓ b d) ∧ ¬OnPath ℓ i := by
    rcases ne.lt_or_gt with lt | lt <;> have := Nat.mul_le_mul_left (ℓ + 1) (Nat.succ_le_of_lt lt) <;>
      rw [Nat.mul_succ] at this
    · exact ⟨index ℓ a ℓ, by unfold index; omega, by unfold index; omega, not_not.2 (index_mod le_rfl)⟩
    · exact ⟨index ℓ b ℓ, by unfold index; omega, by unfold index; omega, not_not.2 (index_mod le_rfl)⟩
  have jc := (ne_of_mem_erase hc).symm
  have jc' := (ne_of_mem_erase hc').symm
  refine ⟨distinct jc, distinct jc', distinct ne, ?_⟩
  obtain ab | rfl := ne_or_eq a b
  · obtain ⟨i, lo, hi, unused⟩ := between ab j c
    exact .inr ⟨i, by omega, by omega, unused⟩
  obtain ab | rfl := ne_or_eq a b'
  · obtain ⟨i, lo, hi, unused⟩ := between ab j c'
    exact .inr ⟨i, by omega, by omega, unused⟩
  have := h.span j hj c (mem_of_mem_erase hc) c' (mem_of_mem_erase hc') jc jc' ne
  left
  simp only [index, Nat.add_min_add_left, Nat.add_max_add_left]
  omega

variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]

/-- Only the databases that have seen both rounds contribute to the influence. -/
theorem influence_le_component (k : ℕ → X) (g : Database (Fin ℓ) X → ℝ) (x : Point (Fin ℓ) X) {c c' : Fin ℓ} (ne : c ≠ c')
    (U : Finset X) : influence k (expand g) x {c, c'} U ≤ 𝔼 H : Layers ℓ X,
      component k (fun H I => (∃ a ∈ U, Passes k (path H a) x) ∧ c ∈ seen k U H I ∧ c' ∈ seen k U H I) g H ^ 2 := by
  have two (f : Layers ℓ X → ℝ) : laplacians U {c, c'} f = laplacian U c (laplacian U c' f) := by
    rw [laplacians_insert (by simpa using ne), laplacians, toList_singleton]
    rfl
  have zero {c : Fin ℓ} {f : Layers ℓ X → ℝ} (fixed : ∀ σ ∈ permsOfFinset U, ∀ H, f (twist c σ H) = f H) :
      laplacian U c f = 0 :=
    funext fun H => sub_eq_zero.2 (average_of_fixed (act := twist c) fun σ hσ => fixed σ hσ H).symm
  have same : laplacians U {c, c'} (fun H => expand g (rounds k H)) =
      laplacians U {c, c'} (component k (fun H I => c ∈ seen k U H I ∧ c' ∈ seen k U H I) g) := by
    rw [two, two]
    refine apply_eq_component ((1 - average (twist c) U) * (1 - average (twist c') U)) (fun S => c ∈ S ∧ c' ∈ S)
      (fun S f few fixed => ?_) g
    show laplacian U c (laplacian U c' f) = 0
    rcases not_and_or.1 few with h | h
    · rw [laplacian_comm, zero (fixed c h)]; exact zero fun _ _ _ => rfl
    · rw [zero (fixed c' h)]; exact zero fun _ _ _ => rfl
  have contraction (c : Fin ℓ) (f : Layers ℓ X → ℝ) : 𝔼 H : Layers ℓ X, laplacian U c f H ^ 2 ≤ 𝔼 H : Layers ℓ X, f H ^ 2 :=
    (isAction_twist c).expect_deviation_sq_le U f
  refine le_trans (le_of_eq (expect_congr rfl fun H _ => ?_)) ((contraction c _).trans (contraction c' _))
  have inside := laplacians_mul (U := U) (u := fun H => ind (∃ a ∈ U, Passes k (path H a) x))
    (fun c σ hσ H => by simp only [exists_passes_iff, label_twist_mem k x c (apply_mem_of_mem_permsOfFinset hσ)]) {c, c'}
    (component k (fun H I => c ∈ seen k U H I ∧ c' ∈ seen k U H I) g)
  simp only [ind_mul_component fun H => ∃ a ∈ U, Passes k (path H a) x] at inside
  rw [← two, inside, same, ind_mul_sq, ind_mul]

/-- Paths that pass through `x` and have been seen in two more swap rounds make a tie. -/
theorem influence_le_risk {t : ℕ} {A : Finset (Fin ℓ)} {g : Database (Fin ℓ) X → ℝ} {x : Point (Fin ℓ) X} {U : Finset X}
    (k : ℕ → X) (few : Few X t) (spaced : Spaced w R) (hx : x.1 ∈ R) (hA : A ∈ (R.erase x.1).powersetCard 2) (hU : #U ≤ 4)
    (bounded : ∀ I, g I ≠ 0 → Bounded t I) :
    influence k (expand g) x A U ≤ walkFactor ℓ * ∑ I, g I ^ 2 * risk 2 w (OnPath ℓ) k x.2 ∅ I := by
  obtain ⟨sub, two⟩ := mem_powersetCard.1 hA
  obtain ⟨c, c', ne, rfl⟩ := card_eq_two.1 two
  obtain ⟨u, injective, covers⟩ : ∃ u : Fin 4 → X, Injective u ∧ ∀ a ∈ U, ∃ i, u i = a := by
    obtain ⟨V, sub, four⟩ := exists_superset_card_eq hU (le_trans (by norm_num) (few.mono t.zero_le))
    let e := equivFinOfCardEq four
    exact ⟨fun i => e.symm i, Subtype.val_injective.comp e.symm.injective, fun a ha => ⟨e ⟨a, sub ha⟩, by simp⟩⟩
  refine (influence_le_component k g x ne U).trans ((one_mul _).ge.trans
    (expect_component_sq_le (m := 2) le_rfl few injective bounded (OnPath ℓ) x.2 ∅ zero_le_one _
      (fun H H' I same h => ?_) fun H I h => ?_))
  · have same (a) (ha : a ∈ U) : path H a = path H' a := by obtain ⟨i, rfl⟩ := covers a ha; exact same i
    obtain ⟨⟨a, ha, passes⟩, both⟩ := h
    exact ⟨⟨a, ha, same a ha ▸ passes⟩, seen_congr (k := k) (I := I) same ▸ both⟩
  · obtain ⟨a, passes⟩ := on_line covers h.1
    obtain ⟨b, hit⟩ := recorded_of_seen covers ∅ h.2.1
    obtain ⟨b', hit'⟩ := recorded_of_seen covers ∅ h.2.2
    exact ⟨one_le_weight _ _, _, _, _, ⟨index_lt a x.1, index_lt b c, index_lt b' c'⟩, onPath_index a x.1,
      spaced.apart hx (sub (by simp)) (sub (by simp)) ne a b b', passes, hit, hit'⟩

end QuantumEvenMansour.Dependent
