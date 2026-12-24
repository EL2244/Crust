import ThreeXors.Pads.Splitting.RandomPartitionsOfGroups
import ThreeXors.Pads.Splitting.StagesOfExpansion

/-! # All levels of the expansion

The induction of Lemma 18.19 (`exists_stage`). Each product has a multiplier `r` that factors as `p * q` at every cut.
Up to a leftover, their sum equals the m-th stage plus at most 2^g products P Q for each level. The factors P and Q are
blind to prescribed windows, and their entries have circuits of bounded size. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Node

open Finset Function

variable {X I₀ Key A B : Type} [DecidableEq X] [Fintype I₀] [Bits Key] {g h a t s : ℕ} [NeZero g] {Y : Finset X}
  {G : Fin (h + 1) → Finset X} {K : Fin (h + 1) → ℕ} (col : ∀ i, X → Fin (K i))
  (hY : ∀ i, Disjoint Y (G i)) (hG : Pairwise fun i i' => Disjoint (G i) (G i'))
  (hI : Fintype.card I₀ ≤ 2 ^ a) (hK : ∀ i : Fin h, 4 * g ^ 2 * (logCard G g a i + g + t + 1) ≤ K i.castSucc)
  {φ : Key → I₀ → (Fin h → Fin g) → Table X} (hφ : ∀ y i₀ l, φ y i₀ l ∈ Bl Y)
  (circ : ∀ i₀ l x, HasCirc (fun y => φ y i₀ l x) s)
  {p : Index g h → A → I₀ → Table X} {q : Index g h → B → I₀ → Table X} {r : A → B → I₀ → Table X}
  {U V : Index g h → Finset X} (hU : ∀ j, U j ⊆ Y) (hV : ∀ j, V j ⊆ Y)
  (hp : ∀ j al i₀, p j al i₀ ∈ Bl (U j) ∧ ∀ i, p j al i₀ ∈ Bl (G i))
  (hq : ∀ j be i₀, q j be i₀ ∈ Bl (V j) ∧ ∀ i, q j be i₀ ∈ Bl (G i))
  (hr : ∀ j al be i₀, p j al i₀ * q j be i₀ = r al be i₀)

/-- The factors on one side of the products: `P j` is blind to `U j`, and a circuit of size `s` computes each of its
entries from the key. -/
def Factors {J : Type} (U : J → Finset X) (s : ℕ) (P : J → A → Key → Table X) : Prop :=
  (∀ j al y, P j al y ∈ Bl (U j)) ∧ ∀ j al x, HasCirc (fun y => P j al y x) s

omit [DecidableEq X] [NeZero g] in
/-- The factors of one level can be replaced. -/
theorem Factors.ite {P : Index g h → A → Key → Table X} {i : Fin h} {P' : Split g → A → Key → Table X}
    (hP : Factors U s P) (hP' : Factors (fun j => U (i, j)) s P') :
    Factors U s fun j => if j.1 = i then P' j.2 else P j := by
  constructor <;> rintro ⟨i', j⟩ <;> by_cases e : i' = i
  exacts [by simpa [e] using hP'.1 j, by simpa [e] using hP.1 _, by simpa [e] using hP'.2 j, by simpa [e] using hP.2 _]

include hY hG hK hφ circ hU hV hp hq hr

omit [Fintype I₀] in
/-- One level: choose the partitions of the columns, and pass to the next stage at the cost of one product for each
element of `Split g` and a leftover. -/
theorem exists_next_stage (i : Fin h) (st : Stage Y G I₀ g a i) :
    ∃ (st' : Stage Y G I₀ g a (i + 1)) (P : Split g → A → Key → Table X) (Q : Split g → B → Key → Table X),
      Factors (fun j => U (i, j)) (2 ^ logCard G g a h * (g ^ h * (s + 1) + 3)) P ∧
      Factors (fun j => V (i, j)) (2 ^ logCard G g a h * (g ^ h * (s + 1) + 3)) Q ∧
      ∀ al be y, st.value (r al be) (φ y) + st'.value (r al be) (φ y) + ∑ j, P j al y * Q j be y ∈ thin ∅ G col t := by
  obtain ⟨C, hC⟩ := exists_parts st.card_le (hK i)
  obtain ⟨E⟩ := nonempty_eqSplit g (G i.castSucc → F2)
  have le : 2 ^ logCard G g a (i + 1) * (g ^ h * (s + 1) + 3) ≤ 2 ^ logCard G g a h * (g ^ h * (s + 1) + 3) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (logCard_mono G g a i.2))
  let part (io : st.I) (c : X) := C io (col i.castSucc c)
  refine ⟨st.succ hY hG part E, fun j al y => st.left part E j (p (i, j) al) (φ y),
    fun j be y => st.right part E j (q (i, j) be) (φ y), ⟨fun j al y => ?_, fun j al x => ?_⟩,
    ⟨fun j be y => ?_, fun j be x => ?_⟩, fun al be y => ?_⟩
  · exact st.left_mem_Bl hY part E j (hU _) (fun _ => (hp ..).1) (hφ y)
  · exact (st.hasCirc_sum_expand part circ (fun io => p (i, j) al (st.label io)) _ _ x).mono le
  · exact st.right_mem_Bl hY part E j (hV _) (fun _ => (hq ..).1) (hφ y)
  · exact (st.hasCirc_sum_expand part circ (fun io => q (i, j) be (st.label io) * st.coeff io) _ _ x).mono le
  · exact st.value_add_value_succ_mem hY hG E hC (fun j i₀ => (hp (i, j) al i₀).2 _)
      (fun j i₀ => (hq (i, j) be i₀).2 _) (fun j i₀ => hr (i, j) al be i₀) (φ y)

/-- Up to a leftover, the original sum is the stage `m` plus the products of the first `m` levels. -/
theorem exists_stage {m : ℕ} (hm : m ≤ h) :
    ∃ (st : Stage Y G I₀ g a m) (P : Index g h → A → Key → Table X) (Q : Index g h → B → Key → Table X),
      Factors U (2 ^ logCard G g a h * (g ^ h * (s + 1) + 3)) P ∧
      Factors V (2 ^ logCard G g a h * (g ^ h * (s + 1) + 3)) Q ∧
      ∀ al be y, (Stage.zero Y G g hI).value (r al be) (φ y) + st.value (r al be) (φ y) +
        ∑ i : Fin h with i.1 < m, ∑ j, P (i, j) al y * Q (i, j) be y ∈ thin ∅ G col t := by
  induction m with
  | zero =>
    refine ⟨Stage.zero Y G g hI, 0, 0, ⟨fun _ _ _ => zero_mem _, fun _ _ _ => (IsProj.const 0).hasCirc⟩,
      ⟨fun _ _ _ => zero_mem _, fun _ _ _ => (IsProj.const 0).hasCirc⟩, fun al be y => ?_⟩
    simp [CharTwo.add_self_eq_zero]
  | succ m ih =>
    obtain ⟨st, P, Q, hP, hQ, mem⟩ := ih (by omega)
    obtain ⟨st', P', Q', hP', hQ', mem'⟩ := exists_next_stage col hY hG hK hφ circ hU hV hp hq hr ⟨m, hm⟩ st
    -- Add the products of the new level. The stage m occurs in both identities and cancels.
    refine ⟨st', fun j => if j.1 = ⟨m, hm⟩ then P' j.2 else P j, fun j => if j.1 = ⟨m, hm⟩ then Q' j.2 else Q j,
      hP.ite hP', hQ.ite hQ', fun al be y => ?_⟩
    rw [filter_lt_succ ⟨m, hm⟩, sum_insert (by simp), sum_congr (g := fun i => ∑ j, P (i, j) al y * Q (i, j) be y) rfl
      fun i hi => by simp only [Fin.ne_of_val_ne (j := ⟨m, hm⟩) (mem_filter.1 hi).2.ne, ite_false]]
    simp only [ite_true]
    convert add_mem (mem al be y) (mem' al be y) using 1
    linear_combination -CharTwo.add_self_eq_zero (st.value (r al be) (φ y))

end Pke.Keys.Node
