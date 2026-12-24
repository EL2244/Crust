import Bisection.Certificate.Loops
import Bisection.Certificate.Program
import Bisection.Certificate.TableBounds
import Bisection.Rule.Rounds

/-! # The program bounds a round from below

The tables `nextTails` are at most the right-hand side of (7.7). -/

noncomputable section

open Finset
open Complexity (sum_map_flatMap)

namespace Bisection.Certificate

/-- The masses that a state stands for. -/
def State.masses (P : State) : Masses := fun m => (P.mass m).value

theorem State.masses_nonneg (P : State) (m x z : ℤ) : 0 ≤ P.masses m x z := Table.value_nonneg _ x z

theorem State.sum_take (P : State) (m x z : ℤ) :
    ((P.take (6 - m).toNat).map (·.value x z)).sum = massFrom P.masses m x z := by
  induction count : (6 - m).toNat generalizing m with
  | zero => simp [massFrom, Icc_eq_empty (show ¬m ≤ 5 by omega)]
  | succ n ih =>
    rw [List.take_add_one, List.map_append, List.sum_append, ih (m + 1) (by omega), massFrom, massFrom,
      sum_Icc_first _ (show m ≤ 5 by omega), add_comm, State.masses, State.mass, nth_eq,
      show (5 - m).toNat = n by omega]
    cases P[n]? <;> simp [Table.value_zero]

theorem State.value_tail_le {P : State} (short : P.length ≤ 11) (m x z : ℤ) :
    (P.tail m).value x z ≤ massFrom P.masses (max m (-5)) x z := by
  have same : P.take (6 - m).toNat = P.take (6 - max m (-5)).toNat := List.take_eq_take_iff.2 (by omega)
  rw [State.tail, force_eq, same, ← State.sum_take]
  exact Table.value_sum_le (by rw [List.length_take]; omega) x z

/-! ## The terms -/

theorem sum_messageList (f : ℤ → ℝ) : (messageList.map f).sum = ∑ m ∈ messages, f m := by
  rw [← List.sum_toFinset f (by decide : messageList.Nodup), show messageList.toFinset = messages by decide]

/-- Of the views of a pinned vertex only the one with the least messages has mass, and `pinnedTerm` bounds it. -/
theorem terms_le_views (P Q : State) (g : View → ℝ) (g₀ : ∀ v, 0 ≤ g v) (x y : ℤ) :
    ([Label.pinnedBlue, .pinnedRed].map fun l =>
        vertexSum l densityTable.value densityTable.value x y * g (l, -5, -5)).sum +
      ([Label.blue, .red].map fun l =>
        ∑ a ∈ messages, ∑ b ∈ messages, vertexSum l (P.masses a) (Q.masses b) x y * g (l, a, b)).sum ≤
      ∑ v ∈ views, viewMass P.masses Q.masses v x y * g v := by
  have pinned (l : Label) : vertexSum l densityTable.value densityTable.value x y * g (l, -5, -5) ≤
      ∑ a ∈ messages, ∑ b ∈ messages, vertexSum l (leastMasses a) (leastMasses b) x y * g (l, a, b) := by
    have least : -5 ∈ messages := mem_messages.2 (by omega)
    have nonneg := leastMasses_nonneg
    have below (x z : ℤ) : densityTable.value x z ≤ leastMasses (-5) x z :=
      (densityTable_le x z).trans_eq (ite_eq_left rfl).symm
    rw [← sum_product']
    refine le_trans ?_ (single_le_sum (a := (-5, -5))
      (fun _ _ => mul_nonneg (vertexSum_nonneg l (nonneg _) (nonneg _) x y) (g₀ _)) (mem_product.2 ⟨least, least⟩))
    exact mul_le_mul_of_nonneg_right
      (vertexSum_mono l (Table.value_nonneg _) (Table.value_nonneg _) below below x y) (g₀ _)
  have four (f : Label → ℝ) : ∑ l, f l = f .pinnedBlue + (f .blue + (f .red + f .pinnedRed)) := by
    rw [show (univ : Finset Label) = {.pinnedBlue, .blue, .red, .pinnedRed} from rfl]
    simp
  simp only [views, sum_product, four, viewMass, heardBy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith [pinned .pinnedBlue, pinned .pinnedRed]

theorem le_Ψ_of_needed {l : Label} {m a b : ℤ} (hm : m ≤ 5) (ha : a ≤ 5) (hb : b ≤ 5) (enough : needed l m a ≤ b) :
    m ≤ Ψ l a b := by
  cases l <;> simp only [needed, Ψ] at enough ⊢ <;> (repeat' split at enough) <;> omega

/-- For each message of the first branch, the program takes all the messages of the second that suffice in one term. -/
theorem total_termsFrom_le (c : Bool) (P : State) {Q : State} (short : Q.length ≤ 11) {m : ℤ} (hm : m ≤ 5) (x y : ℤ) :
    total (termsFrom c P Q m) x y ≤ ([Label.blue, .red].map fun l => ∑ a ∈ messages, ∑ b ∈ messages,
      vertexSum l (P.masses a) (Q.masses b) x y * ind (m ≤ View.sends c (l, a, b))).sum := by
  rw [total, termsFrom, sum_map_flatMap]
  refine List.sum_le_sum fun l _ => ?_
  rw [List.map_map, sum_map_filter_eq_mul_ind, sum_messageList]
  refine sum_le_sum fun a ha => ?_
  calc
    _ ≤ vertexSum l (P.masses a) (Q.tail (needed (l.seenBy c) m a)).value x y :=
      mul_le_of_le_one_right (vertexSum_nonneg l (Table.value_nonneg _) (Table.value_nonneg _) x y) (ind_le_one _)
    _ ≤ vertexSum l (P.masses a) (massFrom Q.masses (max (needed (l.seenBy c) m a) (-5))) x y :=
      vertexSum_mono l (P.masses_nonneg a) (Table.value_nonneg _) (fun _ _ => le_rfl) (State.value_tail_le short _) x y
    _ = ∑ b ∈ Icc (max (needed (l.seenBy c) m a) (-5)) 5, vertexSum l (P.masses a) (Q.masses b) x y := by
      simp only [vertexSum, massFrom, mul_sum]
      exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _ ≤ _ := by
      rw [sum_mul_ind]
      refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_)
        fun b _ _ => vertexSum_nonneg l (P.masses_nonneg a) (Q.masses_nonneg b) x y
      obtain ⟨low, high⟩ := mem_Icc.1 hb
      have enough : m ≤ Ψ (l.seenBy c) a b := le_Ψ_of_needed hm (mem_messages.1 ha).2 high (by omega)
      exact mem_filter.2 ⟨mem_messages.2 (by omega), enough⟩

/-- The terms for the messages from `m` up, with the term of a vertex that is pinned to `c`. -/
theorem terms_le_viewsFrom (c : Bool) (P : State) {Q : State} (short : Q.length ≤ 11) {m : ℤ} (high : m ≤ 5) (x y : ℤ) :
    total (termsFrom c P Q m) x y + total [pinnedTerm (Label.pinnedRed.seenBy c)] x y ≤
      ∑ v ∈ views, viewMass P.masses Q.masses v x y * ind (m ≤ v.sends c) := by
  rw [add_comm]
  refine (add_le_add ?_ (total_termsFrom_le c P short high x y)).trans
    (terms_le_views P Q (fun v => ind (m ≤ v.sends c)) (fun _ => ind_nonneg _) x y)
  have sends : View.sends c (Label.pinnedRed.seenBy c, -5, -5) = 5 := by cases c <;> rfl
  refine List.single_le_sum (List.forall_mem_map.2 fun l _ => ?_) _
    (List.mem_map.2 ⟨Label.pinnedRed.seenBy c, by cases c <;> decide, ?_⟩)
  · exact mul_nonneg (vertexSum_nonneg l (Table.value_nonneg _) (Table.value_nonneg _) x y) (ind_nonneg _)
  · simp [total, pinnedTerm, sends, ind, high]

/-! ## The tables -/

private theorem length_tablesOf (S X : ℕ) (sums : List (List Term)) : (tablesOf S X sums).length = sums.length := by
  simp [tablesOf]

/-- The stored rows of two tables are at most their sums. The window and the terms are arbitrary, so that the kernel has
nothing to evaluate. -/
private theorem pinned_le (S R : ℕ) {X : ℕ} (hX : X ≤ 176) (terms : Bool → List Term) (c : Bool) (x z : ℤ) :
    (Table.ofList R (nth ((tablesOf S X [terms false, terms true]).map (·.toList R)) c.toNat [])).value x z ≤
      arcSum (total (terms c)) x z := by
  have chosen : nth [terms false, terms true] c.toNat [] = terms c := by cases c <;> rfl
  exact (Table.value_ofList_nth_le ..).trans (chosen ▸ tablesOf_le S hX _ c.toNat x z)

theorem pinnedTable_le (c : Bool) (x z : ℤ) :
    (pinnedTable c).value x z ≤ arcSum (total [pinnedTerm (Label.pinnedRed.seenBy c)]) x z := by
  have bound := pinned_le 352 128 le_rfl (fun c => [pinnedTerm (Label.pinnedRed.seenBy c)]) c x z
  rw [show Label.pinnedRed.seenBy false = .pinnedBlue from rfl,
    show Label.pinnedRed.seenBy true = .pinnedRed from rfl] at bound
  rwa [pinnedTable, pinnedRows_eq, computePinned]

/-- The program's tables are at most the right-hand side of (7.7). -/
theorem nextTails_le_nextFrom (c : Bool) (P : State) {Q : State} (short : Q.length ≤ 11) {m : ℤ} (hm : m ∈ messages)
    (x z : ℤ) : (nth (nextTails c P Q) (5 - m).toNat .zero).value x z ≤ nextFrom c P.masses Q.masses m x z := by
  obtain ⟨low, high⟩ := mem_messages.1 hm
  have bound := tablesOf_le 80 (X := 128) (by omega) (messageList.dropLast.map (termsFrom c P Q)) (5 - m).toNat x z
  have ten : (tablesOf 80 128 (messageList.dropLast.map (termsFrom c P Q))).length = 10 := length_tablesOf ..
  rw [nextTails, nextFrom, nth_eq]
  generalize tablesOf 80 128 (messageList.dropLast.map (termsFrom c P Q)) = unpinned at bound ten
  split
  · rw [‹m = -5›, List.getElem?_append_right (by simp [ten])]
    simpa [ten] using densityTable_le x z
  · have index : (5 - m).toNat < unpinned.length := by omega
    have message : messageList.dropLast[(5 - m).toNat]? = some m := by
      interval_cases m <;> first | rfl | contradiction
    simp only [nth_eq, List.getElem?_map, message, List.getElem?_eq_getElem index, Option.map_some,
      Option.getD_some] at bound
    rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, List.getElem?_eq_getElem index,
      Option.map_some, Option.getD_some]
    refine (Table.value_sum_le (by simp) x z).trans ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine (add_le_add bound (pinnedTable_le c x z)).trans ?_
    rw [← arcSum_add]
    exact arcSum_mono (terms_le_viewsFrom c P short high) x z

end Bisection.Certificate
