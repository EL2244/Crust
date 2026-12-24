import ThresholdCircuits.Formulas.Digits
import ThresholdCircuits.Networks.Factors

/-!
# A thin network is a short product of matrices

The nodes of a thin network stand in a line, with few wires across each gap. We cut the line in front of each node that
has an input. The wires through a cut fit into one cell, and what lies between two cuts is a table. So the degree of the
formula is proportional to the number of inputs, however many nodes there are.
-/

namespace ThresholdCircuits.Shrink

open Finset

variable {V W Ω ι : Type} [Fintype W] [DecidableEq W] {L : ℕ}

/-- Two functions can be summed separately, if they are made to agree on the bits that both read. -/
theorem sum_splice {p q : W → Prop} [DecidablePred p] [DecidablePred q] {F G : (W → Bool) → ℤ}
    (hF : DependsOn F {w | p w}) (hG : DependsOn G {w | q w}) :
    ∑ u, ∑ u', (if ∀ w, p w ∧ q w → u' w = u w then F u * G u' else 0) = 2 ^ #{w | ¬(p w ∧ q w)} * ∑ u, F u * G u := by
  let swap (x : (W → Bool) × (W → Bool)) :=
    (fun w => if p w then x.1 w else x.2 w, fun w => if p w then x.2 w else x.1 w)
  have invol : swap.Involutive := fun x => by ext w <;> by_cases h : p w <;> simp [swap, h]
  have count (u : W → Bool) :
      ∑ u' : W → Bool, (if ∀ w, p w ∧ q w → u' w = u w then 1 else 0) = (2 : ℤ) ^ #{w | ¬(p w ∧ q w)} := by
    simp only [← Fintype.prod_boole]
    rw [← Fintype.prod_sum fun w b => if p w ∧ q w → b = u w then (1 : ℤ) else 0, ← prod_const, prod_filter]
    exact prod_congr rfl fun w _ => by by_cases h : p w <;> by_cases h' : q w <;> simp [h, h']
  rw [mul_sum, ← Fintype.sum_prod_type', ← invol.bijective.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [← count u, sum_mul]
  refine sum_congr rfl fun u' _ => ?_
  rw [boole_mul]
  refine ite_congr (propext (forall₂_congr fun w h => by simp [swap, h.1])) (fun h => ?_) fun _ => rfl
  exact congrArg₂ _ (hF fun w hw => ite_eq_left hw) (hG fun w hw => ite_eq_right_iff.2 fun hp => h w ⟨hp, hw⟩)

/-- The same, with the common bits stored in one cell, the `key`. -/
theorem exists_key (p q : W → Prop) [DecidablePred p] [DecidablePred q] (hL : #{w | p w ∧ q w} ≤ L) :
    ∃ e ≤ Fintype.card W, ∃ key : (W → Bool) → Fin (2 ^ L), DependsOn key {w | q w} ∧
      ∀ F G : _ → ℤ, DependsOn F {w | p w} → DependsOn G {w | q w} → 2 ^ e * ∑ u, F u * G u =
        ∑ c, (∑ u, F u * if key u = c then 1 else 0) * ∑ u, if key u = c then G u else 0 := by
  obtain ⟨name⟩ : Nonempty (({w // p w ∧ q w} → Bool) ↪ Fin (2 ^ L)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using Nat.pow_le_pow_right two_pos hL)
  refine ⟨_, card_le_univ {w | ¬(p w ∧ q w)}, fun u => name (u ·),
    fun u u' h => congrArg name (funext fun w => h w w.2.2), fun F G hF hG => ?_⟩
  simp only [← sum_splice hF hG, sum_mul]
  refine .trans (sum_congr rfl fun u _ => ?_) sum_comm
  rw [Fintype.sum_eq_single (name (u ·)) fun c ne => by rw [ite_eq_right ne.symm, mul_zero, zero_mul], ite_eq_left rfl, mul_one,
    mul_sum]
  exact sum_congr rfl fun u' _ => by simp only [name.injective.eq_iff]; simp [funext_iff]

/-- The nodes of a network whose one-bit wires have the given ends. Each node also reads a number, and its entries are
at most `2 ^ h`. -/
structure Nodes (ends : W → V × V) (h : ℕ) where
  entry : V → ℕ → (W → Bool) → ℤ
  reads : ∀ v a, DependsOn (entry v a) {w | (ends w).1 = v ∨ (ends w).2 = v}
  abs_le : ∀ v a u, |entry v a u| ≤ 2 ^ h

/-- A sum over all wires that depends only on three cells is a table. -/
theorem digits_table {cells : Ω → ι → ℕ} (i j k : ι) {f : Ω → (W → Bool) → ℤ} {H : ℕ}
    (small : ∀ ω, cells ω i < 2 ^ L ∧ cells ω j < 2 ^ L ∧ cells ω k < 2 ^ L) (bounded : ∀ ω u, |f ω u| ≤ 2 ^ H)
    (same : ∀ ω ω', cells ω i = cells ω' i → cells ω j = cells ω' j → cells ω k = cells ω' k → f ω = f ω') :
    Digits cells (tripleSize (2 ^ L)) 5 (Fintype.card W + H + 1) fun ω => ∑ u, f ω u :=
  .of_tables (fun ω => (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => bounded ω u).trans (by simp [pow_add])))
    fun _ sign => .table_three i j k small (fun _ => sign _) fun ω ω' a b c => by rw [same ω ω' a b c]

namespace Nodes

variable [Fintype V] [DecidableEq V] {ends : W → V × V} {h : ℕ} (φ : Nodes ends h) (input : V → Option ι)

/-- The value of the network, when the node `v` reads the number `x i` for its input `i`, or 0 if it has none. -/
def value (x : ι → ℕ) : ℤ := ∑ u, ∏ v, φ.entry v ((input v).elim 0 x) u

/-- The invariant of the sweep along the line. The nodes `P` have been passed, and `j` tables cover them together with
any `rest`, which stands for the nodes up to the next cut. One more cell holds the wires through that cut. -/
def Swept (cells : Ω → ι → ℕ) (L : ℕ) (P : Finset V) (j : ℕ) : Prop :=
  ∀ (rest : Fin (2 ^ L) → (W → Bool) → ℤ) (a : ℕ),
    (∀ c, DependsOn (rest c) {w | (ends w).1 ∉ P ∨ (ends w).2 ∉ P}) →
    (∀ c u, |rest c u| ≤ 2 ^ a) → a + h * #P ≤ h * Fintype.card V →
    ∃ e ≤ #P * Fintype.card W, Digits (withCell cells (2 ^ L)) (j * (tripleSize (2 ^ L) + 2 ^ L)) (6 * j)
      ((Fintype.card W + h * Fintype.card V + 1) ^ j)
      fun p => 2 ^ e * ∑ u, (∏ v ∈ P, φ.entry v ((input v).elim 0 (cells p.1)) u) * rest p.2 u

variable {φ input} {cells : Ω → ι → ℕ} {P : Finset V} {j : ℕ}

omit [DecidableEq V] in
theorem swept_empty : φ.Swept input cells L ∅ 1 := by
  intro rest a _ bounded ha
  have table := digits_table (cells := withCell cells (2 ^ L)) none none none (f := fun p => rest p.2)
    (fun p => ⟨p.2.2, p.2.2, p.2.2⟩)
    (fun _ _ => (bounded ..).trans (pow_le_pow_right₀ one_le_two (le_self_add.trans ha)))
    fun _ _ e _ _ => congrArg rest (Fin.ext e)
  exact ⟨0, by simp, (table.mono (by simp) (by simp) (by simp)).congr (by simp)⟩

/-- Pass one more node. If it has an input, then we cut the line in front of it, and begin a new table. -/
theorem Swept.insert (ih : φ.Swept input cells L P j) {v : V} (hv : v ∉ P) (small : ∀ ω i, cells ω i < 2 ^ L)
    (cut : #{w | ¬((ends w).1 ∈ P ↔ (ends w).2 ∈ P)} ≤ L) :
    φ.Swept input cells L (insert v P) (j + (input v).isSome.toNat) := by
  intro rest a reads bounded ha
  rw [card_insert_of_notMem hv, mul_add_one] at ha
  have reads' (x : ℕ) (c : Fin (2 ^ L)) :
      DependsOn (fun u => φ.entry v x u * rest c u) {w | (ends w).1 ∉ P ∨ (ends w).2 ∉ P} := fun u u' e =>
    congrArg₂ _ (φ.reads v x fun w hw => e w (by obtain rfl | rfl := hw <;> simp [hv]))
      (reads c fun w hw => e w (Or.imp (mt mem_insert_of_mem) (mt mem_insert_of_mem) hw))
  have bounded' (x : ℕ) (c : Fin (2 ^ L)) (u : W → Bool) : |φ.entry v x u * rest c u| ≤ 2 ^ (h + a) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul (φ.abs_le ..) (bounded ..) (abs_nonneg _) (by positivity)
  simp only [card_insert_of_notMem hv, prod_insert hv, mul_comm (φ.entry v _ _) (∏ _ ∈ P, _), mul_assoc, add_one_mul]
  obtain _ | i := input v
  · obtain ⟨e, he, ih⟩ := ih _ _ (reads' 0) (bounded' 0) (by omega)
    exact ⟨e, le_add_right he, ih⟩
  obtain ⟨e', he', key, key_reads, splice⟩ := exists_key (fun w => (ends w).1 ∈ P ∨ (ends w).2 ∈ P)
    (fun w => (ends w).1 ∉ P ∨ (ends w).2 ∉ P)
    ((congrArg card (filter_congr fun w _ => by clear * -; tauto)).trans_le cut)
  obtain ⟨e, he, before⟩ := ih (fun c u => if key u = c then 1 else 0) 0
    (fun c u u' h => by simp only [key_reads h]) (fun c u => by split_ifs <;> simp) (by omega)
  replace before := before.comp (cells' := withCell (withCell cells (2 ^ L)) (2 ^ L)) (fun p => (p.1.1, p.2))
    fun o => .inl ⟨o.map some, fun _ => by cases o <;> rfl⟩
  have after := digits_table (cells := withCell (withCell cells (2 ^ L)) (2 ^ L)) (some (some i)) (some none) none
    (f := fun p u => if key u = p.2 then φ.entry v (cells p.1.1 i) u * rest p.1.2 u else 0) (H := h * Fintype.card V)
    (fun p => ⟨small _ i, p.1.2.2, p.2.2⟩)
    (fun p u => by split_ifs; exacts [(bounded' ..).trans (pow_le_pow_right₀ one_le_two (by omega)), by simp])
    fun p p' (a : cells _ i = cells _ i) b c => by
      rw [a, show p.1.2 = p'.1.2 from Fin.ext b, show p.2 = p'.2 from Fin.ext c]
  refine ⟨e + e', add_le_add he he', ((before.mul after).sum_cell.mono ?_ le_rfl (pow_succ ..).ge).congr fun p => ?_⟩
  · exact ((add_one_mul ..).trans (add_assoc ..).symm).ge
  simp only [mul_assoc (2 ^ e : ℤ), ← mul_sum _ _ (2 ^ e : ℤ), pow_add]
  refine congrArg _ (splice _ _ (fun u u' e => prod_congr rfl fun x hx => ?_) (reads' _ _))
  exact φ.reads x _ fun w hw => e w (by obtain rfl | rfl := hw <;> simp [hx])

/-- **A thin network needs one table for each input,** and one more. -/
theorem digits_of_thin {order : V → ℕ} (inj : order.Injective) (small : ∀ ω i, cells ω i < 2 ^ L)
    (cut : ∀ t, #{w | ¬(order (ends w).1 < t ↔ order (ends w).2 < t)} ≤ L) (hj : #{v | (input v).isSome} + 1 = j) :
    ∃ e ≤ Fintype.card V * Fintype.card W, Digits cells (j * (tripleSize (2 ^ L) + 2 ^ L)) (6 * j)
      ((Fintype.card W + h * Fintype.card V + 1) ^ j) fun ω => 2 ^ e * φ.value input (cells ω) := by
  have swept (t : ℕ) : φ.Swept input cells L {v | order v < t} (1 + ∑ v with order v < t, (input v).isSome.toNat) := by
    induction t with
    | zero => simpa using swept_empty
    | succ t ih =>
      obtain ⟨v, rfl⟩ | no := em (∃ v, order v = t)
      · have next : ({u | order u < order v + 1} : Finset V) = insert v ({u | order u < order v} : Finset V) := by
          ext u; simp only [mem_insert, mem_filter, mem_univ, true_and, ← inj.eq_iff]; omega
        rw [next, sum_insert (by simp), add_comm (Bool.toNat _), ← add_assoc]
        exact ih.insert (by simp) small (by simpa using cut (order v))
      · rwa [filter_congr (q := (order · < t)) fun v _ => by have := not_exists.1 no v; omega]
  have all := swept (univ.sup order + 1)
  have tables : 1 + ∑ v, (input v).isSome.toNat = j := by
    rw [← hj, add_comm, card_filter]
    exact congrArg (· + 1) (sum_congr rfl fun v _ => by cases input v <;> rfl)
  rw [filter_true_of_mem fun v hv => Nat.lt_succ_of_le (le_sup hv), tables] at all
  obtain ⟨e, he, digits⟩ := all (fun _ _ => 1) 0 (fun _ _ _ _ => rfl) (by simp) (by simp)
  refine ⟨e, he, (digits.comp (fun ω => (ω, ⟨0, L.two_pow_pos⟩)) ?_).congr (by simp [value])⟩
  rintro (_ | i)
  exacts [.inr ⟨0, fun _ => rfl⟩, .inl ⟨i, fun _ => rfl⟩]

end Nodes

end ThresholdCircuits.Shrink
