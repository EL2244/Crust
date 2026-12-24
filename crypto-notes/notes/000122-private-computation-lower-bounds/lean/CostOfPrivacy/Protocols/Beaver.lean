import CostOfPrivacy.Statements
import CostOfPrivacy.Protocols.Masks

/-!
# Shares of every function, from multiplication triples

Write `f x` as the sum over all `y` of `f y` times the product over all parties `j` of the bit `[x j = y j]`. The
parties compute shares of all these products at once, in `k` rounds. Each round multiplies in one more party's bit by
Beaver's method: with a triple `(a, b, c)`, they open the two factors masked by `a` and `b`.
-/

noncomputable section

namespace CostOfPrivacy.Beaver

open Finset Masks

variable {k n m : ℕ} [NeZero k] (gate : Inputs k n × Fin k ≃ Fin m)

/-! ## The protocol -/

abbrev Triple := Bit × Bit × Bit

/-- For each `y`, a share of each of the two masked factors. -/
abbrev Message (k n : ℕ) := Inputs k n → Bit × Bit

/-- The triple that the product for `y` uses in round `t`. -/
def index (t : ℕ) (y : Inputs k n) : Fin m := gate (y, Fin.ofNat k t)

/-- Party `j`'s share of the product so far. -/
def share (j : Fin k) (dealt : Fin m → Triple) (y : Inputs k n) : List (Fin k → Message k n) → Bit
  | [] => if j = 0 then 1 else 0
  | last :: earlier =>
    let abc := dealt (index gate earlier.length y)
    let u := ∑ i, (last i y).1
    let w := ∑ i, (last i y).2
    abc.2.2 + u * abc.2.1 + w * abc.1 + if j = 0 then u * w else 0

/-- Party `j`'s share of the factor of round `t`, which party `t` knows. -/
def factorShare (j : Fin k) (input : Str n) (y : Inputs k n) (t : ℕ) : Bit :=
  if j = Fin.ofNat k t then (if input = y j then 1 else 0) else 0

def announce (j : Fin k) (input : Str n) (dealt : Fin m → Triple) (earlier : List (Fin k → Message k n)) :
    Message k n := fun y =>
  let abc := dealt (index gate earlier.length y)
  (share gate j dealt y earlier + abc.1, factorShare j input y earlier.length + abc.2.1)

abbrev protocol (f : Fn k n) : Protocol k n (Fin m → Triple) (Message k n) where
  Coins := Unit
  coins _ := Law.pure ()
  rounds := k
  send j _ v := announce gate j v.start.input v.start.dealt v.received
  output j v := ∑ y, f y * share gate j v.start.dealt y v.received

/-- The announcements of the first `t` rounds, which everyone hears. -/
def history (x : Inputs k n) (r : Fin k → Fin m → Triple) : ℕ → List (Fin k → Message k n)
  | 0 => []
  | t + 1 => (fun j => announce gate j (x j) (r j) (history x r t)) :: history x r t

variable {gate} {f : Fn k n} {x x' : Inputs k n} {r : Fin k → Fin m → Triple}

theorem length_history (t : ℕ) : (history gate x r t).length = t := by
  induction t <;> simp [history, *]

theorem received_eq (t : ℕ) (j : Fin k) :
    (protocol gate f).received (fun j => ⟨x j, r j, ()⟩) t j = history gate x r t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => simp only [Protocol.received, history, ih]

theorem run_eq (D : Correlation k (Fin m → Triple)) :
    (protocol gate f).run D x = D.map fun r j => ⟨x j, r j, ()⟩ := by
  simp only [Protocol.run_eq, Law.pi_pure]; rfl

/-! ## Correctness -/

/-- The factor of round `t`. -/
def factor (x y : Inputs k n) (t : ℕ) : Bit := if x (Fin.ofNat k t) = y (Fin.ofNat k t) then 1 else 0

/-- The product of the first `t` factors. -/
def product (x y : Inputs k n) (t : ℕ) : Bit := ∏ s ∈ range t, factor x y s

theorem product_last (x y : Inputs k n) : product x y k = if x = y then 1 else 0 := by
  split_ifs with h
  · simp [product, factor, h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    have : Fin.ofNat k j = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    exact prod_eq_zero (mem_range.2 j.2) (by rw [factor, this, ite_eq_right hj])

theorem sum_factorShare (y : Inputs k n) (t : ℕ) : ∑ j, factorShare j (x j) y t = factor x y t := by
  simp only [factorShare, factor, sum_ite_eq', mem_univ, ite_true]

/-- After `t` rounds the parties have shares of the product of `t` factors. -/
theorem sum_share (hr : r ∈ (copies m (triple k)).support) (y : Inputs k n) (t : ℕ) :
    ∑ j, share gate j (r j) y (history gate x r t) = product x y t := by
  induction t with
  | zero => simp [history, share, product]
  | succ t ih =>
    have equation := sample_mem_support hr (index gate t y)
    rw [triple, Law.mem_support_cond (pr_unif_pos ⟨fun _ => (0, 0, 0), by simp⟩)] at equation
    simp only [history, share.eq_2, announce, length_history, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ,
      ite_true, ih, sum_factorShare, equation.2]
    rw [show product x y (t + 1) = product x y t * factor x y t from prod_range_succ _ _]
    exact (by decide : ∀ u w a b : Bit, a * b + (u + a) * b + (w + b) * a + (u + a) * (w + b) = u * w) _ _ _ _

/-! ## Privacy -/

/-- Party `o` adds `δ` to its `a` and `ε` to its `b`, and adjusts its `c` so that the equation still holds. -/
def shift (o : Fin k) (δ ε : Bit) (s : Fin k → Triple) (j : Fin k) : Triple :=
  ((s j).1 + if j = o then δ else 0, (s j).2.1 + if j = o then ε else 0,
    (s j).2.2 + if j = o then δ * ∑ i, (s i).2.1 + ε * ∑ i, (s i).1 + δ * ε else 0)

omit [NeZero k] in
theorem map_shift (o : Fin k) (δ ε : Bit) : (triple k).map (shift o δ ε) = triple k := by
  refine map_cond_unif (fun s => funext fun j => ?_) fun s equation => ?_
  · by_cases h : j = o
    · simp only [shift, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ite_eq_left h]
      generalize ∑ i, (s i).1 = a, ∑ i, (s i).2.1 = b, s j = own
      revert δ ε a b own; decide
    · simp [shift, h]
  · simp only [shift, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, equation]
    ring

variable (gate x x') in
/-- Party `o`'s masks absorb the change that going from `x` to `x'` makes in the two factors of each multiplication. -/
def absorb (o : Fin k) : (Fin k → Fin m → Triple) → Fin k → Fin m → Triple :=
  onEach fun q =>
    let y := (gate.symm q).1
    let t := (gate.symm q).2
    shift o (product x y t - product x' y t) (factor x y t - factor x' y t)

theorem map_absorb (o : Fin k) : (copies m (triple k)).map (absorb gate x x' o) = copies m (triple k) :=
  map_onEach fun _ => map_shift o _ _

theorem absorb_of_ne {o j : Fin k} (h : j ≠ o) : absorb gate x x' o r j = r j :=
  funext fun q => by simp [absorb, onEach, shift, h]

omit [NeZero k] in
private theorem eq_of_sum_eq {u v : Fin k → Bit} {o : Fin k} (others : ∀ j ≠ o, u j = v j)
    (sums : ∑ j, u j = ∑ j, v j) (j : Fin k) : u j = v j := by
  obtain rfl | ne := eq_or_ne j o
  · rw [← add_sum_erase _ u (mem_univ j), ← add_sum_erase _ v (mem_univ j),
      sum_congr rfl fun i hi => others i (ne_of_mem_erase hi)] at sums
    exact add_right_cancel sums
  · exact others j ne

/-- The other parties make the same announcements as before, and the opened sums are the same. So party `o` also makes
the same announcements. -/
theorem history_absorb {o : Fin k} (inputs : ∀ j ≠ o, x' j = x j) (hr : r ∈ (copies m (triple k)).support) {t : ℕ}
    (ht : t ≤ k) : history gate x' (absorb gate x x' o r) t = history gate x r t := by
  have hr' : absorb gate x x' o r ∈ (copies m (triple k)).support := by
    rw [← map_absorb (gate := gate) (x := x) (x' := x') o]
    exact Law.mem_support_map.2 ⟨r, hr, rfl⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have earlier := ih (by omega)
    have others (j) (h : j ≠ o) :
        announce gate j (x' j) (absorb gate x x' o r j) (history gate x' (absorb gate x x' o r) t) =
          announce gate j (x j) (r j) (history gate x r t) := by
      rw [earlier, inputs j h, absorb_of_ne h]
    have round : ((Fin.ofNat k t : Fin k) : ℕ) = t := Nat.mod_eq_of_lt ht
    refine congrArg₂ List.cons (funext fun j => funext fun y => Prod.ext ?_ ?_) earlier <;>
    · revert j
      refine eq_of_sum_eq (o := o) (fun j h => by rw [others j h]) ?_
      simp only [announce, length_history, sum_add_distrib, sum_share hr, sum_share hr', sum_factorShare]
      simp only [absorb, onEach, shift, index, Equiv.symm_apply_apply, round, sum_add_distrib, sum_ite_eq', mem_univ,
        ite_true]
      ring

theorem viewOf_eq {S : Finset (Fin k)} {o : Fin k} (outside : o ∉ S) (inputs : ∀ j ≠ o, x' j = x j) :
    (protocol gate f).viewOf (copies m (triple k)) S x' = (protocol gate f).viewOf (copies m (triple k)) S x := by
  simp only [Protocol.viewOf, run_eq, Law.map_map, Protocol.view, received_eq]
  conv_lhs => rw [← map_absorb (gate := gate) (x := x) (x' := x') o, Law.map_map]
  refine Law.map_congr_support _ fun r hr => funext fun j => ?_
  have ne : j.1 ≠ o := fun h => outside (h ▸ j.2)
  rw [history_absorb inputs hr le_rfl, inputs j ne, absorb_of_ne ne]

variable (gate f) in
theorem computesShares : (protocol gate f).ComputesShares (copies m (triple k)) f where
  correct x := by
    rw [run_eq, Law.pr_map, Law.pr_eq_one_iff]
    intro r hr
    simp only [Protocol.result, Protocol.view, received_eq]
    rw [sum_comm]
    simp [← mul_sum, sum_share hr, product_last]
  privacy _ _ := dependsOn_of_forall_compl fun o outside _ _ inputs => viewOf_eq (o := o) outside inputs

end Beaver

theorem triples_suffice : TriplesSuffice := fun k n f pos =>
  have : NeZero k := ⟨pos.ne'⟩
  ⟨_, _, _, Beaver.computesShares (Fintype.equivFin (Inputs k n × Fin k)) f⟩

end CostOfPrivacy
