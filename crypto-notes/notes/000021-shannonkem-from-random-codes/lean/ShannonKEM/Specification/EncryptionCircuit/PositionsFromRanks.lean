import ShannonKEM.Background.Circuits.Remainders
/-! This file converts the sampler's ranks among the positions that are still zero into the
positions themselves, and shows in `pick_sum` that `Scheme.vectorOfRanks` is the sum of the unit
vectors at these positions. By `lift_cost`, converting a rank after `j` earlier choices takes at
most `j * (L * 6)` gates on binary numbers of `L` bits. The file also bounds the cost of testing
whether such a number equals a constant, and of adding up a list of bits modulo 2. -/
noncomputable section
namespace ShannonKEM.Gates
open Classical Sum Counting
variable {X α : Type} {W : Wires X} {L a b t : ℕ}
theorem drop_one : ∀ (m : List α) (r : ℕ), m.Nodup → m.filter (fun x => ¬ m[r]? = some x) = m.eraseIdx r
  | [], _, _ => rfl
  | p :: m, 0, h => by
    rw [List.filter_cons_of_neg (by simp), List.eraseIdx_cons_zero, List.filter_eq_self]
    exact fun x q => decide_eq_true fun e => (List.nodup_cons.1 h).1 (Option.some.inj e ▸ q)
  | p :: m, r + 1, h => by
    rw [List.filter_cons_of_pos (by exact decide_eq_true fun e => (List.nodup_cons.1 h).1 (List.mem_of_getElem? (i := r) e)), List.eraseIdx_cons_succ, ← drop_one m r (List.nodup_cons.1 h).2]; rfl
/-- The position that has rank `i` among those left after `j` choices of the ranks `r 0`, ...,
`r (j - 1)`. The choices are undone from the last to the first. -/
def lift (r : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | j + 1, i => lift r j (if i < r j then i else i + 1)
theorem lift_le (r : ℕ → ℕ) : ∀ j i, lift r j i ≤ i + j
  | 0, _ => Nat.le_refl _
  | j + 1, i => Nat.le_trans (lift_le r j _) (by split <;> omega)
/-- This is indeed entry `i` of the positions that are still zero after `j` steps of the sampler. -/
theorem free_get (d : ℕ → ℕ) : ∀ j i, ((places a b).filter (Scheme.vectorOfRanks d j · = 0))[i]? = (places a b)[lift (fun j => d j % (a + b - j)) j i]?
  | 0, i => congrArg (·[i]?) (List.filter_eq_self.2 fun _ _ => decide_eq_true rfl)
  | j + 1, i => by
    have n : (places a b).Nodup := List.nodup_append.2
      ⟨List.pairwise_map.2 ((List.nodup_finRange a).imp fun h e => h (inl.inj e)), List.pairwise_map.2 ((List.nodup_finRange b).imp fun h e => h (inr.inj e)), by simp⟩
    rw [lift, ← free_get d j, show (places a b).filter (Scheme.vectorOfRanks d (j + 1) · = 0) = _ from Eq.trans ?_ (drop_one _ (d j % (a + b - j)) (n.sublist (List.filter_sublist (p := (Scheme.vectorOfRanks d j · = 0))))), List.getElem?_eraseIdx]
    · split <;> rfl
    · rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases q : ((places a b).filter (Scheme.vectorOfRanks d j · = 0))[d j % (a + b - j)]? = some x
      · rw [show Scheme.vectorOfRanks d (j + 1) x = 1 from ite_eq_left q]; simp [q]
      · rw [show Scheme.vectorOfRanks d (j + 1) x = Scheme.vectorOfRanks d j x from ite_eq_right q]; simp [q]
/-- The number of a position, where the first half comes before the second. -/
def pos : Fin a ⊕ Fin b → ℕ := Sum.elim Fin.val (a + ·)
theorem places_get (i : ℕ) (x : Fin a ⊕ Fin b) : (places a b)[i]? = some x ↔ i = pos x := by
  rw [places, List.getElem?_append, List.length_map, List.length_finRange, List.getElem?_map, List.getElem?_map]
  have f {n : ℕ} (i : ℕ) (y : Fin n) : (List.finRange n)[i]? = some y ↔ i = y := by
    rw [List.getElem?_eq_some_iff]; exact ⟨fun ⟨_, e⟩ => by rw [← e]; simp, fun e => ⟨by simp [e], Fin.ext (by simp [e])⟩⟩
  split <;> rcases x with x | x <;> simp [pos, f] <;> omega
/-- The number `spot n d j` is the position chosen at step `j`. -/
def spot (n : ℕ) (d : ℕ → ℕ) (j : ℕ) : ℕ := lift (fun j => d j % (n - j)) j (d j % (n - j))
theorem spot_lt {n j : ℕ} (d : ℕ → ℕ) (h : j < n) : spot n d j < n := by
  have := lift_le (fun j => d j % (n - j)) j (d j % (n - j)); have := Nat.mod_lt (d j) (show 0 < n - j by omega); unfold spot; omega
/-- A sampled vector is the sum of the unit vectors at the chosen positions. -/
theorem pick_sum (d : ℕ → ℕ) (x : Fin a ⊕ Fin b) : ∀ t, Scheme.vectorOfRanks d t x = ((List.range t).reverse.map fun j => bit (spot (a + b) d j = pos x)).foldr (· + ·) 0
  | 0 => rfl
  | t + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.foldr_cons, ← pick_sum d x t, spot, ← places_get, ← free_get]
    by_cases q : ((places a b).filter (Scheme.vectorOfRanks d t · = 0))[d t % (a + b - t)]? = some x
    · rw [show Scheme.vectorOfRanks d (t + 1) x = 1 from ite_eq_left q, bit_one.2 q, _root_.of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? q)).2]; rfl
    · rw [show Scheme.vectorOfRanks d (t + 1) x = Scheme.vectorOfRanks d t x from ite_eq_right q, show bit _ = 0 from ite_eq_right q, zero_add]
/-- So an inner product with its second half is a sum of only `t` terms. -/
theorem dot_pick (d : ℕ → ℕ) (v : ℕ → Bit) : ∀ t, t ≤ a + b → (fun c : Fin b => v c) ⬝ᵥ ((Scheme.vectorOfRanks d t : Fin a ⊕ Fin b → Bit) ∘ inr) =
    ((List.range t).reverse.map fun j => bit (a ≤ spot (a + b) d j) * v (spot (a + b) d j - a)).foldr (· + ·) 0
  | 0, _ => dot_zero fun _ => rfl
  | t + 1, h => by
    have l := spot_lt d (show t < a + b from h)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.foldr_cons, ← dot_pick d v t (by omega), dotProduct_comm, dotProduct_comm _ (_ ∘ _),
      show (Scheme.vectorOfRanks d (t + 1) : Fin a ⊕ Fin b → Bit) ∘ inr = fun c : Fin b => bit (spot (a + b) d t = a + c) + ((Scheme.vectorOfRanks d t : Fin a ⊕ Fin b → Bit) ∘ inr) c from funext fun c => by
        simp only [Function.comp, pick_sum, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.foldr_cons]; rfl, dot_add]
    refine congrArg (· + _) ?_
    by_cases q : a ≤ spot (a + b) d t
    · rw [bit_one.2 q, one_mul, ← dot_unit ⟨spot (a + b) d t - a, by omega⟩ fun c : Fin b => v c]
      exact congrArg (· ⬝ᵥ _) (funext fun c => bit_congr ⟨fun e => Fin.ext (by simp only; omega), fun e => by rw [e]; simp only; omega⟩)
    · rw [show bit _ = 0 from ite_eq_right q, zero_mul, dotProduct_comm]; exact dot_zero fun c => ite_eq_right (by omega)
/-- Each earlier choice costs one comparison and one increment, or six gates for each bit. -/
theorem lift_cost {r : ℕ → X → ℕ} : ∀ (j : ℕ) (i : X → ℕ) (W : Wires X), (∀ k, k < j → Num L W (r k) ∧ ∀ x, r k x < 2 ^ L) → Num L W i → (∀ x, i x + j < 2 ^ L) →
    Cost (j * (L * 6)) W (vec (bnum L fun x => lift (r · x) j (i x)))
  | 0, _, _, _, hi, _ => .done hi.vec
  | j + 1, i, W, hr, hi, h => by
    refine (Cost.bind (ltv L (r j) i (fun _ => True) W (hr j (by omega)).1 hi (fun x => ⟨(hr j (by omega)).2 x, by have := h x; omega⟩) (.const _)) fun V u s => (addc L 0 i _ V (fun k => u (hi k)) (s _ rfl)).bind fun V' u' s' =>
      lift_cost j (fun x => if i x < r j x then i x else i x + 1) V' (fun k q => (hr k (by omega)).imp_left fun p b => u' (u (p b))) (cast (congrArg (Num L V') (funext fun x => ?_)) (hasV s')) fun x => by have := h x; split <;> omega).le ?_
    · simp only [and_true]; split <;> split <;> omega
    · rw [Nat.succ_mul j]; omega
/-- Comparing `L` bits of a number with a constant takes two gates for each bit. -/
theorem eqc {c : X → ℕ} (h : Num L W c) (v : ℕ) : B1 (L * 2) W fun x => c x % 2 ^ L = v % 2 ^ L :=
  (Nat.card_fin L ▸ B1.all (fun (i : Fin L) x => bnum L c x i = 1 ↔ v.testBit i = true) fun i => C1.un (n := 0) (fun u => bit (u = 1 ↔ v.testBit i = true)) (h i).c1 :).congr fun x => by
    simp only [bnum, bit_one, ← Bool.eq_iff_iff]
    refine ⟨fun q => Nat.eq_of_testBit_eq fun i => ?_, fun q i => ?_⟩
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases w : i < L
      · rw [q ⟨i, w⟩]
      · simp [w]
    · simpa only [Nat.testBit_mod_two_pow, i.2, decide_true, Bool.true_and] using congrArg (·.testBit i) q
/-- After 40960 gates have been spent once, each test `c x = v` takes one more gate. -/
theorem hot {c : X → ℕ} (h : Num 21 W c) (lt : ∀ x, c x < 2 ^ 20) : ∃ T : Wires X, Cost 40960 W T ∧ ∀ V : Wires X, (∀ g, T g → Has V g) → ∀ v, v < 2 ^ 20 → B1 1 V fun x => c x = v := by
  refine ⟨_, ((Cost.vec fun v : Fin 1024 => eqc (L := 10) (c := c) (fun i => h ⟨i, by omega⟩) v).both (Cost.vec fun v : Fin 1024 => eqc (L := 10) (c := fun x => c x / 2 ^ 10)
    (fun i => by simpa only [bnum, Nat.testBit_div_two_pow] using h ⟨i + 10, by omega⟩) v)).le (by rw [Nat.card_fin]), fun V s v q => ?_⟩
  exact (B1.op (n := 0) (m := 0) And (s _ (.inl ⟨⟨v % 1024, by omega⟩, rfl⟩)).c1 (s _ (.inr ⟨⟨v / 1024, by omega⟩, rfl⟩)).c1).congr fun x => by have := lt x; simp only; omega
/-- A sum of bits costs its terms, and one more gate for each. -/
theorem fold_mem {ι : Type} {n : ℕ} (v : ι → X → Bit) : ∀ l : List ι, (∀ i ∈ l, C1 n W (v i)) → C1 (l.length * (n + 1)) W fun x => (l.map fun i => v i x).foldr (· + ·) 0
  | [], _ => (Has.const 0).c1
  | a :: l, c => ((c a List.mem_cons_self).op (· + ·) (fold_mem v l fun i q => c i (List.mem_cons_of_mem _ q))).le (by rw [List.length_cons, Nat.succ_mul]; omega)
end ShannonKEM.Gates
