import ThresholdCircuits.Networks.Legs
import ThresholdCircuits.Formulas.Digits
import ThresholdCircuits.Reductions.Loads

/-!
# Networks with arbitrary tables

A *drawing* is a network in which only the heights of the entries matter, and not their formulas. The main point of
this file is that a sum over all orders of some tensor factors needs only one network for the factors: the end points
agree on the order, and hand their legs to the right factors (`Drawing.sum_orders`).
-/

namespace ThresholdCircuits

open Finset

variable {ι ι' κ α V V' I O : Type} {S S' : Finset V} {loc : ι → V} {y y' τ : Load V} {H H' ℓ : ℕ}
  {T T' : (ι → Bool) → ℤ}

/-- `T` is the value of a network on `S` with load at most `y` and entries at most `2 ^ H`. -/
def Drawing (S : Finset V) (loc : ι → V) (y : Load V) (H : ℕ) (T : (ι → Bool) → ℤ) : Prop :=
  ∃ c, Net S loc y c T ∧ c.height ≤ H

/-- The wires `τ` form a connected graph on the points `S`. -/
structure Spans (τ : Load V) (S : Finset V) : Prop where
  within : Within τ S
  connects : Connects τ S
  nonempty : S.Nonempty

/-- How often each value occurs. -/
def histogram [Fintype I] [DecidableEq O] (o : I → O) (s : O) : ℕ := #{i | o i = s}

/-- Two sequences with the same histogram differ by a permutation. -/
theorem exists_perm_of_histogram [Fintype I] [DecidableEq O] {o o' : I → O} (h : histogram o = histogram o') :
    ∃ π : I ≃ I, ∀ i, o (π i) = o' i :=
  have e (s) : {i // o' i = s} ≃ {i // o i = s} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype, histogram] using (congrFun h s).symm)
  ⟨.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

namespace Drawing

theorem congr (h : Drawing S loc y H T) (e : ∀ x, T' x = T x) : Drawing S loc y H T' := (funext e : T' = T) ▸ h

theorem mono (h : Drawing S loc y H T) (hS : S ⊆ S') (hy : y ≤ y') (hH : H ≤ H') : Drawing S' loc y' H' T :=
  let ⟨c, h, le⟩ := h; ⟨c, h.mono hS hy le_rfl, le.trans hH⟩

theorem abs_le (h : Drawing S loc y H T) (x) : |T x| ≤ 2 ^ (y.card + #S * H) :=
  let ⟨_, h, le⟩ := h; (h.abs_le x).trans (pow_le_pow_right₀ one_le_two (by gcongr))

theorem comp {loc' : ι' → V} (h : Drawing S loc y H T) (φ) (hφ : IsRenaming φ fun i j => loc' j = loc i) :
    Drawing S loc' y H fun x => T (φ x) :=
  let ⟨c, h, le⟩ := h; ⟨c, h.comp φ hφ, le⟩

theorem rename {loc' : ι' → V} (h : Drawing S loc y H T) (ρ : ι → ι') (hρ : ∀ i, loc' (ρ i) = loc i) :
    Drawing S loc' y H fun x => T fun i => x (ρ i) :=
  let ⟨c, h, le⟩ := h; ⟨c, h.rename ρ hρ, le⟩

theorem mul (h : Drawing S loc y H T) (h' : Drawing S loc y' H' T') :
    Drawing S loc (y + y') (H + H') fun x => T x * T' x :=
  let ⟨_, h, le⟩ := h; let ⟨_, h', le'⟩ := h'; ⟨_, h.mul h', add_le_add le le'⟩

theorem prod [Fintype α] {y : α → Load V} {T : α → (ι → Bool) → ℤ} (h : ∀ a, Drawing S loc (y a) H (T a)) :
    Drawing S loc (∑ a, y a) (Fintype.card α * H) fun x => ∏ a, T a x := by
  choose c h le using h
  obtain ⟨c', hc⟩ := Cost.exists_bound c
  exact ⟨_, Net.prod (c := ⟨H, c'.size, c'.degree⟩) univ fun a _ => (h a).mono subset_rfl le_rfl ⟨le a, (hc a).2⟩,
    le_rfl⟩

protected theorem push {S' : Finset V'} (h : Drawing S loc y H T) (π : V → V') (hS : ∀ v ∈ S, π v ∈ S') :
    Drawing S' (fun i => π (loc i)) (push π y) (#S * H) T :=
  let ⟨_, h, le⟩ := h; ⟨_, h.push π hS, Nat.mul_le_mul_left _ le⟩

theorem contract [Fintype κ] [DecidableEq κ] {loc' : κ → V} {F : (ι ⊕ κ → Bool) → ℤ} {G : (κ → Bool) → ℤ}
    (hF : Drawing S (Sum.elim loc loc') y H F) (hG : Drawing S loc' y' H' G) (hS : ∀ k, loc' k ∈ S) :
    Drawing S loc (y + y') (H + H' + Fintype.card κ) fun x => ∑ z, F (Sum.elim x z) * G z :=
  let ⟨_, hF, le⟩ := hF; let ⟨_, hG, le'⟩ := hG; ⟨_, hF.contract hG hS, Nat.add_le_add_right (add_le_add le le') _⟩

/-- Any tensor can be drawn by leading all its legs to one point. -/
theorem star [Fintype ι] {p : V} (hp : p ∈ S) (hS : ∀ i, loc i ∈ S) (h : ∀ x, |T x| ≤ 2 ^ H) :
    Drawing S loc (loadOf fun i => (loc i, p)) (H + (7 * Fintype.card ι + 1)) T := by
  obtain ⟨_, _, h⟩ := Affordable.exists_formula h
  have centre := Net.single (loc := fun _ => p) hp h fun _ _ e => congrArg T (funext fun i => e i rfl)
  exact ⟨_, (centre.move_legs hS fun _ => hp).mono subset_rfl (add_zero _).le le_rfl, le_rfl⟩

/-- Only the legs that the tensor reads have to be led to the point. -/
theorem star_of_reads [Fintype ι] {p : V} {P : ι → Prop} [DecidablePred P] (hp : p ∈ S) (hS : ∀ i, loc i ∈ S)
    (h : ∀ x, |T x| ≤ 2 ^ H) (reads : DependsOn T {i | P i}) :
    Drawing S loc (∑ i, if P i then {(loc i, p)} else 0) (H + (7 * Fintype.card ι + 1)) T := by
  have restricted := star (ι := {i // P i}) (loc := (loc ·)) hp (hS ·) fun x =>
    h fun i => if h : P i then x ⟨i, h⟩ else false
  have load : (loadOf fun i : {i // P i} => (loc i, p)) = ∑ i, if P i then {(loc i, p)} else 0 :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun i hi => ite_eq_right fun h => hi ⟨⟨i, h⟩, rfl⟩)
      fun i => (ite_eq_left i.2).symm
  have fewer := Fintype.card_subtype_le P
  exact ((restricted.rename Subtype.val fun _ => rfl).mono subset_rfl load.le (by omega)).congr
    fun _ => reads fun i (h : P i) => by simp [h]

/-- Add up `2 ^ ℓ` ways of connecting the same network to the legs. Only the points of the tree need to know which one
is meant. -/
theorem sum_rename [Fintype κ] [Fintype α] {loc' : κ → V} {G : (κ → Bool) → ℤ} (h : Drawing S loc' y H G)
    (tree : Spans τ S') (sub : S' ⊆ S) (hS : ∀ k, loc' k ∈ S') (ρ : α → κ → ι) (hρ : ∀ a k, loc (ρ a k) = loc' k)
    (hα : Fintype.card α ≤ 2 ^ ℓ) :
    Drawing S loc (ℓ • τ + y) (#S' * ℓ + H + Fintype.card κ) fun x => ∑ a, G fun k => x (ρ a k) := by
  classical
  -- Handing the legs over in one given way takes no wires.
  have hand (a : α) : Net S' (Sum.elim loc loc') 0 _ _ := Net.of_factors <| .prod univ fun k =>
    .single (hS k) (.eq (.inl (ρ a k)) (.inr k)) fun x x' h => by simp only [h (.inl _) (hρ a k), h (.inr k) rfl]
  have switch := Net.sum_index hand hα (by simp [Within]) tree.within tree.connects tree.nonempty le_rfl
  refine (contract ⟨_, switch.mono sub (zero_add _).le le_rfl, by simp⟩ h fun k => sub (hS k)).congr fun x => ?_
  simp only [sum_mul]
  refine (sum_comm.trans (sum_congr rfl fun a _ => ?_)).symm
  rw [Fintype.sum_eq_single fun k => x (ρ a k), prod_eq_one fun _ _ => by exact ite_eq_left rfl, one_mul]
  intro z ne
  rw [Fintype.prod_boole, ite_eq_right <| by exact fun h => ne (funext h).symm, zero_mul]

/-- **Summing over all orders.** Let `G o` depend symmetrically on the sequence `o`. The sum over all sequences with the
histogram of `o₀` has the network of `G o₀`, and a tree on which the end points learn the order. -/
theorem sum_orders [Fintype ι] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {G : (I → O) → (I × ι → Bool) → ℤ} {o₀ : I → O} (h : Drawing S (fun p => loc p.2) y H (G o₀))
    (symm : ∀ (π : I ≃ I) o x, G (fun i => o (π i)) (fun p => x (π p.1, p.2)) = G o x)
    (tree : Spans τ S') (sub : S' ⊆ S) (hS : ∀ k, loc k ∈ S')
    (few : #{o : I → O | histogram o = histogram o₀} ≤ 2 ^ ℓ) :
    Drawing S (fun p => loc p.2) (ℓ • τ + y) (#S' * ℓ + H + Fintype.card (I × ι))
      fun x => ∑ o with histogram o = histogram o₀, G o x := by
  choose π hπ using fun o : ({o : I → O | histogram o = histogram o₀} : Finset _) =>
    exists_perm_of_histogram (mem_filter.1 o.2).2
  refine (h.sum_rename tree sub (fun _ => hS _) (fun o p => (π o p.1, p.2)) (fun _ _ => rfl)
    (by rwa [Fintype.card_coe])).congr fun x => ?_
  rw [← sum_coe_sort]
  exact sum_congr rfl fun o _ => by rw [← symm (π o)]; simp only [hπ]

/-- Taking one binary digit of each node leaves entries of absolute value at most 1. -/
theorem flatten [Fintype ι] [DecidableEq V] (h : Drawing S loc y H T) :
    ∃ G : (S → Fin (H + 1)) → (ι → Bool) → ℤ,
      (∀ e, Drawing S loc y 0 (G e)) ∧ ∀ x, T x = ∑ e, 2 ^ (∑ v, (e v).1) * G e x := by
  obtain ⟨c, ⟨W, _, _, ends, F, fits, ⟨f, cheap, reads, eF⟩, eT⟩, le⟩ := h
  choose! digit small sum using fun z => exists_digits (H := H) (z := z)
  have bound (v x) := ((cheap v).1 x).trans (pow_le_pow_right₀ one_le_two le)
  choose s m node using fun v e => Affordable.exists_formula (H := 0) fun x => small _ (bound v x) e
  obtain ⟨c', hc⟩ := Cost.exists_bound fun p : S × _ => ⟨0, s p.1 p.2, m p.1 p.2⟩
  have nodes (e : S → Fin (H + 1)) : Factors S (Sees loc ends) _ fun x => ∏ v : S, digit (f v x) (e v) :=
    .prod (c := ⟨0, c'.size, c'.degree⟩) univ fun v : S =>
      .single v.2 ((node v (e v)).mono ⟨le_rfl, (hc (v, e v)).2⟩) fun x x' h => by simp only [reads v h]
  refine ⟨fun e x => ∑ z, ∏ v : S, digit (f v (Sum.elim x z)) (e v),
    fun e => ⟨_, ⟨W, inferInstance, inferInstance, ends, _, fits, nodes e, fun _ => rfl⟩, by simp⟩, fun x => ?_⟩
  simp only [eT, eF, mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← Fintype.prod_sum fun (v : S) (e : Fin _) => 2 ^ e.1 * digit (f v (Sum.elim x z)) e, ← prod_coe_sort]
  exact prod_congr rfl fun v _ => (sum _ (bound ..)).symm

end Drawing

theorem sum_range_div {z : ℕ} (hz : 0 < z) (f : ℕ → Load V) (m : ℕ) :
    ∑ a ∈ range (z * m), f (a / z) = ∑ a ∈ range m, z • f a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have last (a) (ha : a ∈ range z) : f ((z * m + a) / z) = f m := by
      rw [Nat.mul_add_div hz, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
    rw [mul_add_one, sum_range_add, ih, sum_range_succ, sum_congr rfl last, sum_const, card_range]

/-- A load is determined by the number of wires between each two points. -/
theorem Within.eq_sum_count [DecidableEq V] (hS : Within y S) : y = ∑ e : S ×ˢ S, y.count e.1 • {e.1} := by
  rw [sum_coe_sort _ fun e => y.count e • ({e} : Load V)]
  ext e
  simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton, mul_ite, mul_one, mul_zero,
    sum_ite_eq]
  split_ifs with h
  exacts [rfl, Multiset.count_eq_zero.2 fun he => h (mem_product.2 (hS e he))]

/-- A load with `O(N)` wires fits into `N` copies of one of finitely many loads, with a bounded loss in length. -/
theorem exists_rounding (S : Finset V) {ρ : V → V → ℝ} (hρ : ∀ u v, 0 ≤ ρ u v) :
    ∃ loss : ℝ, ∀ C : ℕ, ∃ B : Finset (Load V), ∀ N > 0, ∀ y, Within y S → y.card ≤ N * C →
      ∃ β ∈ B, y ≤ N • β ∧ N * len ρ β ≤ len ρ y + N * loss := by
  classical
  refine ⟨∑ e : S ×ˢ S, ρ e.1.1 e.1.2, fun C =>
    ⟨univ.image fun n : S ×ˢ S → Fin (C + 1) => ∑ e, ((n e : ℕ) + 1) • {e.1}, fun N hN y hS hy => ?_⟩⟩
  refine ⟨_, mem_image_of_mem _ (mem_univ fun e : S ×ˢ S =>
    ⟨y.count e.1 / N, Nat.lt_succ_of_le (Nat.div_le_of_le_mul ((y.count_le_card _).trans hy))⟩), ?_, ?_⟩
  · rw [smul_sum]
    refine hS.eq_sum_count.trans_le (sum_le_sum fun e _ => ?_)
    rw [smul_smul]
    exact nsmul_le_nsmul_left (Multiset.zero_le _) (Nat.lt_mul_div_succ _ hN).le
  · rw [congrArg (len ρ) hS.eq_sum_count]
    simp only [len_sum, len_nsmul, len_singleton, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
      (mod_cast Nat.add_le_add_right (Nat.mul_div_le (y.count e.1) N) N) (hρ ..)

end ThresholdCircuits
