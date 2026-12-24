import Vrf.Transparency.Proof.SeedHeap
import Vrf.Vole.Statement.Complete
/-! # Many challenges have a short opening

A challenge hides one leaf of each group. Families of such choices are built from the bottom of the tree, with a bound on the seeds
of each, and counted by the sum of `z ^ bound`. -/
noncomputable section
namespace Vrf.Transparency.Openings
open Classical Finset Vrf.Vole Vrf.Math Vrf.Batch.AsconBatch
section Any
variable {P ι κ : Type} (grp : ι → κ)
theorem count_congr {h h' : ι → Prop} (T : Tr P ι) (e : ∀ x ∈ T.leaves, h x ↔ h' x) : T.count h = T.count h' := by
  induction T with
  | leaf x => simp [Tr.count, e x (by simp [Tr.leaves])]
  | node p l r a b =>
    rw [Tr.count, Tr.count, a fun x m => e x (List.mem_append_left _ m), b fun x m => e x (List.mem_append_right _ m)]
    exact if_congr (forall₂_congr fun x m => not_congr (e x m)) rfl rfl
inductive Perfect : Tr P ι → ℕ → Prop
  | leaf x : Perfect (.leaf x) 0
  | node p {l r h} : Perfect l h → Perfect r h → Perfect (.node p l r) (h + 1)
theorem Perfect.count {T : Tr P ι} {h} (p : Perfect T h) (hid : ι → Prop) : let m := T.leaves.countP (hid ·)
    T.count hid + m ≤ m * h + if m ≤ 1 then 1 else 0 := by
  induction p with
  | leaf x => by_cases e : hid x <;> simp [Tr.count, Tr.leaves, e]
  | @node p l r h _ _ a b =>
    intro m; rw [Tr.count]; split
    · rw [show m = 0 from List.countP_eq_zero.2 (by simpa using ‹_›)]; simp
    · have : m ≠ 0 := fun e => ‹¬ _› (by simpa using List.countP_eq_zero.1 e)
      have e : m = _ + _ := List.countP_append ..
      dsimp only at a b
      generalize l.leaves.countP _ = u, r.leaves.countP _ = v at *
      rw [e, Nat.mul_succ, Nat.add_mul]; split_ifs at * <;> omega
/-- `H` holds one leaf of `T` for each group in `S`. -/
def Picks (T : Tr P ι) (S : Finset κ) (H : Finset ι) : Prop := (∀ x ∈ H, x ∈ T.leaves) ∧ Set.InjOn grp H ∧ H.image grp = S
theorem Picks.onto {T : Tr P ι} {S H} (p : Picks grp T S H) {i} (m : i ∈ S) : ∃ x ∈ H, grp x = i := mem_image.1 (p.2.2 ▸ m)
def Has (z : ℕ) (T : Tr P ι) (S : Finset κ) (g : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (f : J → Finset ι) (b : J → ℕ),
  f.Injective ∧ (∀ j, Picks grp T S (f j) ∧ T.count (· ∈ f j) ≤ b j) ∧ ∑ j, z ^ b j = g
variable {grp} {z : ℕ}
theorem has_empty (T : Tr P ι) : Has grp z T ∅ z :=
  ⟨Unit, inferInstance, fun _ => ∅, fun _ => 1, fun _ _ _ => rfl, fun _ => ⟨by simp [Picks], by cases T <;> simp [Tr.count]⟩, by simp⟩
/-- Each group has `r` leaves in `T`. -/
def Rich (grp : ι → κ) (T : Tr P ι) (r : ℕ) : Prop := ∀ i, ∃ e : Fin r → ι, e.Injective ∧ ∀ s, e s ∈ T.leaves ∧ grp (e s) = i
def flat (z h r m : ℕ) : ℕ := r ^ m * z ^ (m * h + (if m ≤ 1 then 1 else 0) - m)
theorem has_flat {T : Tr P ι} {h r} (p : Perfect T h) (nd : T.leaves.Nodup) (rich : Rich grp T r) (S : Finset κ) :
    Has grp z T S (flat z h r S.card) := by
  choose e inj he using rich
  have mem (j : S → Fin r) x : x ∈ univ.image (fun i : S => e i (j i)) ↔ ∃ i : S, e i (j i) = x := by simp only [mem_image, mem_univ, true_and]
  have same {i i' : S} {s s'} (q : e i s = e i' s') : i = i' := Subtype.ext (by rw [← (he i s).2, q, (he i' s').2])
  refine ⟨S → Fin r, inferInstance, fun j => univ.image fun i : S => e i (j i), fun _ => _, fun j j' q => funext fun i => ?_, fun j => ?_,
    by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; rfl⟩
  · beta_reduce at q
    obtain ⟨i', q'⟩ := (mem j' _).1 (q ▸ (mem j _).2 ⟨i, rfl⟩)
    cases same q'; exact (inj _ q').symm
  have pick : Picks grp T S (univ.image fun i : S => e i (j i)) := by
    refine ⟨fun x m => ?_, fun x m y m' q => ?_, by rw [image_image]; simp [Function.comp_def, he]⟩
    · obtain ⟨i, rfl⟩ := (mem j x).1 m; exact (he ..).1
    · obtain ⟨i, rfl⟩ := (mem j x).1 m; obtain ⟨i', rfl⟩ := (mem j y).1 m'
      rw [(he ..).2, (he ..).2] at q; cases Subtype.ext q; rfl
  refine ⟨pick, ?_⟩
  beta_reduce
  generalize univ.image (fun i : S => e i (j i)) = H at pick
  have := p.count (· ∈ H)
  rw [show T.leaves.countP _ = S.card by
    rw [← pick.2.2, card_image_of_injOn pick.2.1, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
    congr 1; ext x; simpa using pick.1 x] at this
  omega
def join (z : ℕ) (g g' : ℕ → ℕ) (m : ℕ) : ℕ := if m = 0 then z else ∑ a ∈ range (m + 1), m.choose a * (g a * g' (m - a))
theorem has_join {l r : Tr P ι} {g g' : ℕ → ℕ} (p : P) (nd : (Tr.node p l r).leaves.Nodup) (S : Finset κ)
    (a : ∀ U ⊆ S, Has grp z l U (g U.card)) (b : ∀ U ⊆ S, Has grp z r U (g' U.card)) :
    Has grp z (.node p l r) S (join z g g' S.card) := by
  rw [join]; split
  · rw [card_eq_zero.1 ‹#S = 0›]; exact has_empty _
  rename_i ne
  have dis := (List.nodup_append.1 nd).2.2
  choose J i f c inj ok sum using fun U : S.powerset => a U (mem_powerset.1 U.2)
  choose J' i' f' c' inj' ok' sum' using fun U : S.powerset => b (S \ U) sdiff_subset
  have L U j j' x (m : x ∈ l.leaves) : x ∈ f U j ∪ f' U j' ↔ x ∈ f U j := by
    simpa using fun h => (dis x m x ((ok' U j').1.1 x h) rfl).elim
  have R U j j' x (m : x ∈ r.leaves) : x ∈ f U j ∪ f' U j' ↔ x ∈ f' U j' := by
    simpa using fun h => (dis x ((ok U j).1.1 x h) x m rfl).elim
  refine ⟨Σ U, J U × J' U, inferInstance, fun j => f _ j.2.1 ∪ f' _ j.2.2, fun j => c _ j.2.1 + c' _ j.2.2, ?_, ?_, ?_⟩
  · rintro ⟨U, j, j'⟩ ⟨V, k, k'⟩ (e : _ ∪ _ = _ ∪ _)
    have e₁ : f U j = f V k := ext fun x => ⟨fun m => (L V k k' x ((ok U j).1.1 x m)).1 (e ▸ mem_union_left _ m),
      fun m => (L U j j' x ((ok V k).1.1 x m)).1 (e ▸ mem_union_left _ m)⟩
    have e₂ : f' U j' = f' V k' := ext fun x => ⟨fun m => (R V k k' x ((ok' U j').1.1 x m)).1 (e ▸ mem_union_right _ m),
      fun m => (R U j j' x ((ok' V k').1.1 x m)).1 (e ▸ mem_union_right _ m)⟩
    cases (Subtype.ext (by rw [← (ok U j).1.2.2, e₁, (ok V k).1.2.2]) : U = V)
    cases inj _ e₁; cases inj' _ e₂; rfl
  · rintro ⟨U, j, j'⟩
    obtain ⟨⟨m, n, e⟩, w⟩ := ok U j; obtain ⟨⟨m', n', e'⟩, w'⟩ := ok' U j'
    have ap x y (h : x ∈ f U j) (h' : y ∈ f' U j') : grp x ≠ grp y := fun q =>
      (mem_sdiff.1 (e' ▸ mem_image_of_mem grp h')).2 (q ▸ e ▸ mem_image_of_mem grp h)
    refine ⟨⟨fun x h => List.mem_append.2 ((mem_union.1 h).imp (m x) (m' x)), fun x h y h' q => ?_, ?_⟩, ?_⟩
    · rcases mem_union.1 h with h | h <;> rcases mem_union.1 h' with h' | h'
      exacts [n h h' q, (ap _ _ h h' q).elim, (ap _ _ h' h q.symm).elim, n' h h' q]
    · rw [image_union, e, e', union_sdiff_of_subset (mem_powerset.1 U.2)]
    · rw [Tr.count]; split
      · rename_i no
        refine (ne (card_eq_zero.2 ?_)).elim
        rw [← union_sdiff_of_subset (mem_powerset.1 U.2), ← e', ← e, ← image_union, image_eq_empty]
        exact eq_empty_of_forall_notMem fun x h => no x (List.mem_append.2 ((mem_union.1 h).imp (m x) (m' x))) h
      · rw [count_congr l (L U j j'), count_congr r (R U j j')]; exact add_le_add w w'
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, pow_add, ← sum_mul_sum, sum, sum']
    rw [sum_coe_sort _ fun U : Finset κ => g U.card * g' (S \ U).card,
      sum_congr rfl fun U h => by rw [card_sdiff_of_subset (mem_powerset.1 h)], sum_powerset_apply_card fun a => g a * g' (S.card - a)]
    rfl
/-- The low digits of the sum add up to the number of choices with a low bound. -/
theorem digits {J : Type} [Fintype J] (b : J → ℕ) (K : ℕ) (h : Fintype.card J < z + 1) :
    (∑ j, (z + 1) ^ b j) % (z + 1) ^ (K + 1) % z ≤ #{j | b j ≤ K} := by
  have lo : ∑ j with b j ≤ K, (z + 1) ^ b j < (z + 1) ^ (K + 1) :=
    (sum_le_card_nsmul _ _ _ fun j m => Nat.pow_le_pow_right z.succ_pos (mem_filter.1 m).2).trans_lt (by
      rw [pow_succ', smul_eq_mul]; exact Nat.mul_lt_mul_of_pos_right ((card_le_univ _).trans_lt h) (by positivity))
  rw [← sum_filter_add_sum_filter_not univ (b · ≤ K), Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_sum fun j m =>
    pow_dvd_pow _ (not_le.1 (mem_filter.1 m).2)), add_zero, Nat.mod_mod, Nat.mod_eq_of_lt lo, sum_nat_mod,
    sum_congr rfl fun j _ => show (z + 1) ^ b j % z = 1 % z from ((show z + 1 ≡ 1 [MOD z] by simp [Nat.ModEq]).pow _).trans (by rw [one_pow]), ← sum_nat_mod, ← card_eq_sum_ones]
  exact Nat.mod_le ..
theorem but_one {J C : Type} [Finite C] {c : J → C} (inj : c.Injective) (o : C) (s : Finset J) (p : C → Prop) (h : ∀ j ∈ s, p (c j)) :
    #s ≤ Nat.card {x // x ≠ o ∧ p x} + 1 := by
  have := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans (card_le_card_of_injOn c (fun j m => ?_) inj.injOn) (card_insert_le o _)
  by_cases e : c j = o <;> simp [e, h j m]
end Any

/-! ## The heap -/
section Heap
variable {ι : Type} {n : ℕ} {name : ℕ → ι}
theorem heap_perfect (h p) (h0 : 0 < p) (lo : n ≤ 2 ^ h * p) (hi : 2 ^ h * (p + 1) ≤ 2 * n) : Perfect (heap n name p) h := by
  induction h generalizing p with
  | zero => rw [heap, if_neg (by omega)]; exact .leaf _
  | succ h ih =>
    have : 1 * (p + 1) ≤ 2 ^ h * (p + 1) := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    rw [pow_succ] at lo hi
    rw [heap, if_pos ⟨h0, by nlinarith⟩]
    exact .node _ (ih _ (by omega) (by nlinarith) (by nlinarith)) (ih _ (by omega) (by nlinarith) (by nlinarith))
theorem heap_nodup (inj : ∀ s < n, ∀ t < n, name s = name t → s = t) {p} (h0 : 0 < p) (h2 : p < 2 * n) : (heap n name p).leaves.Nodup :=
  have ⟨a, b⟩ := heap_facts n p h0 h2
  leaves_heap n name p ▸ a.map_on fun x hx y hy => inj x ((b x).1 hx).1 y ((b y).1 hy).1
variable {grp : ι → Fin 11} (inj : ∀ s < n, ∀ t < n, name s = name t → s = t) (hg : ∀ t < n, (grp (name t)).val = t % 11) (z : ℕ)
include inj hg
theorem heap_flat {h p} (h0 : 0 < p) (lo : n ≤ 2 ^ h * p) (hi : 2 ^ h * (p + 1) ≤ 2 * n) (S) :
    Has grp z (heap n name p) S (flat z h (2 ^ h / 11) S.card) := by
  have : 1 * (p + 1) ≤ 2 ^ h * (p + 1) := Nat.mul_le_mul_right _ Nat.one_le_two_pow
  refine has_flat (heap_perfect h p h0 lo hi) (heap_nodup inj h0 (by omega)) (fun i => ?_) S
  have hi' := hi; rw [Nat.mul_succ] at hi'
  let t (s : Fin (2 ^ h / 11)) := 2 ^ h * p - n + (i + 11 - (2 ^ h * p - n) % 11) % 11 + 11 * s
  have lt s : n + t s < 2 ^ h * p + 2 ^ h ∧ 2 ^ h * p ≤ n + t s ∧ t s % 11 = i := by have := s.2; have := i.2; simp only [t]; omega
  refine ⟨fun s => name (t s), fun s s' e => ?_, fun s => ⟨?_, Fin.ext ((hg _ (by have := lt s; omega)).trans (lt s).2.2)⟩⟩
  · have := inj _ (by have := lt s; omega) _ (by have := lt s'; omega) e
    simp only [t] at this; omega
  · rw [leaves_heap]
    exact List.mem_map_of_mem (((heap_facts n p h0 (by omega)).2 _).2 ⟨by have := lt s; omega, h,
      Nat.div_eq_of_lt_le (mul_comm p _ ▸ (lt s).2.1) (by rw [Nat.succ_mul, mul_comm p]; exact (lt s).1)⟩)
omit inj hg in
/-- The sums for 0 to 11 groups in a subtree of height `e + 6`. -/
def row : ℕ → List ℕ
  | 0 => (List.range 12).map (flat z 6 5)
  | e + 1 => (List.range 12).map fun m => if m = 1 then flat z (e + 7) (2 ^ (e + 7) / 11) 1 else join z ((row e).getD · 0) ((row e).getD · 0) m
omit inj hg in
theorem getD_range (f : ℕ → ℕ) (S : Finset (Fin 11)) : ((List.range 12).map f).getD S.card 0 = f S.card := by
  have : S.card < 12 := (card_le_univ S).trans_lt (by simp)
  simp [this]
theorem heap_row (e p) (h0 : 0 < p) (lo : n ≤ 2 ^ (e + 6) * p) (hi : 2 ^ (e + 6) * (p + 1) ≤ 2 * n) (S) :
    Has grp z (heap n name p) S ((row z e).getD S.card 0) := by
  induction e generalizing p S with
  | zero => rw [row, getD_range]; exact heap_flat inj hg z h0 lo hi S
  | succ e ih =>
    rw [row, getD_range]; split
    · rename_i o; rw [← o]; exact heap_flat inj hg z h0 lo hi S
    have : 1 * (p + 1) ≤ 2 ^ (e + 6) * (p + 1) := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    rw [show e + 1 + 6 = e + 6 + 1 by omega, pow_succ] at lo hi
    have nd := heap_nodup inj h0 (show p < 2 * n by nlinarith)
    rw [heap, if_pos ⟨h0, by nlinarith⟩] at nd ⊢
    exact has_join _ nd S (fun U _ => ih _ (by omega) (by nlinarith) (by nlinarith) U) fun U _ => ih _ (by omega) (by nlinarith) (by nlinarith) U
omit inj hg in
/-- The whole tree: nodes 3 and 4 have height 13, node 10 has 12, and node 11 has 11. -/
def top : ℕ :=
  let five := (List.range 12).map (join z ((row z 6).getD · 0) ((row z 5).getD · 0))
  let two := (List.range 12).map (join z ((row z 7).getD · 0) (five.getD · 0))
  join z (two.getD · 0) ((row z 7).getD · 0) 11
theorem heap_top (hn : n = 22528) : Has grp z (.node 1 (heap n name 2) (heap n name 3)) univ (top z) := by
  have J p (h : 0 < p ∧ p < n) g g' (a : ∀ U, Has grp z (heap n name (2 * p)) U (g U.card))
      (b : ∀ U, Has grp z (heap n name (2 * p + 1)) U (g' U.card)) S : Has grp z (heap n name p) S (join z g g' S.card) := by
    have nd := heap_nodup inj h.1 (show p < 2 * n by omega)
    rw [heap, if_pos h] at nd ⊢
    exact has_join _ nd S (fun U _ => a U) fun U _ => b U
  have R e p := heap_row inj hg z e p
  have five := J 5 (by omega) ((row z 6).getD · 0) ((row z 5).getD · 0) (R 6 10 (by omega) (by omega) (by omega))
    (R 5 11 (by omega) (by omega) (by omega))
  have two := J 2 (by omega) ((row z 7).getD · 0) (((List.range 12).map _).getD · 0) (R 7 4 (by omega) (by omega) (by omega))
    fun U => by rw [getD_range]; exact five U
  have := J 1 (by omega) (((List.range 12).map _).getD · 0) ((row z 7).getD · 0) (fun U => by rw [getD_range]; exact two U)
    (R 7 3 (by omega) (by omega) (by omega)) univ
  rwa [heap, if_pos (by omega), card_univ, Fintype.card_fin] at this
end Heap
theorem values : 7 * 2 ^ 114 < top (2 ^ 128) % (2 ^ 128) ^ 107 % (2 ^ 128 - 1) ∧
    21 * 2 ^ 114 < top (2 ^ 128) % (2 ^ 128) ^ 110 % (2 ^ 128 - 1) := by decide +kernel

/-! ## Eleven groups of 2048 leaves -/
abbrev G := Crt.even 11 121
theorem deep (i : Fin 11) : G.n i = 10 := by revert i; decide
theorem dealt (N : ℕ) : (List.range N ×ˢ List.finRange 11).map (·.2.val) = (List.range (11 * N)).map (· % 11) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, Nat.mul_succ, List.range_add, List.map_append, ← ih, List.map_map]
    simp only [SProd.sprod, List.product, List.flatMap_append, List.map_append, Function.comp_def, Nat.mul_add_mod]; rfl
theorem groups : (order G.n 11).map (·.1.val) = (List.range 22528).map (· % 11) := by
  rw [order, List.map_map, List.filter_eq_self.2 fun p m => by rw [deep]; simpa using (List.mem_product.1 m).1]
  exact dealt (2 ^ 11)
theorem card_chal : Nat.card G.Chal = 2 ^ 121 := (Crt.exact_sets (11, 121) (by decide)).2.2.1
theorem fits_of {n : ℕ} {name : ℕ → Σ i, Idx (G.n i)} (inj : ∀ s < n, ∀ t < n, name s = name t → s = t)
    (hg : ∀ t < n, (name t).1.val = t % 11) (hn : n = 22528) (cap : ℕ) : top (2 ^ 128) % (2 ^ 128) ^ (cap + 1) % (2 ^ 128 - 1) ≤
      Nat.card {c : G.Chal // c ≠ 0 ∧ Fits G (heap n name 2, heap n name 3) cap c} + 1 := by
  obtain ⟨J, _, f, b, inj, ok, sum⟩ := heap_top (grp := (·.1)) inj hg (2 ^ 128) hn
  generalize heap n name 2 = L, heap n name 3 = R at *
  have ex j : ∃ c : G.Chal, ∀ x, x ∈ f j ↔ x.2 = G.part c x.1 := by
    have once := (ok j).1.2.1
    have (i : Fin 11) : ∃ y, (⟨i, y⟩ : Σ i, Idx (G.n i)) ∈ f j := by
      obtain ⟨x, m, rfl⟩ := (ok j).1.onto _ (mem_univ i); exact ⟨_, m⟩
    choose y hy using this
    refine ⟨fun p => y p.1.1 p.1.2, fun x => ?_⟩
    rw [show G.part (fun p => y p.1.1 p.1.2) x.1 = y x.1 from funext fun t => dif_pos trivial]
    exact ⟨fun m => eq_of_heq (Sigma.mk.inj_iff.1 (once m (hy x.1) rfl)).2, fun e => by have := hy x.1; rwa [← e] at this⟩
  choose c hc using ex
  have ci : c.Injective := fun j j' e => inj (ext fun x => by rw [hc, hc, e])
  have few : Fintype.card J < 2 ^ 128 - 1 + 1 := by
    have := Nat.card_le_card_of_injective c ci
    rw [card_chal, Nat.card_eq_fintype_card] at this; omega
  have := digits b cap few
  rw [show 2 ^ 128 - 1 + 1 = 2 ^ 128 from rfl, sum] at this
  refine this.trans (but_one ci 0 _ _ fun j m => ?_)
  have w := (ok j).2.trans (mem_filter.1 m).2
  rwa [count_congr _ fun x _ => hc j x, Tr.count, if_neg fun no => no ⟨0, G.part (c j) 0⟩ ((ok j).1.1 _ ((hc j _).2 rfl)) rfl] at w
theorem fits (cap : ℕ) : let l := order G.n 11
    top (2 ^ 128) % (2 ^ 128) ^ (cap + 1) % (2 ^ 128 - 1) ≤ Nat.card {c : G.Chal // c ≠ 0 ∧
      Fits G (heap l.length (l.getD · ⟨0, 0⟩) 2, heap l.length (l.getD · ⟨0, 0⟩) 3) cap c} + 1 := by
  intro l
  have hn : l.length = 22528 := by simpa using congrArg List.length groups
  exact fits_of (fun s hs t ht e => by
      simp only [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at e
      exact ((order_nodup _ _).getElem_inj_iff).1 e) (fun t ht => by
      have := congrArg (·[t]?) groups
      simpa [List.getD_eq_getElem _ _ ht, List.getElem?_eq_getElem ht, hn ▸ ht, l] using this) hn cap
end Vrf.Transparency.Openings
