import Vrf.Symmetric.Sets.Proof.Good
import Vrf.Vole.AesHide.Proof.Clean
/-! # The values that are drawn last seldom meet anything -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {ν κ : ℕ}

/-- A proof with the key of its coins and its hidden blocks. -/
abbrev Full (F : Sets) := Σ m : Item F, Dg × Rest (F.P m.1)
def Full.cells (x : Full F) : List (Cell F) := Sets.cells x.1 x.2.1 x.2.2
def drawAll : List (Item F) → PMF (List (Full F))
  | [] => .pure []
  | m :: l => (unif (Dg × Rest (F.P m.1))).bind fun x => (drawAll l).map (⟨m, x.1, fill m.2.1.unseen x.2⟩ :: ·)
theorem mean_hiddenAll (l : List (Item F)) (f : List (Cell F) → ℝ≥0∞) :
    mean (hiddenAll l) f = mean (drawAll l) fun xs => f (xs.flatMap Full.cells) := by
  induction l generalizing f with
  | nil => simp [hiddenAll, drawAll]
  | cons m l ih => simp only [hiddenAll, drawAll, hidden, mean_bind, mean_map, ih, List.flatMap_cons, Full.cells]
theorem drawAll_fst (l : List (Item F)) : ∀ xs ∈ (drawAll l).support, xs.map (·.1) = l := by
  induction l with
  | nil => intro xs h; simpa [drawAll] using h
  | cons m l ih =>
    intro xs h
    obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨ys, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simp [ih ys h']
/-- The keys of AES-256 in a list of calls, and the outputs of AES-128 under the key k. -/
def his (D : Log (V F)) : List Dg := D.map fun e => match cell e with | .hi k .. => k | _ => 0
def outs (D : Log (V F)) (k : Blk) : List Blk :=
  (D.filterMap fun e => match cell e with | .lo k' _ y => if k' = k then some y else none | _ => none).dedup
def heldBy (xs : List (Full F)) (k : Blk) : List Blk :=
  xs.filterMap fun x => if h : ∃ j, x.1.2.1.key j = k then some (x.1.2.1.ans x.2.2 h.choose) else none
theorem length_heldBy (xs : List (Full F)) (k : Blk) : (heldBy xs k).length = users (xs.map (·.1)) k := by
  induction xs with
  | nil => rfl
  | cons m l ih => by_cases h : ∃ j, m.1.2.1.key j = k <;> simp_all [heldBy, users]
theorem mem_heldBy {xs : List (Full F)} {x} (hx : x ∈ xs) (inj : Injective x.1.2.1.key) (j) : x.1.2.1.ans x.2.2 j ∈ heldBy xs (x.1.2.1.key j) :=
  List.mem_filterMap.2 ⟨x, hx, by rw [dif_pos ⟨j, rfl⟩, inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', x.1.2.1.key j' = x.1.2.1.key j))]⟩

variable (D : Log (V F)) (H : List Dg)
def Own (x : Full F) : Prop := Injective (x.1.2.1.coin x.2.2) ∧ x.2.1 ∉ his D ++ H ∧ ∀ j, x.2.2.at j ∉ outs D (x.1.2.1.key (.inr j))
def Past (m : Item F) (x : Full F) : Prop := ∀ p j, m.2.1.key (.inl p) = x.1.2.1.key (.inr j) → m.2.1.node p ≠ x.2.2.at j
def Ahead (x x' : Full F) : Prop := x.2.1 ≠ x'.2.1 ∧ ∀ j j', x.1.2.1.key (.inr j) = x'.1.2.1.key j' → x.2.2.at j ≠ x'.1.2.1.ans x'.2.2 j'
def Clean (pre : List (Item F)) (xs : List (Full F)) : Prop :=
  (∀ x ∈ xs, Own D H x ∧ ∀ m ∈ pre, Past m x) ∧ xs.Pairwise fun x x' => Ahead x x' ∧ Past x.1 x'
/-- The calls under the keys of the hidden leaves and labels of a proof. -/
def load (m : Item F) : ℕ := ∑ j, (outs D (m.2.1.key (.inr j))).length
theorem users_cons (m : Item F) (l k) : users (m :: l) k = users l k + if ∃ j, m.2.1.key j = k then 1 else 0 := by
  simp [users, List.countP_cons]
theorem head_le (hk : ∀ a, keys (F.P a) ≤ κ) (m : Item F) (pre : List (Item F)) (xs : List (Full F)) {n : ℕ} (len : xs.length ≤ n)
    (inj : ∀ m ∈ pre, Injective m.2.1.key) (inj' : ∀ x ∈ xs, Injective x.1.2.1.key) (few : ∀ k, users pre k + users (xs.map (·.1)) k ≤ ν) :
    mean (unif (Dg × Rest (F.P m.1))) (fun y => let x : Full F := ⟨m, y.1, fill m.2.1.unseen y.2⟩
      ind (¬ (Own D H x ∧ (∀ m ∈ pre, Past m x) ∧ ∀ x' ∈ xs, Ahead x x'))) ≤
      m.2.1.clash + (D.length + H.length + n : ℕ) / 2 ^ 256 + (load D m + κ * ν : ℕ) / 2 ^ 128 := by
  let T (j) := outs D (m.2.1.key (.inr j)) ++ heldAt pre (m.2.1.key (.inr j)) (fun m => m.2.1.ans 0) ++ heldBy xs (m.2.1.key (.inr j))
  have a : mean (unif (Dg × Rest (F.P m.1))) (fun y => ind (¬ Injective (m.2.1.coin (fill m.2.1.unseen y.2)))) = m.2.1.clash := by
    rw [mean_unif_prod]; exact mean_const _ m.2.1.clash
  have b : mean (unif (Dg × Rest (F.P m.1))) (fun y => ind (y.1 ∈ his D ++ H ++ xs.map (·.2.1))) ≤ (D.length + H.length + n : ℕ) / 2 ^ 256 := by
    refine (mean_mem_le _ Prod.fst (mean_shift_group _ (fun t => (Equiv.addRight t).prodCongr (.refl _)) fun _ _ => rfl) _).trans ?_
    rw [card_Dg, mul_one_div, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 (by simp [his]; omega)) _
  have c : mean (unif (Dg × Rest (F.P m.1))) (fun y => ind (∃ j, (fill m.2.1.unseen y.2).at j ∈ T j)) ≤ (load D m + κ * ν : ℕ) / 2 ^ 128 := by
    rw [mean_unif_prod]
    refine mean_le _ fun _ _ => ?_
    calc _ ≤ mean (unif (Rest (F.P m.1))) fun r => ∑ j, ind ((fill m.2.1.unseen r).at j ∈ T j) :=
          mean_mono _ fun a _ => (ind_mono fun ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans (ind_exists_mem_le univ _)
      _ ≤ ∑ j, ((T j).length : ℝ≥0∞) * (1 / 2 ^ 128) := by
          rw [mean_sum]; exact sum_le_sum fun j _ => mean_mem_le _ _ (fill_block m.2.1.unseen j) _
      _ ≤ _ := by
          rw [← sum_mul, mul_one_div, ← Nat.cast_sum]
          refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
          have : card (Block (F.P m.1) ⊕ (F.P m.1).G.E × Fin 2) ≤ κ :=
            (Fintype.card_le_of_injective (Sum.inr : _ → Slot _) Sum.inr_injective).trans (card_Slot.trans_le (hk m.1))
          calc _ ≤ ∑ j, ((outs D (m.2.1.key (.inr j))).length + ν) := sum_le_sum fun j _ => by
                simp only [T, List.length_append, length_heldAt, length_heldBy, add_assoc]; exact Nat.add_le_add_left (few _) _
            _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  refine le_trans ?_ (add_le_add (add_le_add a.le b) c)
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun y _ => (ind_mono fun h => ?_).trans ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl))
  by_contra n
  simp only [not_or, not_not, not_exists, T, List.mem_append] at n
  obtain ⟨⟨n1, n2, n3⟩, n4⟩ := n
  refine h ⟨⟨n1, by simpa using n2, fun j => (n4 j).1.1⟩, fun m' hm p j k e => (n4 j).1.2 ?_, fun x' hx => ⟨fun e => n3 ?_, fun j j' k e => (n4 j).2 ?_⟩⟩
  · exact e ▸ k ▸ mem_heldAt hm (inj _ hm) (.inl p) fun m => m.2.1.ans 0
  · exact List.mem_map.2 ⟨x', hx, e.symm⟩
  · exact e ▸ k ▸ mem_heldBy hx (inj' _ hx) j'
theorem clean_le (hk : ∀ a, keys (F.P a) ≤ κ) {n : ℕ} : ∀ (l pre : List (Item F)), l.length ≤ n → (∀ m ∈ pre, Injective m.2.1.key) → (∀ m ∈ l, Injective m.2.1.key) →
    (∀ k, users pre k + users l k ≤ ν) → mean (drawAll l) (fun xs => ind (¬ Clean D H pre xs)) ≤
      (l.map fun m => m.2.1.clash + (D.length + H.length + n : ℕ) / 2 ^ 256 + (load D m + κ * ν : ℕ) / 2 ^ 128).sum
  | [], pre, _, _, _, _ => by simp [drawAll, Clean]
  | m :: l, pre, len, inj, inj', few => by
    have t := clean_le hk l (m :: pre) (n := n) (Nat.le_of_succ_le len) (List.forall_mem_cons.2 ⟨inj' m (by simp), inj⟩)
      (fun m hm => inj' m (by simp [hm])) fun k => by have := few k; simp only [users_cons] at this ⊢; omega
    simp only [drawAll, mean_bind, mean_map, List.map_cons, List.sum_cons]
    rw [mean_comm]
    refine le_trans (mean_mono _ fun xs hx => ?_) ((mean_add ..).le.trans (add_le_add (mean_const _ _).le t))
    have e := drawAll_fst l xs hx
    refine le_trans ?_ (add_le_add (head_le D H hk m pre xs (ν := ν) (n := n) (by rw [← List.length_map (·.1), e]; exact Nat.le_of_succ_le len) inj
      (fun x h => inj' _ (List.mem_cons_of_mem _ (e ▸ List.mem_map_of_mem h)))
      fun k => by have := few k; rw [users_cons] at this; rw [e]; omega) le_rfl)
    rw [← mean_add_const]
    refine mean_mono _ fun y _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)
    by_contra c
    obtain ⟨⟨a, b, c⟩, d, f⟩ := not_not.1 (not_or.1 c).1, not_not.1 (not_or.1 c).2
    exact h ⟨List.forall_mem_cons.2 ⟨⟨a, b⟩, fun x hx => ⟨(d x hx).1, fun m hm => (d x hx).2 m (List.mem_cons_of_mem _ hm)⟩⟩,
      List.pairwise_cons.2 ⟨fun x hx => ⟨c x hx, (d x hx).2 m (by simp)⟩, f⟩⟩
theorem load_le {l : List (Item F)} (inj : ∀ m ∈ l, Injective m.2.1.key) (few : ∀ k, users l k ≤ ν) :
    (l.map (load D)).sum ≤ ν * D.length := by
  induction D with
  | nil => simp [show load ([] : Log (V F)) = fun _ => 0 from funext fun _ => by simp [load, outs]]
  | cons e D ih =>
    obtain ⟨k, hk⟩ : ∃ k, ∀ k', (outs (e :: D) k').length ≤ (outs D k').length + if k' = k then 1 else 0 := by
      simp only [outs, List.filterMap_cons]
      cases cell e with
      | lo k x y => exact ⟨k, fun k' => by
          by_cases h : k = k'
          · simp only [h, if_true, List.dedup_cons]; split <;> simp
          · simp [h]⟩
      | _ => exact ⟨0, fun _ => Nat.le_add_right ..⟩
    have : (l.map (load (e :: D))).sum ≤ (l.map (load D)).sum + users l k := by
      clear ih few
      induction l with
      | nil => simp
      | cons m l ih =>
        have := ih fun m hm => inj m (by simp [hm])
        have : load (e :: D) m ≤ load D m + if ∃ j, m.2.1.key j = k then 1 else 0 := by
          refine (sum_le_sum fun j _ => hk _).trans ?_
          rw [sum_add_distrib, ← count_key (inj m (by simp)), Fintype.sum_sum_type fun j => if m.2.1.key j = k then 1 else 0]
          exact Nat.add_le_add_left (Nat.le_add_left ..) _
        simp only [List.map_cons, List.sum_cons, users_cons]; omega
    have := few k
    rw [List.length_cons, mul_add]; omega
end Vrf.Symmetric.Sets
