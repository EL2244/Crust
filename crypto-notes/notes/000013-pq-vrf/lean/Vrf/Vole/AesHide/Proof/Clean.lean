import Vrf.Vole.AesHide.Proof.Miss
/-! # The values that are drawn last seldom meet anything -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {σ : Type} {ν : ℕ}

theorem num_inj {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : num a = num b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < 128
  · have := congrFun h ⟨i, c⟩
    simp only [num] at this
    cases e : a.testBit i <;> cases e' : b.testBit i <;> simp_all
  · have l : 2 ^ 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le l), Nat.testBit_lt_two_pow (hb.trans_le l)]
theorem caddr_inj (ok : P.Ok) : Injective fun j => num (caddr P j) := fun j j' h => by
  have lt (j) : caddr P j < 2 ^ 128 := by
    rcases j with i | m
    · have := i.2; have := ok.trees; simp only [caddr]; omega
    · have := mno_lt m; have := ok.masks; simp only [caddr]; omega
  have e := num_inj (lt j) (lt j') h
  have := ok.trees
  rcases j with i | m <;> rcases j' with i' | m' <;> simp only [caddr] at e
  · exact congrArg _ (Fin.ext e)
  · have := i.2; omega
  · have := i'.2; omega
  · exact congrArg _ (mno_inj (by omega))

/-- A proof with the key of its coins and its hidden blocks. -/
abbrev Full (P : Params) := Made P × Dg × Rest P
def Full.cells (x : Full P) : List (Cell P) := x.1.cells x.2.1 x.2.2
def drawAll : List (Made P) → PMF (List (Full P))
  | [] => .pure []
  | m :: l => (unif (Dg × Rest P)).bind fun x => (drawAll l).map ((m, x.1, fill m.unseen x.2) :: ·)
theorem mean_hiddenAll (l : List (Made P)) (f : List (Cell P) → ℝ≥0∞) :
    mean (hiddenAll l) f = mean (drawAll l) fun xs => f (xs.flatMap Full.cells) := by
  induction l generalizing f with
  | nil => simp [hiddenAll, drawAll]
  | cons m l ih => simp only [hiddenAll, drawAll, Made.hidden, mean_bind, mean_map, ih, List.flatMap_cons, Full.cells]
theorem drawAll_fst (l : List (Made P)) : ∀ xs ∈ (drawAll l).support, xs.map (·.1) = l := by
  induction l with
  | nil => intro xs h; simpa [drawAll] using h
  | cons m l ih =>
    intro xs h
    obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨ys, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simp [ih ys h']
/-- The keys of AES-256 in a list of calls, and the outputs of AES-128 under the key k. -/
def his (D : Log (V P)) : List Dg := D.map fun e => match cell e with | .hi k .. => k | _ => 0
def outs (D : Log (V P)) (k : Blk) : List Blk :=
  (D.filterMap fun e => match cell e with | .lo k' _ y => if k' = k then some y else none | _ => none).dedup
def heldBy (xs : List (Full P)) (k : Blk) : List Blk :=
  xs.filterMap fun x => if h : ∃ j, x.1.key j = k then some (x.1.ans x.2.2 h.choose) else none
theorem length_heldBy (xs : List (Full P)) (k : Blk) : (heldBy xs k).length = users (xs.map (·.1)) k := by
  induction xs with
  | nil => rfl
  | cons m l ih => by_cases h : ∃ j, m.1.key j = k <;> simp_all [heldBy, users]
theorem mem_heldBy {xs : List (Full P)} {x} (hx : x ∈ xs) (inj : Injective x.1.key) (j) : x.1.ans x.2.2 j ∈ heldBy xs (x.1.key j) :=
  List.mem_filterMap.2 ⟨x, hx, by rw [dif_pos ⟨j, rfl⟩, inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', x.1.key j' = x.1.key j))]⟩
theorem ans_inr (m : Made P) (r : Rest P) (j) : m.ans r (.inr j) = r.at j := by cases j <;> rfl

variable (D : Log (V P)) (H : List Dg)
def Own (x : Full P) : Prop := Injective (x.1.coin x.2.2) ∧ x.2.1 ∉ his D ++ H ∧ ∀ j, x.2.2.at j ∉ outs D (x.1.key (.inr j))
def Past (m : Made P) (x : Full P) : Prop := ∀ p j, m.key (.inl p) = x.1.key (.inr j) → m.node p ≠ x.2.2.at j
def Ahead (x x' : Full P) : Prop := x.2.1 ≠ x'.2.1 ∧ ∀ j j', x.1.key (.inr j) = x'.1.key j' → x.2.2.at j ≠ x'.1.ans x'.2.2 j'
def Clean (pre : List (Made P)) (xs : List (Full P)) : Prop :=
  (∀ x ∈ xs, Own D H x ∧ ∀ m ∈ pre, Past m x) ∧ xs.Pairwise fun x x' => Ahead x x' ∧ Past x.1 x'
/-- The calls under the keys of the hidden leaves and labels of a proof. -/
def load (m : Made P) : ℕ := ∑ j, (outs D (m.key (.inr j))).length
theorem users_cons (m : Made P) (l k) : users (m :: l) k = users l k + if ∃ j, m.key j = k then 1 else 0 := by
  simp [users, List.countP_cons]
theorem head_le (m : Made P) (pre : List (Made P)) (xs : List (Full P)) {n : ℕ} (len : xs.length ≤ n)
    (inj : ∀ m ∈ pre, Injective m.key) (inj' : ∀ x ∈ xs, Injective x.1.key) (few : ∀ k, users pre k + users (xs.map (·.1)) k ≤ ν) :
    mean (unif (Dg × Rest P)) (fun y => let x : Full P := (m, y.1, fill m.unseen y.2)
      ind (¬ (Own D H x ∧ (∀ m ∈ pre, Past m x) ∧ ∀ x' ∈ xs, Ahead x x'))) ≤
      m.clash + (D.length + H.length + n : ℕ) / 2 ^ 256 + (load D m + keys P * ν : ℕ) / 2 ^ 128 := by
  let T (j) := outs D (m.key (.inr j)) ++ heldAt pre (m.key (.inr j)) (fun m => m.ans 0) ++ heldBy xs (m.key (.inr j))
  have a : mean (unif (Dg × Rest P)) (fun y => ind (¬ Injective (m.coin (fill m.unseen y.2)))) = m.clash := by
    rw [mean_unif_prod]; exact mean_const _ m.clash
  have b : mean (unif (Dg × Rest P)) (fun y => ind (y.1 ∈ his D ++ H ++ xs.map (·.2.1))) ≤ (D.length + H.length + n : ℕ) / 2 ^ 256 := by
    refine (mean_mem_le _ Prod.fst (mean_shift_group _ (fun t => (Equiv.addRight t).prodCongr (.refl _)) fun _ _ => rfl) _).trans ?_
    rw [card_Dg, mul_one_div, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 (by simp [his]; omega)) _
  have c : mean (unif (Dg × Rest P)) (fun y => ind (∃ j, (fill m.unseen y.2).at j ∈ T j)) ≤ (load D m + keys P * ν : ℕ) / 2 ^ 128 := by
    rw [mean_unif_prod]
    refine mean_le _ fun _ _ => ?_
    calc _ ≤ mean (unif (Rest P)) fun r => ∑ j, ind ((fill m.unseen r).at j ∈ T j) :=
          mean_mono _ fun a _ => (ind_mono fun ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans (ind_exists_mem_le univ _)
      _ ≤ ∑ j, ((T j).length : ℝ≥0∞) * (1 / 2 ^ 128) := by
          rw [mean_sum]; exact sum_le_sum fun j _ => mean_mem_le _ _ (fill_block m.unseen j) _
      _ ≤ _ := by
          rw [← sum_mul, mul_one_div, ← Nat.cast_sum]
          refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
          have : card (Block P ⊕ P.G.E × Fin 2) ≤ keys P :=
            card_Slot (P := P) ▸ Fintype.card_le_of_injective (Sum.inr : _ → Slot P) Sum.inr_injective
          calc _ ≤ ∑ j, ((outs D (m.key (.inr j))).length + ν) := sum_le_sum fun j _ => by
                simp only [T, List.length_append, length_heldAt, length_heldBy, add_assoc]; exact Nat.add_le_add_left (few _) _
            _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  refine le_trans ?_ (add_le_add (add_le_add a.le b) c)
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun y _ => (ind_mono fun h => ?_).trans ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl))
  by_contra n
  simp only [not_or, not_not, not_exists, T, List.mem_append] at n
  obtain ⟨⟨n1, n2, n3⟩, n4⟩ := n
  refine h ⟨⟨n1, by simpa using n2, fun j => (n4 j).1.1⟩, fun m' hm p j k e => (n4 j).1.2 ?_, fun x' hx => ⟨fun e => n3 ?_, fun j j' k e => (n4 j).2 ?_⟩⟩
  · exact e ▸ k ▸ mem_heldAt hm (inj _ hm) (.inl p) fun m => m.ans 0
  · exact List.mem_map.2 ⟨x', hx, e.symm⟩
  · exact e ▸ k ▸ mem_heldBy hx (inj' _ hx) j'
theorem clean_le {n : ℕ} : ∀ (l pre : List (Made P)), l.length ≤ n → (∀ m ∈ pre, Injective m.key) → (∀ m ∈ l, Injective m.key) →
    (∀ k, users pre k + users l k ≤ ν) → mean (drawAll l) (fun xs => ind (¬ Clean D H pre xs)) ≤
      (l.map fun m => m.clash + (D.length + H.length + n : ℕ) / 2 ^ 256 + (load D m + keys P * ν : ℕ) / 2 ^ 128).sum
  | [], pre, _, _, _, _ => by simp [drawAll, Clean]
  | m :: l, pre, len, inj, inj', few => by
    have t := clean_le l (m :: pre) (n := n) (Nat.le_of_succ_le len) (List.forall_mem_cons.2 ⟨inj' m (by simp), inj⟩)
      (fun m hm => inj' m (by simp [hm])) fun k => by have := few k; simp only [users_cons] at this ⊢; omega
    simp only [drawAll, mean_bind, mean_map, List.map_cons, List.sum_cons]
    rw [mean_comm]
    refine le_trans (mean_mono _ fun xs hx => ?_) ((mean_add ..).le.trans (add_le_add (mean_const _ _).le t))
    have e := drawAll_fst l xs hx
    refine le_trans ?_ (add_le_add (head_le D H m pre xs (ν := ν) (n := n) (by rw [← List.length_map (·.1), e]; exact Nat.le_of_succ_le len) inj
      (fun x h => inj' _ (List.mem_cons_of_mem _ (e ▸ List.mem_map_of_mem h)))
      fun k => by have := few k; rw [users_cons] at this; rw [e]; omega) le_rfl)
    rw [← mean_add_const]
    refine mean_mono _ fun y _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)
    by_contra c
    obtain ⟨⟨a, b, c⟩, d, f⟩ := not_not.1 (not_or.1 c).1, not_not.1 (not_or.1 c).2
    exact h ⟨List.forall_mem_cons.2 ⟨⟨a, b⟩, fun x hx => ⟨(d x hx).1, fun m hm => (d x hx).2 m (List.mem_cons_of_mem _ hm)⟩⟩,
      List.pairwise_cons.2 ⟨fun x hx => ⟨c x hx, (d x hx).2 m (by simp)⟩, f⟩⟩
theorem load_le {l : List (Made P)} (inj : ∀ m ∈ l, Injective m.key) (few : ∀ k, users l k ≤ ν) :
    (l.map (load D)).sum ≤ ν * D.length := by
  induction D with
  | nil => simp [show load ([] : Log (V P)) = fun _ => 0 from funext fun _ => by simp [load, outs]]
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
        have : load (e :: D) m ≤ load D m + if ∃ j, m.key j = k then 1 else 0 := by
          refine (sum_le_sum fun j _ => hk _).trans ?_
          rw [sum_add_distrib, ← count_key (inj m (by simp)), Fintype.sum_sum_type fun j => if m.key j = k then 1 else 0]
          exact Nat.add_le_add_left (Nat.le_add_left ..) _
        simp only [List.map_cons, List.sum_cons, users_cons]; omega
    have := few k
    rw [List.length_cons, mul_add]; omega
end Vrf.Vole.Cipher
