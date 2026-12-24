import Vrf.Transparency.Proof.AsconCall
/-! # The Ascon circuits are right, and have the stated shapes -/
noncomputable section
namespace Vrf.Transparency.Nets
open Vrf.Ascon (State)
open Vrf.Math F320 Wire Function Finset
variable {long : Bool} {I T : Type}
attribute [local irreducible] gates value times known E lanes level

theorem key_low {lv : T → ℕ} {d : ℕ} {s : State (Wire I T)} (h : Low lv d s) (n : ℕ) (i : Fin n) :
    (first n s i).depth 0 lv ≤ d := h _ _
theorem ev_first {x : I → ZMod 2} {v : T → ZMod 2} {s : State (Wire I T)} {a : F320} (h : ev x v s = lanes a) (n : ℕ) (i : Fin n) :
    (first n s i).eval x v = first n (lanes a) i := congrFun (congrFun h _) _
theorem ev_plus {x : I → ZMod 2} {v : T → ZMod 2} {s t : State (Wire I T)} {a b : F320} (h : ev x v s = lanes a)
    (h' : ev x v t = lanes b) : ev x v (s + t) = lanes (a + b) := by rw [ev_add, h, h', map_add]
theorem lanes_zero {a b : F320} : uncurry (lanes (a + b)) = 0 ↔ a = b := by
  rw [← CharTwo.add_eq_zero (a := a), ← lanes.map_eq_zero_iff (x := a + b)]
  exact ⟨fun h => funext₂ fun i j => congrFun h (i, j), fun h => by rw [h]; rfl⟩
theorem counts {f : ℕ → ℕ} {l : List ℕ} (h : ∀ n < 40, f n = (0 :: l).getD n 0) (z : ∀ n, 40 ≤ n → f n = 0) (hl : l.length < 40)
    (n : ℕ) : f n = (0 :: l).getD n 0 :=
  (lt_or_ge n 40).elim (h n) fun g => by rw [z n g, List.getD_eq_default _ _ (by simp; omega)]
/-- The field elements that a string of bits spells. -/
def read {n : ℕ} (x : Fin n × Bit → ZMod 2) (a : Fin n) : F320 := lanes.symm fun i j => x (a, i, j)
@[simp] theorem read_spell {n : ℕ} (z : Fin n → F320) : read (spell z) = z := funext fun a => lanes.symm_apply_apply (z a)

/-! ## Rotation -/
theorem rotation_layered (p) : (rotation long p).Layered 0 (rotationLevel long) := fun ⟨c, τ⟩ => by
  have h0 := low_value (lv := rotationLevel long) (ι := (0, ·)) (d := 0) (fun i => (depth_input 0 _ (Sum.inr (false, i))).le)
    (Low.input (d := 0) fun i j => Sum.inl ((0 : Fin 2), i, j)) fun _ => rfl
  fin_cases c
  · exact gates_depth (lv := rotationLevel long) (d := 0) (d' := 0) (fun _ => le_rfl) (.input _) (fun _ => rfl) τ
  · exact gates_depth (d := 0) (fun _ => le_rfl) ((h0.times _).add (.known _)) (fun _ => rfl) τ
theorem rotation_computes (p) : (rotation long p).Computes fun x => uncurry (lanes
    (E (fun i => x (.inr (true, i))) (p.1 * E (fun i => x (.inr (false, i))) (read (x ∘ .inl) 0) + p.2) + read (x ∘ .inl) 1)) := by
  intro x v s o
  have z (a) : ev x v (fun i j => input (.inl (a, i, j))) = lanes (read (x ∘ .inl) a) := (lanes.apply_symm_apply _).symm
  have h0 := ev_value (fun τ => s (0, τ)) (fun _ => rfl) (z 0)
  have h1 := ev_value (fun τ => s (1, τ)) (fun _ => rfl) (ev_plus (ev_times x v _ _ h0) (ev_known x v _))
  exact congrFun (congrFun (ev_plus h1 (z 1)) o.1) o.2
theorem rotation_accepts (p) (k : Bool → _) (yo ye) : (Net.circuit _ _ rotation_layered p).Accepts (uncurry k) (spell ![yo, ye]) ↔
    ye = E (long := long) (k true) (p.1 * E (k false) yo + p.2) := by
  rw [Net.accepts_iff _ _ (rotation_computes p), lanes_zero, eq_comm]; simp
theorem rotation_shape (p) : (Net.circuit _ _ (rotation_layered (long := long)) p).Shape (.replicate 24 320) :=
  Net.shape _ _ (by decide) fun n => (card_calls _ n).trans (counts (f := fun n => ∑ c : Fin 2, count long (![(0, 0), (0, 12)] c) n)
    (by cases long <;> decide +kernel)
    (fun n g => sum_eq_zero fun c _ => count_zero (by fin_cases c <;> simp <;> omega)) (by decide) n)
theorem rotation_ok : Rotation := fun _ => ⟨rotation_layered, rotation_accepts, fun _ _ _ _ => rotation_accepts _ _ _ _, fun p =>
  ⟨rotation_shape p, (rotation_shape p).total.trans (by decide), ((rotation_shape p).messages 18).trans (by decide +kernel)⟩⟩

/-! ## Anchor check -/
theorem anchor_layered (p) : (anchor long p).Layered 0 (anchorLevel long) := fun ⟨c, τ⟩ => by
  have z (a : Fin 6) (d) := Low.input (lv := anchorLevel long) (d := d) fun i j => (Sum.inl (a, i, j) : _ ⊕ Unit × KeyBit long)
  have h0 := low_value (ι := (0, ·)) (d := 0) (fun i => (depth_input 0 _ (Sum.inr ((), i))).le) (z 3 0) fun _ => rfl
  have h2 := low_value (ι := (2, ·)) (key_low h0 _) (z 5 0) fun _ => rfl
  fin_cases c
  · exact gates_depth (d := 0) (fun _ => le_rfl) (z 3 0) (fun _ => rfl) τ
  · exact gates_depth (key_low h0 _) (z 4 0) (fun _ => rfl) τ
  · exact gates_depth (key_low h0 _) (z 5 0) (fun _ => rfl) τ
  · exact gates_depth (d := 0) (fun _ => le_rfl) (((h2.add (z 2 _)).times _).add (.known _)) (fun _ => rfl) τ
theorem anchor_computes (p) : (anchor long p).Computes fun x o =>
    let z := read (x ∘ .inl); let k := fun i => x (.inr ((), i)); let r := (cipher long).r k (z 3)
    uncurry (lanes (![E r (z 4) + z 1, E k (p.1 * (E r (z 5) + z 2) + p.2) + z 0] o.1)) o.2 := by
  intro x v s ⟨c, o⟩
  have z (a) : ev x v (fun i j => input (.inl (a, i, j))) = lanes (read (x ∘ .inl) a) := (lanes.apply_symm_apply _).symm
  have h0 := ev_value (fun τ => s (0, τ)) (fun _ => rfl) (z 3)
  have h1 := ev_value (fun τ => s (1, τ)) (ev_first h0 _) (z 4)
  have h2 := ev_value (fun τ => s (2, τ)) (ev_first h0 _) (z 5)
  have h3 := ev_value (fun τ => s (3, τ)) (fun _ => rfl) (ev_plus (ev_times x v _ _ (ev_plus h2 (z 2))) (ev_known x v _))
  fin_cases c
  · exact congrFun (congrFun (ev_plus h1 (z 1)) o.1) o.2
  · exact congrFun (congrFun (ev_plus h3 (z 0)) o.1) o.2
theorem anchor_accepts {S : Type} (p : Alternating.Pub S F320) (k) (a : Anchored.AnchorRow F320) :
    (Net.circuit _ _ anchor_layered (p.α, p.β)).Accepts (k ·.2) (spell ![a.y, a.t, a.c, a.h₀, a.h₁, a.h₂]) ↔
      (cipher long).anchorOk p k a := by
  rw [Net.accepts_iff _ _ (anchor_computes _), Anchored.Cipher.anchorOk, add_comm a.c, ← lanes_zero, ← lanes_zero (b := a.y),
    funext_iff, Prod.forall, Fin.forall_fin_two, funext_iff, funext_iff]
  simp only [Sum.elim_comp_inl, read_spell]
  rfl
theorem anchor_shape (p) : (Net.circuit _ _ (anchor_layered (long := long)) p).Shape ((if long then 544 else 576) ::
    .replicate 11 320 ++ (if long then 416 else 384) :: .replicate 11 640 ++ .replicate 12 320) :=
  Net.shape _ _ (by cases long <;> decide) fun n => (card_calls _ n).trans (counts
    (f := fun n => ∑ c : Fin 4, count long (![(0, 0), (12, 0), (12, 0), (0, 24)] c) n) (by cases long <;> decide +kernel)
    (fun n g => sum_eq_zero fun c _ => count_zero (by fin_cases c <;> simp <;> omega)) (by simp) n)
theorem anchor_ok : Anchor := fun long => ⟨anchor_layered, fun _ => anchor_accepts, fun p => ⟨anchor_shape p,
  (anchor_shape p).total.trans (by cases long <;> decide), ((anchor_shape p).messages 18).trans (by cases long <;> decide +kernel)⟩⟩

/-! ## Carry check -/
theorem carry_layered (γ) : (carry long γ).Layered 0 (carryLevel long) := fun τ => by
  have z (a : Fin 12) (d) := Low.input (lv := carryLevel long) (d := d) fun i j => (.inl (.inl (a, i, j)) : CarryIn long)
  have k (a : Bool) (i) : (input (.inr (a, i)) : Wire (CarryIn long) _).depth 0 (carryLevel long) ≤ 0 := le_rfl
  have o (i) : ((0 : KeyBit long → Wire (CarryIn long) _) i).depth 0 (carryLevel long) ≤ 0 := le_rfl
  have h0 := low_value (ι := fun τ => .inl (0, τ)) (k false) (z 5 0) fun _ => rfl
  have h2 := low_value (ι := fun τ => .inl (2, τ)) (key_low h0 _) (z 7 0) fun _ => rfl
  have h3 := low_value (ι := fun τ => .inl (3, τ)) (key_low h0 _) (z 8 0) fun _ => rfl
  have h4 := low_value (ι := fun τ => .inl (4, τ)) (key_low h0 _) (z 9 0) fun _ => rfl
  have u := ((h2.add (z 2 _)).times (γ 1)).add (.known (γ 3))
  have d := h3.add (z 3 _)
  have sw : Low (carryLevel long) 25 fun i j => (.and (.inr (.inl (i, j))) : Wire (CarryIn long) _) := fun _ _ => le_rfl
  have i5 := (((h4.times (γ 0)).add u).mono (by decide)).add (((d.mono (by decide)).add sw).times (γ 2))
  have i6 := (((z 0 _).times (γ 0)).add u).add (d.times (γ 2))
  have h5 := low_value (ι := fun τ => .inl (5, τ)) o i5 fun _ => rfl
  have h6 := low_value (ι := fun τ => .inl (6, τ)) o i6 fun _ => rfl
  rcases τ with ⟨c, τ⟩ | b | i | i
  · fin_cases c
    · exact gates_depth (k false) (z 5 0) (fun _ => rfl) τ
    · exact gates_depth (key_low h0 _) (z 6 0) (fun _ => rfl) τ
    · exact gates_depth (key_low h0 _) (z 7 0) (fun _ => rfl) τ
    · exact gates_depth (key_low h0 _) (z 8 0) (fun _ => rfl) τ
    · exact gates_depth (key_low h0 _) (z 9 0) (fun _ => rfl) τ
    · exact gates_depth o i5 (fun _ => rfl) τ
    · exact gates_depth o i6 (fun _ => rfl) τ
    · exact gates_depth (k true) (z 10 0) (fun _ => rfl) τ
    · exact gates_depth (k true) (z 11 0) (fun _ => rfl) τ
  · exact ⟨Nat.succ_pos _, Nat.lt_succ_of_le (d.add (z 4 _) b.1 b.2)⟩
  · exact ⟨Nat.succ_pos _, Nat.lt_succ_of_le (key_low h5 _ i)⟩
  · exact ⟨Nat.succ_pos _, Nat.lt_succ_of_le (key_low h6 _ i)⟩
theorem E_zero (a : F320) : E (0 : KeyBit long → ZMod 2) a = (cipher long).P a := by
  have w : ∀ n, word (0 : KeyBit long → ZMod 2) n = 0 := fun n => funext fun j => by simp [word]
  have i : keyIn (0 : KeyBit long → ZMod 2) = 0 := by ext i j; cases long <;> fin_cases i <;> simp [keyIn, w]
  have o : Ascon.lin (keyOut (0 : KeyBit long → ZMod 2)) = 0 := by
    ext i j; fin_cases i <;> simp [keyOut, w, Ascon.lin, Ascon.spread]
  exact lanes.injective (by rw [lanes_E, i, o, add_zero, add_zero]; exact (lanes.apply_symm_apply _).symm)
theorem carry_computes (γ) : (carry long γ).Computes fun x =>
    let z := read fun b => x (.inl (.inl b)); let k := fun a i => x (.inr (a, i)); let r := (cipher long).r (k false) (z 5)
    let f := fun a => x (.inl (.inr (.inr a))); let u := E r (z 7) + z 2; let d := E r (z 8) + z 3
    Sum.elim (uncurry (lanes (E r (z 6) + z 1))) (f 0 • (cipher long).G γ (E r (z 9), u, d + f 2 • (d + z 4)) +
      f 1 • (cipher long).G γ (z 0, u, d) + ((cipher long).short (E (k true) (z 10) + E (k true) (z 11)) +
        fun i => x (.inl (.inr (.inl i))))) := by
  intro x v s o
  have z (a) : ev x v (fun i j => input (.inl (.inl (a, i, j)))) = lanes (read (fun b => x (.inl (.inl b))) a) :=
    (lanes.apply_symm_apply _).symm
  have h0 := ev_value (fun τ => s (.inl (0, τ))) (fun _ => rfl) (z 5)
  have h1 := ev_value (fun τ => s (.inl (1, τ))) (ev_first h0 _) (z 6)
  have h2 := ev_value (fun τ => s (.inl (2, τ))) (ev_first h0 _) (z 7)
  have h3 := ev_value (fun τ => s (.inl (3, τ))) (ev_first h0 _) (z 8)
  have h4 := ev_value (fun τ => s (.inl (4, τ))) (ev_first h0 _) (z 9)
  have h7 := ev_value (fun τ => s (.inl (7, τ))) (fun _ => rfl) (z 10)
  have h8 := ev_value (fun τ => s (.inl (8, τ))) (fun _ => rfl) (z 11)
  have u := ev_plus (ev_times x v (γ 1) _ (ev_plus h2 (z 2))) (ev_known x v (γ 3))
  have d := ev_plus h3 (z 3)
  have sw : ev x v (fun i j => .and (.inr (.inl (i, j)))) = _ := ((funext₂ fun i j => s (.inr (.inl (i, j)))).trans
    (congrArg (x (.inl (.inr (.inr 2))) • ·) (ev_plus d (z 4)))).trans (map_smul lanes _ _).symm
  have h5 := ev_value (fun τ => s (.inl (5, τ))) (k' := 0) (fun _ => rfl)
    (ev_plus (ev_plus (ev_times x v (γ 0) _ h4) u) (ev_times x v (γ 2) _ (ev_plus d sw)))
  have h6 := ev_value (fun τ => s (.inl (6, τ))) (k' := 0) (fun _ => rfl)
    (ev_plus (ev_plus (ev_times x v (γ 0) _ (z 0)) u) (ev_times x v (γ 2) _ d))
  rw [E_zero, ← add_assoc (γ 0 * _), add_right_comm _ (γ 3)] at h5 h6
  rcases o with o | i
  · exact congrFun (congrFun (ev_plus h1 (z 1)) o.1) o.2
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ((s (.inr (.inr (.inl i)))).trans (congrArg _ (ev_first h5 _ i)))
      ((s (.inr (.inr (.inr i)))).trans (congrArg _ (ev_first h6 _ i)))) (congrArg (· + _) (ev_first (ev_plus h7 h8) _ i))
theorem carry_accepts (γ) (k : Bool → _) (a) : (Net.circuit _ _ carry_layered γ).Accepts (uncurry k) (carryRow a) ↔
    (cipher long).carryOk γ (k false) (k true) a := by
  rw [Net.accepts_iff _ _ (carry_computes _), Anchored.Cipher.carryOk, ← lanes_zero, funext_iff, Sum.forall, ← funext_iff,
    ← funext_iff]
  have : (fun b => Sum.elim (carryRow a) (uncurry k) (.inl (.inl b))) = spell _ := rfl
  simp only [this, read_spell]
  refine and_congr Iff.rfl ?_
  simp only [Sum.elim_inl, Sum.elim_inr, carryRow, Anchored.Cipher.given, Anchored.Cipher.taken, uncurry]
  have sw (b : Bool) (d D : F320) : (d + if b then d + D else 0) = if b then D else d := by
    cases b <;> simp [← add_assoc, CharTwo.add_self_eq_zero]
  simp only [Matrix.cons_val, cond_eq_ite, sw, ite_smul, one_smul, zero_smul, add_comm a.c, add_comm a.e, ← add_assoc]
  exact CharTwo.add_eq_zero.trans eq_comm
theorem carry_shape (γ) : (Net.circuit _ _ (carry_layered (long := long)) γ).Shape ((if long then 1408 else 1472) ::
    .replicate 11 960 ++ (if long then 832 else 768) :: .replicate 11 1280 ++ .replicate 12 640 ++ [480, 160]) := by
  refine Net.shape _ _ (by cases long <;> decide) fun n => ?_
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, ← card_filter]
  refine (congrArg₂ (· + ·) (card_calls _ n) (congrArg₂ (· + ·) (sum_const (if 25 = n then 1 else 0)) (congrArg₂ (· + ·)
    (sum_const (if 38 = n then 1 else 0)) (sum_const (if 37 = n then 1 else 0))))).trans ?_
  simp only [card_univ, Fintype.card_fin, Fintype.card_prod, ZMod.card, smul_eq_mul]
  refine counts (f := fun n => ∑ c : Fin 9, count long (![(0, 0), (12, 0), (12, 0), (12, 0), (12, 0), (0, 25), (0, 24), (0, 0),
    (0, 0)] c) n + ((5 * 64 * if 25 = n then 1 else 0) + ((160 * if 38 = n then 1 else 0) + 160 * if 37 = n then 1 else 0)))
    (by cases long <;> decide +kernel) (fun n g => ?_) (by simp) n
  rw [sum_eq_zero fun c _ => count_zero (by fin_cases c <;> simp <;> omega), if_neg, if_neg, if_neg] <;> omega
theorem carry_ok : Carry := fun long => ⟨carry_layered, carry_accepts, fun p => ⟨carry_shape p,
  (carry_shape p).total.trans (by cases long <;> decide), ((carry_shape p).messages 16).trans (by cases long <;> decide +kernel)⟩⟩

theorem short : Short := fun k h => by
  rw [lanes_E, Ascon.F]
  congr 3 <;> ext i j <;> fin_cases i <;> rfl

end Vrf.Transparency.Nets
