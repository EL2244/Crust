import Vrf.Transparency.Statement.AsconNets
import Vrf.Transparency.Proof.Net
/-! One call to Ascon as a net: its value, its depths and its count of AND gates. -/
noncomputable section
namespace Vrf.Transparency.Nets
open Vrf.Ascon (State Lane turns)
open Vrf.Math F320 Wire Function Finset
variable {long : Bool} {A B I T : Type}

/-! ## Values -/
theorem box_layered : box.Layered 0 fun _ => 1 := by unfold Net.Layered; decide
theorem box_computes : box.Computes Ascon.sbox :=
  box_layered.computes (fun x g => (box.ops g).1.eval x 0 * (box.ops g).2.eval x 0) (by unfold Net.Solves; decide +kernel)
/-- The bits on a state of wires. -/
def ev (x : I → ZMod 2) (v : T → ZMod 2) (s : State (Wire I T)) : State (ZMod 2) := fun i j => (s i j).eval x v
variable (x : I → ZMod 2) (v : T → ZMod 2)
@[simp] theorem ev_add (s t : State (Wire I T)) : ev x v (s + t) = ev x v s + ev x v t := rfl
@[simp] theorem ev_lin (s : State (Wire I T)) : ev x v (lin s) = Ascon.lin (ev x v s) := by
  ext i j; simp [ev, lin, Ascon.lin, Ascon.spread]
@[simp] theorem ev_known (c : F320) : ev x v (known c) = lanes c := by ext i j; simp [ev, known]
theorem ev_times (g a : F320) {s : State (Wire I T)} (h : ev x v s = lanes a) : ev x v (times g s) = lanes (g * a) := by
  ext i j
  have : (fun b => (uncurry s b).eval x v) = basis.equivFun a := funext fun b => congrFun (congrFun h b.1) b.2
  simp only [ev, times, curry, eval_linear, this]
  simp [lanes, LinearEquiv.conj_apply]
theorem word_map [Zero A] [Zero B] (φ : A → B) (h : φ 0 = 0) (k : KeyBit long → A) (w j) : φ (word k w j) = word (φ ∘ k) w j := by
  unfold word; split <;> simp [h]
theorem keyIn_map [Zero A] [Zero B] (φ : A → B) (h : φ 0 = 0) (k : KeyBit long → A) (i j) :
    φ (keyIn k i j) = keyIn (φ ∘ k) i j := by
  cases long <;> fin_cases i <;> simp [keyIn, word_map φ h, h]
theorem keyOut_map [Zero A] [Zero B] (φ : A → B) (h : φ 0 = 0) (k : KeyBit long → A) (i j) :
    φ (keyOut k i j) = keyOut (φ ∘ k) i j := by
  fin_cases i <;> simp [keyOut, word_map φ h, h]
theorem state_eval {x v} (s : perm.Solves x v) (r : ℕ) (hr : r ≤ 12) : ev x v (state r) = Ascon.fwd 0 r (curry x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [state, ev_lin, Ascon.fwd, Ascon.round, ← ih (by omega), zero_add]
    congr 1; ext i j
    have e : (Fin.ofNat 12 r).val = r := Nat.mod_eq_of_lt hr
    rw [ev, box_computes.use fun g => by simpa only [perm, e] using s (Fin.ofNat 12 r, g, j)]
    simp only [enter, eval_add, eval_bit]; rfl
theorem perm_computes : perm.Computes fun x => uncurry (Ascon.perm (curry x)) :=
  fun _ _ s o => congrFun (congrFun ((state_eval s 12 le_rfl).trans (Ascon.perm_eq _).symm) o.1) o.2
theorem lanes_E (k : KeyBit long → ZMod 2) (a : F320) :
    lanes (E k a) = Ascon.perm (lanes a + keyIn k) + Ascon.lin (keyOut k) := by simp [E, Ascon.P_apply]
theorem ev_value {x : I → ZMod 2} {v : T → ZMod 2} {ι : Tag → T} {k : KeyBit long → Wire I T} {h : State (Wire I T)}
    (s : ∀ τ, v (ι τ) = (gates ι (k, h) τ).1.eval x v * (gates ι (k, h) τ).2.eval x v) {k' a}
    (hk : ∀ i, (k i).eval x v = k' i) (ha : ev x v h = lanes a) : ev x v (value ι (k, h)) = lanes (E k' a) := by
  obtain rfl : eval x v ∘ k = k' := funext hk
  rw [lanes_E, value, ev_add, ev_lin, ← ha]
  congr 1
  · ext i j
    refine (perm_computes.use s (i, j)).trans (congrArg (Ascon.perm · i j) ?_)
    ext i j; exact congrArg _ (keyIn_map (eval x v) rfl k i j)
  · congr 1; ext i j; exact keyOut_map (eval x v) rfl k i j

/-! ## Depths -/
/-- All wires of the state have depth at most `d`. -/
def Low (lv : T → ℕ) (d : ℕ) (s : State (Wire I T)) : Prop := ∀ i j, (s i j).depth 0 lv ≤ d
variable {lv : T → ℕ} {d d' : ℕ}
theorem Low.mono {s : State (Wire I T)} (h : Low lv d s) (l : d ≤ d') : Low lv d' s := fun i j => (h i j).trans l
theorem Low.add {s t : State (Wire I T)} (h : Low lv d s) (h' : Low lv d t) : Low lv d (s + t) :=
  fun i j => max_le (h i j) (h' i j)
theorem Low.known (c : F320) : Low lv d (known c : State (Wire I T)) := fun i j => by simp [Nets.known]
theorem Low.times {s : State (Wire I T)} (h : Low lv d s) (g : F320) : Low lv d (times g s) :=
  fun _ _ => depth_linear _ _ _ _ _ fun b => h b.1 b.2
theorem Low.input (f : Fin 5 → ZMod 64 → I) : Low lv d fun i j => input (f i j) := fun _ _ => Nat.zero_le _
theorem box_depth (ι : Fin 5 → T) (y : Fin 5 → Wire I T) {din} (hy : ∀ i, (y i).depth din lv ≤ d) (g : Fin 5) :
    (box.place ι y g).1.depth din lv ≤ d ∧ (box.place ι y g).2.depth din lv ≤ d := by
  fin_cases g <;> simp [Net.place, box, hy]
theorem state_depth {din : Bit → ℕ} {lv : Tag → ℕ} (h : ∀ b, din b ≤ d) (hl : ∀ τ, lv τ ≤ d + τ.1 + 1) (r : ℕ) (hr : r ≤ 12) (i j) :
    (state r i j).depth din lv ≤ d + r := by
  induction r generalizing i j with
  | zero => exact h _
  | succ r ih =>
    have e : (Fin.ofNat 12 r).val = r := Nat.mod_eq_of_lt hr
    have : ∀ j, (box.use (Fin.ofNat 12 r, ·, j) (enter r (state r) j) i).depth din lv ≤ d + (r + 1) := fun j =>
      box.depth_use (fun i => by simpa [enter] using (ih (by omega) i j).trans (by omega))
        (fun g => by simpa only [e, add_assoc] using hl (Fin.ofNat 12 r, g, j)) i
    simp only [state, lin, depth_add, this, max_le_iff, and_self]
theorem word_depth {k : KeyBit long → Wire I T} (hk : ∀ i, (k i).depth 0 lv ≤ d) (w j) : (word k w j).depth 0 lv ≤ d := by
  unfold word; split <;> simp [hk]
variable {ι : Tag → T} {k : KeyBit long → Wire I T} {h : State (Wire I T)} (hk : ∀ i, (k i).depth 0 lv ≤ d) (hh : Low lv d' h)
  (hι : ∀ τ, lv (ι τ) = level long (d, d') τ)
include hk hh
theorem in_depth (b : Bit) : (uncurry (h + keyIn k) b).depth 0 lv ≤ max d d' := by
  refine max_le ((hh _ _).trans (le_max_right _ _)) (le_trans ?_ (le_max_left _ _))
  obtain ⟨i, j⟩ := b
  cases long <;> fin_cases i <;> simp [keyIn, word_depth hk]
include hι
theorem level_le (τ) : lv (ι τ) ≤ max d d' + τ.1 + 1 := by rw [hι, level]; split <;> omega
theorem low_value : Low lv (max d d' + 12) (value ι (k, h)) := by
  intro i j
  have ko : ∀ i j, (keyOut k i j).depth 0 lv ≤ max d d' + 12 := fun i j => le_trans
    (by fin_cases i <;> simp [keyOut, word_depth hk]) (show d ≤ _ by omega)
  refine max_le ?_ (by simp only [lin, depth_add, ko, max_le_iff, and_self])
  exact (depth_feed ..).trans_le (state_depth (in_depth hk hh) (level_le hk hh hι) 12 le_rfl i j)
theorem gates_depth (τ) : (gates ι (k, h) τ).1.depth 0 lv < lv (ι τ) ∧ (gates ι (k, h) τ).2.depth 0 lv < lv (ι τ) := by
  obtain ⟨r, g, j⟩ := τ
  simp only [gates, Net.place, depth_feed, hι, level]
  split
  · next c =>
    obtain ⟨rfl, c⟩ := c
    have := fun i => hh i j
    cases long
    · rcases of_decide_eq_true c with rfl | rfl <;>
        simp [perm, Net.place, box, enter, state, keyIn, Nat.lt_succ_iff, Matrix.vecHead, Matrix.vecTail, this]
    · obtain ⟨c, c'⟩ := of_decide_eq_true c
      have w : word k 2 j = 0 := dif_neg (by simp at c' ⊢; omega)
      fin_cases g <;> simp [perm, Net.place, box, enter, state, keyIn, Nat.lt_succ_iff, Matrix.vecHead, Matrix.vecTail, this, w] at c ⊢
  · have := box_depth (lv := lv ∘ ι) (r, ·, j) (enter r (state r) j) (fun i => by
      simpa [enter] using state_depth (lv := lv ∘ ι) (in_depth hk hh) (fun τ => level_le hk hh hι τ) r r.2.le i j) g
    exact ⟨Nat.lt_succ_of_le this.1, Nat.lt_succ_of_le this.2⟩
omit hk hh hι

/-! ## Counts -/
/-- The AND gates of a call at depth `n`. -/
def count (long : Bool) (d : ℕ × ℕ) (n : ℕ) : ℕ :=
  let e := if long then 112 else 128
  (if d.2 + 1 = n then e else 0) + (if max d.1 d.2 + 1 = n then 320 - e else 0) +
    320 * #{r : Fin 11 | max d.1 d.2 + (r + 1) + 1 = n}
theorem card_level (d : ℕ × ℕ) (n : ℕ) : #{τ | level long d τ = n} = count long d n := by
  have f : #{b | free long b} = if long then 112 else 128 := by cases long <;> decide +kernel
  have g : #{b | ¬ free long b} = 320 - if long then 112 else 128 := by cases long <;> decide +kernel
  rw [card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, count, ← g, ← f]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [level, true_and, Fin.val_zero, add_zero, apply_ite (fun m => if m = n then 1 else 0), sum_ite, sum_const,
      smul_eq_mul, mul_ite, mul_one, mul_zero, filter_const, apply_ite card, card_empty]
  · have (r : Fin 11) : ∑ b : Bit, (if level long d (r.succ, b) = n then 1 else 0) =
        320 * if max d.1 d.2 + (r + 1) + 1 = n then 1 else 0 := by
      simp only [level, r.succ_ne_zero, false_and, if_false, Fin.val_succ, sum_const, card_univ, smul_eq_mul,
        Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.reduceMul]
    rw [sum_congr rfl fun r _ => this r, card_filter, mul_sum]
theorem card_calls {m : ℕ} (d : Fin m → ℕ × ℕ) (n : ℕ) :
    #{τ : Fin m × Tag | level long (d τ.1) τ.2 = n} = ∑ c, count long (d c) n := by
  simp only [← card_level, card_filter, Fintype.sum_prod_type (α₁ := Fin m)]
theorem count_zero {d : ℕ × ℕ} {n : ℕ} (h : max d.1 d.2 + 12 < n) : count long d n = 0 := by
  have : #{r : Fin 11 | max d.1 d.2 + (r + 1) + 1 = n} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ => by omega)
  rw [count, if_neg (by omega), if_neg (by omega), this]

end Vrf.Transparency.Nets
