import ParityThreshold.Subcube

/-!
# Removing one layer at a time (Section 4)

By the subcube theorem, making a layer of `m` gates constant divides the number of free bits by at most `10⁵ m`. The output
gate cannot compute the parity of even two free bits unaided, so the product of these factors is nearly `n`.
-/

namespace ParityThreshold

open Finset Real Complexity Cube

variable {n e k : ℕ}

theorem parity_flipAt (i : Fin n) (x : Fin n → Bool) : parity n (flipAt i x) = !parity n x := by
  have step := weightedSum_flipAt (fun _ => 1) i x
  rw [weightedSum_one, weightedSum_one] at step
  have : #{j | x j} = #{j | flipAt i x j = true} + 1 ∨ #{j | flipAt i x j = true} = #{j | x j} + 1 := by
    rify
    split_ifs at step
    exacts [.inl (by linarith), .inr (by linarith)]
  simp only [parityOf, ← decide_not, decide_eq_decide, Nat.odd_iff]
  omega

/-- No line separates the two diagonals of a square. -/
theorem IsThreshold.ne_parity {f : (Fin n → Bool) → Bool} (hf : IsThreshold f) (a : Fin n → Bool) {S : Finset (Fin n)}
    (two : 2 ≤ #S) : ¬∀ x ∈ subcube a S, f x = parity n x := by
  intro agree
  obtain ⟨w, c, hf⟩ := hf
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.1 two
  have side {x} (hx : x ∈ subcube a S) : c ≤ weightedSum w x ↔ parity n x = true := by rw [← hf, agree x hx]
  have h₀₀ := side self_mem_subcube
  have h₁₀ := side (flipAt_mem_subcube hi self_mem_subcube)
  have h₀₁ := side (flipAt_mem_subcube hj self_mem_subcube)
  have h₁₁ := side (flipAt_mem_subcube hi (flipAt_mem_subcube hj self_mem_subcube))
  have parallel := weightedSum_flipAt w i (flipAt j a)
  rw [flipAt_of_ne ne, ← weightedSum_flipAt] at parallel
  cases h : parity n a <;> simp [parity_flipAt, h] at h₀₀ h₁₀ h₀₁ h₁₁ <;> linarith

/-- If the gates that it reads have the fixed values `v`, a threshold gate computes a threshold function of the inputs. -/
theorem IsThreshold.subst {ι κ : Type} [Fintype ι] [Fintype κ] {s : ℕ} {f : (κ → Bool) → Bool} (hf : IsThreshold f)
    (arg : κ → Source ι s) (v : Fin s → Bool) : IsThreshold fun x => f fun j => (arg j).value x v := by
  classical
  obtain ⟨w, c, hf⟩ := hf
  have constant (c : ℝ) (x : ι → Bool) : c = weightedSum 0 x + c := by simp [weightedSum]
  have term (j) : ∃ w' c', ∀ x, (if (arg j).value x v then w j else 0) = weightedSum w' x + c' := by
    cases arg j with
    | input i =>
      refine ⟨fun i' => if i' = i then w j else 0, 0, fun x => ?_⟩
      rw [weightedSum, Fintype.sum_eq_single i fun i' h => by simp [h], ite_eq_left rfl, add_zero]
      rfl
    | const b => exact ⟨0, _, constant (if b then w j else 0)⟩
    | gate g => exact ⟨0, _, constant (if v g then w j else 0)⟩
  choose w' c' term using term
  refine ⟨fun i => ∑ j, w' j i, c - ∑ j, c' j, fun x => ?_⟩
  have linear : weightedSum (fun i => ∑ j, w' j i) x = ∑ j, weightedSum (w' j) x := by
    simp only [weightedSum, ← sum_filter]
    exact sum_comm
  rw [hf, linear, sub_le_iff_le_add, ← sum_add_distrib, weightedSum, sum_congr rfl fun j _ => term j x]

/-- An arrangement of the gates of a circuit in the layers `0, …, e`. -/
structure Layers (C : Circuit (Fin n) Unit) (e : ℕ) where
  layer : Fin C.size → ℕ
  le : ∀ g, layer g ≤ e
  reads_below : ∀ g a h, C.arg g a = .gate h → layer h < layer g

namespace Layers

variable {C : Circuit (Fin n) Unit} (Λ : Layers C e) {a : Fin n → Bool} {S : Finset (Fin n)} {j : ℕ}

/-- The number of gates in layer `j`. -/
def width (j : ℕ) : ℕ := #{g | Λ.layer g = j}

/-- All gates below layer `j` are constant on the subcube. -/
def ConstantBelow (j : ℕ) (a : Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ g, Λ.layer g < j → ∀ x ∈ subcube a S, C.value x g = C.value a g

theorem sum_width_le : ∑ j ∈ range e, Λ.width j ≤ C.size :=
  (sum_card_fiberwise_eq_card_filter _ _ _).trans_le (card_finset_fin_le _)

variable {Λ} (hC : C.Over .threshold)
include hC

/-- Where the lower layers are constant, a gate computes a threshold function. -/
theorem ConstantBelow.exists_threshold (h : Λ.ConstantBelow j a S) {g : Fin C.size} (hg : Λ.layer g ≤ j) :
    ∃ f, IsThreshold f ∧ ∀ x ∈ subcube a S, f x = C.value x g := by
  refine ⟨_, ((weights_are_arbitrary _).1 (hC g)).subst (C.arg g) (C.value a), fun x hx => ?_⟩
  rw [C.value_eq]
  refine congrArg _ (funext fun i => ?_)
  cases reads : C.arg g i with
  | gate g' => exact (h g' ((Λ.reads_below g i g' reads).trans_le hg) x hx).symm
  | _ => rfl

/-- **One stage.** The next layer becomes constant too, on a subcube whose dimension is smaller by a factor `10⁵ m`. -/
theorem ConstantBelow.succ (h : Λ.ConstantBelow j a S) (pos : 0 < k) (large : logb 2 n ^ 2 ≤ k)
    (card : #S = max 1 (10 ^ 5 * Λ.width j) * k) : ∃ b T, #T = k ∧ Λ.ConstantBelow (j + 1) b T := by
  rcases Nat.eq_zero_or_pos (Λ.width j) with empty | nonempty
  · refine ⟨a, S, by simpa [empty] using card, fun g hg => h g ?_⟩
    have := filter_eq_empty_iff.1 (card_eq_zero.1 empty) (mem_univ g)
    omega
  rw [max_eq_right (by omega)] at card
  have width : Fintype.card {g // Λ.layer g = j} = Λ.width j := Fintype.card_subtype _
  have narrow : 32 * Λ.width j ≤ n := by
    have := card_finset_fin_le S
    have := Nat.le_mul_of_pos_right (10 ^ 5 * Λ.width j) pos
    omega
  have k_large := (pow_le_pow_left₀ (logb_two_natCast_nonneg _) (logb_natCast_le_logb_natCast one_le_two narrow) 2).trans large
  choose f hf agree using fun g : {g // Λ.layer g = j} => h.exists_threshold hC g.2.le
  obtain ⟨b, T, hT, sub, constant⟩ := exists_common_subcube_within a (S := S) (k := k) (width ▸ nonempty)
    (by rw [width]; exact_mod_cast k_large) (by rw [width, card]) hf
  refine ⟨b, T, hT, fun g hg x hx => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hg with lower | same
  · rw [h g lower x (sub hx), h g lower b (sub self_mem_subcube)]
  · exact (agree ⟨g, same⟩ x (sub hx)).symm.trans ((constant _ x hx).trans (agree _ b (sub self_mem_subcube)))

/-- **All the stages** up to layer `j`. -/
theorem exists_constantBelow (j : ℕ) (pos : 0 < k) (large : logb 2 n ^ 2 ≤ k)
    (room : (∏ i ∈ range j, max 1 (10 ^ 5 * Λ.width i)) * k ≤ n) : ∃ a S, #S = k ∧ Λ.ConstantBelow j a S := by
  induction j generalizing k with
  | zero =>
    obtain ⟨S, -, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa using room)
    exact ⟨fun _ => false, S, card, fun g hg => absurd hg (Nat.not_lt_zero _)⟩
  | succ j ih =>
    have le : k ≤ max 1 (10 ^ 5 * Λ.width j) * k := Nat.le_mul_of_pos_left k (by omega)
    obtain ⟨a, S, card, h⟩ := ih (pos.trans_le le) (large.trans (Nat.cast_le.2 le)) (by rwa [← mul_assoc, ← prod_range_succ])
    exact h.succ hC pos large card

variable (computes : ∀ x, C.eval x () = parity n x)
include computes

/-- **The last layer** cannot compute the parity of two free bits unaided. -/
theorem ConstantBelow.card_lt_two (h : Λ.ConstantBelow e a S) : #S < 2 := by
  obtain ⟨f, hf, agree⟩ : ∃ f, IsThreshold f ∧ ∀ x ∈ subcube a S, f x = C.wire x (C.out ()) := by
    have copy : IsThreshold fun y : Unit → Bool => y () :=
      ⟨fun _ => 1, 1, fun y => by cases h : y () <;> simp [weightedSum, h]⟩
    cases C.out () with
    | gate g => exact h.exists_threshold hC (Λ.le g)
    | input i => exact ⟨_, copy.subst (fun _ => .input i) (C.value a), fun _ _ => rfl⟩
    | const b => exact ⟨_, copy.subst (fun _ => .const b) (C.value a), fun _ _ => rfl⟩
  exact not_le.1 fun two => hf.ne_parity a two fun x hx => by rw [agree x hx, ← C.eval_eq, computes]

variable (Λ) in
/-- **The widths of the layers have a large product.** An empty layer counts as a factor `1`. -/
theorem product_of_widths (hn : 3 ≤ n) : n < (∏ j ∈ range e, max 1 (10 ^ 5 * Λ.width j)) * ⌈logb 2 n⌉₊ ^ 2 := by
  have two : 1 < ⌈logb 2 n⌉₊ := Nat.lt_ceil.2 <|
    (lt_logb_iff_pow_lt one_lt_two (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast hn)
  have four : 4 ≤ ⌈logb 2 n⌉₊ ^ 2 := Nat.pow_le_pow_left two 2
  by_contra! room
  obtain ⟨a, S, card, h⟩ := exists_constantBelow (k := ⌈logb 2 n⌉₊ ^ 2) hC e (by omega)
    (by push_cast; exact pow_le_pow_left₀ (logb_two_natCast_nonneg n) (Nat.le_ceil _) 2) room
  have := h.card_lt_two hC computes
  omega

end Layers

/-- A circuit of depth at most `e + 1` has layers `0, …, e`. -/
theorem exists_layers {B : GateSet} {f : (Fin n → Bool) → Bool} {s : ℕ} (h : InSizeDepth B f s (e + 1)) :
    ∃ (C : Circuit (Fin n) Unit) (_ : Layers C e), C.Over B ∧ C.size ≤ s ∧ ∀ x, C.eval x () = f x :=
  let ⟨C, hC, size, ⟨level, below⟩, eval⟩ := h
  ⟨C, ⟨fun g => level g, fun g => (level g).is_le, below⟩, hC, size, fun x => by rw [eval]⟩

end ParityThreshold
