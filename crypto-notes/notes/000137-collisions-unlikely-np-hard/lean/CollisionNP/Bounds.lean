import CollisionNP.Counting
import Shared.LinearAlgebra.Logb

/-!
# Quantities that Merlin can bound

The proof keeps asking for bounds on real numbers of polynomial size (logarithms of fiber sizes, entropies, shares) with an
additive error that is any inverse polynomial. This file has the rules for such bounds.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {β : α → Type} [∀ a, Coded (β a)]

/-- Merlin can prove lower bounds on `f a`, to within `1 / G` for any `G` in unary: he can prove `k / G ≤ f a` if it holds
with `1 / G` to spare, and he cannot if it is false. -/
structure ProvableBelow (e : α → Tree) (f : α → ℝ) : Prop where
  small : ∃ b : α → ℕ, PTime e b ∧ ∀ a, |f a| ≤ b a
  protocol : AMProvable (ext e fun _ => ℕ × ℤ) (fun x => x.2.2 + 1 ≤ x.2.1 * f x.1) fun x => x.2.1 * f x.1 < x.2.2

/-- Merlin can prove upper bounds on `f a`, to within any inverse polynomial. -/
abbrev ProvableAbove (e : α → Tree) (f : α → ℝ) : Prop := ProvableBelow e fun a => -f a

namespace ProvableBelow

variable {f g : α → ℝ} {F : ∀ a, β a → ℝ}

/-! ## Changing the claim -/

theorem congr (h : ProvableBelow e f) (eq : ∀ a, g a = f a) : ProvableBelow e g := funext eq ▸ h

/-- The protocol for a claim that Arthur has computed. -/
theorem claim (h : ProvableBelow e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) (G : α' → ℕ) (k : α' → ℤ)
    (hG : PTime e' G) (hk : PTime e' k) : AMProvable e' (fun a => k a + 1 ≤ G a * f (φ a)) fun a => G a * f (φ a) < k a :=
  h.protocol.pull (fun a => ⟨φ a, G a, k a⟩) (hφ.node (hG.pair hk))

theorem pull (h : ProvableBelow e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : ProvableBelow e' fun a => f (φ a) :=
  let ⟨_, hb, le⟩ := h.small
  ⟨⟨_, hb.pull φ hφ, fun _ => le _⟩, h.protocol.pull _ (hφ.ext_map fun _ => ℕ × ℤ)⟩

theorem nat_mul {n : α → ℕ} (hf : ProvableBelow e f) (hn : PTime e n) : ProvableBelow e fun a => n a * f a := by
  obtain ⟨b, hb, le⟩ := hf.small
  refine ⟨⟨_, hn.mulNat hb, fun a => ?_⟩, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le a) (Nat.cast_nonneg _)
  · simpa only [Nat.cast_mul, mul_assoc] using hf.claim (e' := ext e fun _ => ℕ × ℤ) _ ptree_ext (fun x => x.2.1 * n x.1)
      (·.2.2) (by ptime) (by ptime)

theorem add_int {z : α → ℤ} (hf : ProvableBelow e f) (hz : PTime e z) : ProvableBelow e fun a => f a + z a := by
  obtain ⟨b, hb, le⟩ := hf.small
  refine ⟨⟨_, hb.addNat hz.natAbs, fun a => ?_⟩, (hf.claim (e' := ext e fun _ => ℕ × ℤ) _ ptree_ext (·.2.1)
    (fun x => x.2.2 - x.2.1 * z x.1) (by ptime) (by ptime)).mono (fun _ _ => ?_) fun _ _ => ?_⟩
  · exact (abs_add_le ..).trans (by simpa [Nat.cast_natAbs] using le a)
  all_goals push_cast; linarith

theorem ite {c : α → Prop} [DecidablePred c] (hc : PDec e c) (hf : ProvableBelow e f) (hg : ProvableBelow e g) :
    ProvableBelow e fun a => if c a then f a else g a := by
  obtain ⟨⟨b, hb, le⟩, hf⟩ := hf
  obtain ⟨⟨b', hb', le'⟩, hg⟩ := hg
  refine ⟨⟨_, .ite hc hb hb', fun a => by split_ifs; exacts [le a, le' a]⟩,
    .by_cases hc.weaken (hf.mono ?_ ?_) (hg.mono ?_ ?_)⟩
  all_goals exact fun _ ⟨k, h⟩ => by simpa only [k, ite_true, ite_false] using h

/-- Merlin can prove that the quantity lies above a constant gap. -/
theorem amProvable (h : ProvableBelow e f) {s c : ℝ} (gap : s < c) : AMProvable e (c ≤ f ·) (f · ≤ s) := by
  obtain ⟨G, fine⟩ := exists_nat_gt (2 / (c - s))
  rw [div_lt_iff₀ (sub_pos.2 gap)] at fine
  refine (h.claim (fun a => a) .self (fun _ => G) (fun _ => ⌊G * s⌋ + 1) (.const _) (.const _)).mono ?_ ?_
  all_goals
    intro a side
    push_cast
    linarith [mul_le_mul_of_nonneg_left side (G.cast_nonneg (α := ℝ)), Int.floor_le (G * s), Int.lt_floor_add_one (G * s)]

/-- It is enough that Merlin succeeds when he has `s / G` to spare, where `s` does not depend on `G`. -/
theorem of_slack {b s : α → ℕ} (hb : PTime e b) (hs : PTime e s) (nonneg : ∀ a, 0 ≤ f a) (le : ∀ a, f a ≤ b a)
    (h : AMProvable (ext e fun _ => ℕ × ℕ) (fun x => x.2.2 + s x.1 ≤ x.2.1 * f x.1)
      fun x => 0 < x.2.1 ∧ x.2.1 * f x.1 < x.2.2) : ProvableBelow e f := by
  have finer : PTime (ext e fun _ => ℕ × ℤ) fun x => ((s x.1 + 1) * x.2.1, (s x.1 + 1) * x.2.2.toNat) := by ptime
  have obvious : PDec (ext e fun _ => ℕ × ℤ) fun x => x.2.2 ≤ 0 := by ptime
  refine ⟨⟨b, hb, fun a => (abs_of_nonneg (nonneg a)).trans_le (le a)⟩, .by_cases (c := fun x => 0 < x.2.1 ∧ 0 ≤ x.2.2)
    (by ptime) ((h.pull (fun x : Σ _, ℕ × ℤ => ⟨x.1, _⟩) (ptree_ext.node finer)).mono ?_ ?_)
    ((Provable.of_pdec obvious).amProvable.mono ?_ ?_)⟩ <;> rintro ⟨a, G, k⟩ ⟨case, h⟩ <;> dsimp only at case h ⊢
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le case.2
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ s a + 1)
    push_cast [Int.toNat_natCast] at this ⊢
    linarith
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le case.2
    have := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < s a + 1)
    push_cast [Int.toNat_natCast] at this ⊢
    exact ⟨Nat.mul_pos (Nat.succ_pos _) case.1, by linarith⟩
  · by_contra pos
    obtain rfl : G = 0 := by omega
    have : k + 1 ≤ 0 := by exact_mod_cast h.trans_eq (by simp : _ = (0 : ℝ))
    omega
  · exact not_le.2 (by exact_mod_cast (mul_nonneg (Nat.cast_nonneg G) (nonneg a)).trans_lt h)

/-! ## Definite bounds, after a setup -/

theorem exists_bound (h : ProvableBelow (ext e β) fun x => F x.1 x.2) (short : Bounded e β) :
    ∃ B : α → ℕ, PTime e B ∧ ∀ a b, -B a ≤ F a b ∧ F a b ≤ B a := by
  obtain ⟨b, hb, le⟩ := h.small
  obtain ⟨B, hB, le'⟩ := exists_uniform_bound hb.pbound short
  exact ⟨B, hB, fun a x => abs_le.1 ((le ⟨a, x⟩).trans (Nat.cast_le.2 (le' _)))⟩

/-- Adding a polynomial makes all the terms nonnegative. -/
theorem exists_shift (h : ProvableBelow (ext e β) fun x => F x.1 x.2) (short : Bounded e β) :
    ∃ B : α → ℕ, PTime e B ∧ (∀ a b, 0 ≤ F a b + B a) ∧ ProvableBelow (ext e β) fun x => F x.1 x.2 + B x.1 :=
  let ⟨B, hB, le⟩ := h.exists_bound short
  ⟨B, hB, fun a b => by linarith [(le a b).1], (h.add_int hB.weaken.natCastInt).congr fun _ => by simp⟩

/-- After a setup, the best lower bound that Merlin can prove is a definite number. -/
theorem exists_lowerCertified (h : ProvableBelow (ext e β) fun x => F x.1 x.2) (short : Bounded e β)
    (nonneg : ∀ a b, 0 ≤ F a b) : ∃ (W : Setup e) (K : ∀ s, β (W.input s) → ℕ),
      LowerCertified (ext W.code fun s => β (W.input s)) (fun x => K x.1 x.2) ∧
      ∀ s b, F (W.input s) b - 2 ≤ K s b ∧ K s b ≤ F (W.input s) b := by
  classical
  obtain ⟨B, hB, le⟩ := h.exists_bound short
  obtain ⟨W, q, hq, complete, sound⟩ := AMProvable.setup (e := e) (β := fun a => β a × Fin (B a + 1))
    (yes := fun a x => (x.2 : ℕ) + 1 ≤ F a x.1) (no := fun a x => F a x.1 < (x.2 : ℕ))
    (by simpa using (h.claim (e' := ext e fun a => β a × Fin (B a + 1)) (fun x => ⟨x.1, x.2.1⟩)
      (ptree_ext.node PTime.var.fst) (fun _ => 1) (fun x => (x.2.2 : ℕ)) (.const 1) (by ptime))) (by ptime)
  let K (s : W.State) (b : β (W.input s)) : ℕ := ({j | q s (b, j)} : Finset _).sup Fin.val
  have le_K (s b) (k : ℕ) : k ≤ K s b ↔ k = 0 ∨ ∃ j, q s (b, j) ∧ k ≤ j := by
    obtain rfl | pos := k.eq_zero_or_pos
    · simp
    · exact (Finset.le_sup_iff pos).trans (by simp [pos.ne'])
  refine ⟨W, K, Provable.congr ?_ fun x => le_K x.1.1 x.1.2 x.2, fun s b => ⟨?_, ?_⟩⟩
  · have := hB.pull _ W.reads
    polytime
  · obtain tiny | large := le_total (F (W.input s) b - 1) 0
    · linarith [(K s b).cast_nonneg (α := ℝ)]
    have below := Nat.floor_le large
    have fits : ⌊F (W.input s) b - 1⌋₊ ≤ B (W.input s) := Nat.floor_le_of_le (by linarith [(le _ b).2])
    have : (⌊F (W.input s) b - 1⌋₊ : ℝ) ≤ K s b := Nat.cast_le.2 <| (le_K ..).2 <|
      .inr ⟨⟨_, Nat.lt_succ_of_le fits⟩, complete s _ (le_sub_iff_add_le.1 below), le_rfl⟩
    linarith [Nat.lt_floor_add_one (F (W.input s) b - 1)]
  · obtain zero | ⟨j, proved, le⟩ := (le_K s b _).1 le_rfl
    · simpa [zero] using nonneg _ b
    · exact (Nat.cast_le.2 le).trans (not_lt.1 (sound s _ proved))

/-- After a setup, the best upper bound that Merlin can prove is a definite number. -/
theorem exists_upperCertified (h : ProvableAbove (ext e β) fun x => F x.1 x.2) (short : Bounded e β)
    (nonneg : ∀ a b, 0 ≤ F a b) : ∃ (W : Setup e) (u : ∀ s, β (W.input s) → ℕ),
      UpperCertified (ext W.code fun s => β (W.input s)) (fun x => u x.1 x.2) ∧
      ∀ s b, F (W.input s) b ≤ u s b ∧ u s b ≤ F (W.input s) b + 2 := by
  obtain ⟨B, hB, room, rest⟩ := exists_shift (F := fun a b => -F a b) h short
  obtain ⟨W, K, hK, near⟩ := exists_lowerCertified (F := fun a b => -F a b + B a) rest short room
  replace hB := hB.pull _ W.reads
  refine ⟨W, fun s b => B (W.input s) - K s b, ?_, fun s b => ?_⟩
  · exact (hK.le (k := fun x : Σ _ : Σ s, β (W.input s), ℕ => B (W.input x.1.1) - x.2) _ ptree_ext (by ptime)).congr
      fun _ => tsub_le_iff_tsub_le
  · obtain ⟨lower, upper⟩ := near s b
    rw [Nat.cast_sub (Nat.cast_le (α := ℝ).1 (by linarith [nonneg _ b]))]
    constructor <;> linarith

section
/-! The same, for quantities that depend on two short variables. -/

variable {σ : α → Type} [∀ a, Coded (σ a)] {X : (Σ a, σ a) → Type} [∀ s, Coded (X s)] {F : ∀ s, X s → ℝ}

theorem exists_lowerCertified₂ (h : ProvableBelow (ext (ext e σ) X) fun x => F x.1 x.2) (short : Bounded e σ)
    (short' : Bounded (ext e σ) X) (nonneg : ∀ s x, 0 ≤ F s x) :
    ∃ (W : Setup e) (K : ∀ s : Σ w, σ (W.input w), X (W.forget s) → ℕ),
      LowerCertified (ext (ext W.code fun w => σ (W.input w)) fun s => X (W.forget s)) (fun x => K x.1 x.2) ∧
      ∀ s x, F (W.forget s) x - 2 ≤ K s x ∧ K s x ≤ F (W.forget s) x := by
  obtain ⟨W, K, hK, near⟩ := exists_lowerCertified (F := fun a (x : Σ s, X ⟨a, s⟩) => F ⟨a, x.1⟩ x.2)
    (h.pull _ (ptree_ext_sigma (δ := fun a s => X ⟨a, s⟩))) (bounded_sigma short short') fun _ _ => nonneg _ _
  exact ⟨W, fun s x => K s.1 ⟨s.2, x⟩, hK.pull (fun x : Σ s, X (W.forget s) => ⟨x.1.1, x.1.2, x.2⟩)
    (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd)), fun s x => near s.1 ⟨s.2, x⟩⟩

theorem exists_upperCertified₂ (h : ProvableAbove (ext (ext e σ) X) fun x => F x.1 x.2) (short : Bounded e σ)
    (short' : Bounded (ext e σ) X) (nonneg : ∀ s x, 0 ≤ F s x) :
    ∃ (W : Setup e) (u : ∀ s : Σ w, σ (W.input w), X (W.forget s) → ℕ),
      UpperCertified (ext (ext W.code fun w => σ (W.input w)) fun s => X (W.forget s)) (fun x => u x.1 x.2) ∧
      ∀ s x, F (W.forget s) x ≤ u s x ∧ u s x ≤ F (W.forget s) x + 2 := by
  obtain ⟨W, u, hu, near⟩ := exists_upperCertified (F := fun a (x : Σ s, X ⟨a, s⟩) => F ⟨a, x.1⟩ x.2)
    (h.pull _ (ptree_ext_sigma (δ := fun a s => X ⟨a, s⟩))) (bounded_sigma short short') fun _ _ => nonneg _ _
  exact ⟨W, fun s x => u s.1 ⟨s.2, x⟩, hu.pull (fun x : Σ s, X (W.forget s) => ⟨x.1.1, x.1.2, x.2⟩)
    (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd)), fun s x => near s.1 ⟨s.2, x⟩⟩

end

/-! ## Sums and means -/

/-- Lemma 7.2 gives a relative error, which is a small additive error when the mean is polynomial. -/
theorem sum_div [∀ a, Fintype (β a)] {N : α → ℕ} (h : ProvableBelow (ext e β) fun x => F x.1 x.2) (short : Bounded e β)
    (hβ : Recognized e β) (nonneg : ∀ a b, 0 ≤ F a b) (hN : BTime e N) (pos : ∀ a, 0 < N a)
    (few : ∀ a, Fintype.card (β a) ≤ N a) : ProvableBelow e fun a => (∑ b, F a b) / N a := by
  obtain ⟨B, hB, le⟩ := h.exists_bound short
  replace pos (a : α) : (0 : ℝ) < N a := Nat.cast_pos.2 (pos a)
  refine of_slack hB (.const 3) (fun a => div_nonneg (sum_nonneg fun b _ => nonneg a b) (pos a).le) (fun a => ?_) ?_
  · refine (div_le_iff₀' (pos a)).2 ((sum_le_sum fun b _ => (le a b).2).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (few a)) (Nat.cast_nonneg _)
  -- Each term is rounded to a multiple `K / G`, and Merlin proves that the numbers `K` have mean about `k + 1`.
  obtain ⟨W, K, hK, near⟩ := exists_lowerCertified (e := ext e fun _ => ℕ × ℕ) (F := fun x b => x.2.1 * F x.1 b)
    ((h.pull _ (ptree_ext.ext_map β)).nat_mul (by ptime)) (short.pull _ ptree_ext)
    fun x b => mul_nonneg (Nat.cast_nonneg _) (nonneg _ b)
  have reads : PTree W.code fun s => e (W.input s).1 := W.reads.fst
  have hG : PTime W.code fun s => (W.input s).2.1 := W.reads.snd.fst
  have hk : PTime W.code fun s => (W.input s).2.2 := W.reads.snd.snd
  have total := hK.amProvable_sum (short.pull _ reads) (hβ.pull _ reads) (hG.mulNat (hB.pull _ reads))
    (fun s b => by exact_mod_cast (near s b).2.trans (mul_le_mul_of_nonneg_left (le _ b).2 (Nat.cast_nonneg _)))
    (hk.succ.btime.mulNat (hN.pull _ reads)) hk
  refine W.descends (total.mono (fun s large => ?_) fun s ⟨_, small⟩ => ?_)
  · have lower := sum_le_sum (s := univ) fun b _ => (near s b).1
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ] at lower
    rw [← mul_div_assoc, le_div_iff₀ (pos _)] at large
    rw [← Nat.cast_le (α := ℝ)]
    push_cast at large ⊢
    linarith [(Nat.cast_le (α := ℝ)).2 (few (W.input s).1)]
  · have upper := sum_le_sum (s := univ) fun b _ => (near s b).2
    rw [← mul_div_assoc, div_lt_iff₀ (pos _), mul_sum] at small
    rw [Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (by exact_mod_cast upper.trans_lt small) (Nat.succ_pos _)

/-- A mean of exponentially many terms. -/
theorem mean [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)] (h : ProvableBelow (ext e β) fun x => F x.1 x.2)
    (domain : Domain e β) : ProvableBelow e fun a => (unif (β a)).ex (F a) := by
  obtain ⟨short, hβ, card⟩ := domain
  obtain ⟨B, hB, nonneg, shifted⟩ := h.exists_shift short
  refine ((sum_div (F := fun a b => F a b + B a) shifted short hβ nonneg card (fun _ => Fintype.card_pos)
    fun _ => le_rfl).add_int hB.natCastInt.negInt).congr fun a => ?_
  rw [← ex_unif, Law.ex_add]
  simp

/-- A sum of polynomially many terms. -/
theorem sum [∀ a, Fintype (β a)] (h : ProvableBelow (ext e β) fun x => F x.1 x.2) (hβ : Listed e β) :
    ProvableBelow e fun a => ∑ b, F a b := by
  obtain ⟨B, hB, nonneg, shifted⟩ := h.exists_shift hβ.bounded
  have card := PTime.fintypeCard hβ
  refine (((sum_div (F := fun a b => F a b + B a) shifted hβ.bounded (.of_listed hβ) nonneg card.succ.btime
    (fun _ => Nat.succ_pos _) fun _ => Nat.le_succ _).nat_mul card.succ).add_int (card.mulNat hB).natCastInt.negInt).congr
    fun a => ?_
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
  simp [sum_add_distrib]

theorem add (hf : ProvableBelow e f) (hg : ProvableBelow e g) : ProvableBelow e fun a => f a + g a :=
  (sum (e := e) (F := fun a (b : Bool) => if b = true then f a else g a)
    (ite (by ptime) (hf.pull _ ptree_ext) (hg.pull _ ptree_ext)) (.const Bool)).congr fun a => by simp

end ProvableBelow

/-! ## Where bounds come from -/

theorem LowerCertified.provableBelow {K : α → ℕ} (h : LowerCertified e K) (small : PBound e K) :
    ProvableBelow e fun a => K a := by
  obtain ⟨b, hb, le⟩ := small.exists_ptime
  have proved : Provable (ext e fun _ => ℕ × ℕ) fun x => ∃ j : Fin (b x.1 + 1), j ≤ K x.1 ∧ x.2.2 ≤ x.2.1 * j :=
    .ex (by ptime) (by ptime) ((h.le _ PTree.self.fst.fst (by ptime)).and (by ptime))
  refine .of_slack hb (.const 0) (fun _ => Nat.cast_nonneg _) (fun a => Nat.cast_le.2 (le a)) (proved.amProvable.mono ?_ ?_)
  · exact fun x large => ⟨⟨K x.1, Nat.lt_succ_of_le (le _)⟩, le_rfl, by exact_mod_cast large⟩
  · exact fun x small ⟨j, hj, large⟩ => (large.trans (Nat.mul_le_mul_left _ hj)).not_gt (by exact_mod_cast small.2)

/-- Merlin can prove that a set is large. -/
theorem provableBelow_logb_card {S : ∀ a, Finset (β a)} (mem : Provable (ext e β) fun x => x.2 ∈ S x.1)
    (short : Bounded e β) (hβ : Recognized e β) (nonempty : ∀ a, (S a).Nonempty) :
    ProvableBelow e fun a => Real.logb 2 #(S a) := by
  obtain ⟨ℓ, hℓ, fits⟩ := exists_padding short
  have pos (a : α) : (0 : ℝ) < #(S a) := Nat.cast_pos.2 (card_pos.2 (nonempty a))
  have few (a : α) : #(S a) ≤ 2 ^ ℓ a := by
    simpa using card_le_card_of_injOn (s := S a) (t := univ) (pad (ℓ a)) (fun _ _ => mem_univ _)
      fun x _ y _ => pad_injective (fits a x) (fits a y)
  -- The claim is that the tuples of `G` members of `S` number `2 ^ (k + 1)`.
  have tuples := goldwasser_sipser (e := ext e fun _ => ℕ × ℕ) (S := fun x => tuples (S x.1) x.2.1)
    (c := fun x => 2 ^ (x.2.2 + 1))
    (Provable.mem_tuples (S := fun x : Σ _, ℕ × ℕ => S x.1) (mem.pull _ (ptree_ext.ext_map β)) PTime.var.fst)
    (by ptime) (by ptime) (by polytime) (.const 1)
  refine .of_slack hℓ (.const 1) (fun _ => Real.logb_natCast_nonneg one_le_two _)
    (fun a => (Real.logb_le_iff_le_pow one_lt_two (pos a)).2 (by exact_mod_cast few a))
    (tuples.mono (fun x large => ?_) fun x ⟨_, small⟩ => ?_)
  · rw [← Real.logb_pow, ← Nat.cast_add, Real.le_logb_iff_pow_le one_lt_two (pow_pos (pos _) _)] at large
    rw [card_tuples]
    exact_mod_cast large
  · rw [← Real.logb_pow, Real.logb_lt_iff_lt_pow one_lt_two (pow_pos (pos _) _)] at small
    have : #(S x.1) ^ x.2.1 < 2 ^ x.2.2 := by exact_mod_cast small
    rw [card_tuples]
    omega

end CollisionNP
