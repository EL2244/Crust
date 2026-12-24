import MinRankToLPN.Merging.Selectors

/-!
# Making the products differ (Section 11.2)

Part I imagines that every product deals out the bits of the position in its own way. In a real pad all `r` products have the same
layout. This file closes that gap: cross terms can be traded for products whose layouts *we* prescribe, one by one (`Pads.Deals`).

We choose the layout of a pad separately for each value of the selector bits, and merge its `r` products at that value. The cross
terms of this merging miss some selector bits, so after a constant number of repetitions they are tiny. This is the recursion on the
paper's *depth*, which we finish before we turn to generations.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset

namespace Pads
variable {R B S Pos Own Sel Small Idx : Type} [CommRing R] [Fintype B] [Fintype S] [Fintype Sel] [Fintype Small] [Fintype Idx]
  {g r n N nodes : ℕ} {p : Pads R g r B S}

/-- Take at most `nodes` cross terms, each of which reads a large `core`, with at most `N` values, and a small part of its `own`. Then `n`
pads can replace each by a sum of products `β : Idx`, for any prescribed ways `col` to deal out its own part to the factors. -/
def Deals (p : Pads R g r B S) (Pos Own Idx : Type) [Fintype Idx] (n N nodes : ℕ) : Prop :=
  ∀ (s : ℕ) (ι Core : Type) [Fintype ι] [Fintype Core], Fintype.card ι ≤ nodes → Fintype.card Core ≤ N →
    ∀ (core : ι → Pos → Core) (own : ι → Pos → Own) (col : ι → Idx → Fin g → Pos → B) (x : ι → Pos → R),
      (∀ P β ω ω', own P ω = own P ω' ↔ ∀ u, col P β u ω = col P β u ω') → (∀ P ω, x P ω ∈ p.forms s) →
      (∀ P ω ω', core P ω = core P ω' → own P ω = own P ω' → x P ω = x P ω') →
      ∃ φ : ι → Idx → Fin g → Pos → R, (∀ P β u ω, φ P β u ω ∈ p.factors (s + n) u) ∧
        (∀ P β u ω ω', core P ω = core P ω' → col P β u ω = col P β u ω' → φ P β u ω = φ P β u ω') ∧
        p.Adds s (s + n) fun ω => ∑ P, (∑ β, ∏ u, φ P β u ω - x P ω)

/-- Leaves need no products at all. -/
theorem deals_tiny [NeZero g] [Fintype Own] (tiny : nodes * N * Fintype.card Own ≤ Fintype.card B ^ g) :
    p.Deals Pos Own Idx 1 N nodes := by
  intro s ι Core _ _ few small core own _ x _ mem reads
  obtain ⟨name⟩ : Nonempty ((ι × Core) × Own ↪ (Fin g → B)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.mul_le_mul_right _ (Nat.mul_le_mul few small)).trans tiny)
  refine ⟨fun _ _ _ _ => 0, fun _ _ _ _ => zero_mem _, fun _ _ _ _ _ _ _ => rfl, ?_⟩
  refine (encrypt_tiny mem (fun P ω => name ((P, core P ω), own P ω)) fun P P' ω ω' h => ?_).congr rfl fun ω => ?_
  · obtain ⟨same, same'⟩ := Prod.mk.inj (name.injective h)
    obtain ⟨rfl, same⟩ := Prod.mk.inj same
    exact reads P ω ω' same same'
  · simp [NeZero.ne g]

/-- One more step of depth allows a core that is larger by the bits that cross terms miss. -/
theorem Deals.succ [NeZero g] (sel : Selector g r Sel Small) (slices : nodes * (Fintype.card Sel * N) ≤ Fintype.card S)
    (deeper : p.Deals Pos Own Idx n (Fintype.card Small * N) (nodes * r ^ g)) :
    p.Deals Pos Own (Sel ⊕ (Fin g → Fin r) × Idx) (n + 1) (Fintype.card Sel * N) nodes := by
  classical
  intro s ι Core _ _ few small core own col x layout mem reads
  obtain ⟨split⟩ : Nonempty (Core ↪ Sel × Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using small)
  obtain ⟨slice⟩ : Nonempty (ι × Sel × Fin N ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.mul_le_mul_right _ few).trans slices)
  -- The piece of the `i`-th product at the selector value `v`, and the cross terms between the pieces.
  let piece (P : ι) (v : Sel) (ω : Pos) (i : Fin r) (u : Fin g) : R :=
    if sel.test i u v (split (core P ω)).1 then p.entry s u i (col P (.inl v) u ω) (slice (P, v, (split (core P ω)).2)) else 0
  let cross (Q : ι × (Fin g → Fin r)) (ω : Pos) : R := ∑ v, if Constant Q.2 then 0 else ∏ u, piece Q.1 v ω (Q.2 u) u
  let cell (P : ι) (ω : Pos) := (fun u => col P (.inl (split (core P ω)).1) u ω, some (slice (P, split (core P ω))))
  have piece_mem (P v ω i u) : piece P v ω i u ∈ p.factors (s + 1) u := by
    simp only [piece]
    split_ifs
    exacts [p.entry_mem, zero_mem _]
  have expand (P ω) : ∑ v, ∏ u, ∑ i, piece P v ω i u = p.noise s (cell P ω) + ∑ w, cross (P, w) ω := by
    simp only [prod_sum_eq, sum_add_distrib]
    refine congrArg₂ _ (sum_comm.trans (sum_congr rfl fun i _ => ?_)) sum_comm
    refine (Fintype.sum_eq_single (split (core P ω)).1 fun v ne => ?_).trans
      (prod_congr rfl fun u _ => ite_eq_left ((sel.test_all i _ _).2 rfl u))
    obtain ⟨u, fails⟩ := not_forall.1 (mt (sel.test_all i _ _).1 ne)
    exact prod_eq_zero (mem_univ u) (ite_eq_right fails)
  have first := encrypt mem cell fun P P' ω ω' h => by
    obtain ⟨cols, same⟩ := Prod.mk.inj h
    obtain ⟨rfl, same⟩ := Prod.mk.inj (slice.injective (Option.some.inj same))
    rw [same] at cols
    exact reads P ω ω' (split.injective same) ((layout P _ ω ω').2 (congrFun cols))
  obtain ⟨φ, φ_mem, φ_reads, rest⟩ := deeper (s + 1) (ι × (Fin g → Fin r)) (Small × Fin N)
    (by simpa using Nat.mul_le_mul_right (r ^ g) few) (by simp)
    (fun Q ω => (sel.seen Q.2 (split (core Q.1 ω)).1, (split (core Q.1 ω)).2)) (fun Q => own Q.1)
    (fun Q β => col Q.1 (.inr (Q.2, β))) (fun Q ω => -cross Q ω) (fun Q β => layout Q.1 _)
    (fun Q ω => neg_mem <| sum_mem fun v _ => by
      split_ifs
      exacts [zero_mem _, p.prod_mem fun u => .inr (piece_mem _ _ _ _ _)])
    (fun Q ω ω' same own => congrArg Neg.neg <| sum_congr rfl fun v _ => by
      split_ifs with mixed
      · rfl
      · simp only [piece, sel.test_seen Q.2 mixed _ _ (Prod.mk.inj same).1, (Prod.mk.inj same).2, (layout Q.1 _ ω ω').1 own])
  refine ⟨fun P => Sum.elim (fun v u ω => ∑ i, piece P v ω i u) fun β => φ (P, β.1) β.2, ?_, ?_,
    (first.trans rest).congr (by omega) fun ω => ?_⟩
  · rintro P (v | β) u ω
    exacts [p.factors_mono (by omega) (sum_mem fun i _ => piece_mem P v ω i u), p.factors_mono (by omega) (φ_mem _ _ u ω)]
  · rintro P (v | β) u ω ω' same cols
    exacts [by simp only [Sum.elim_inl, piece, same, cols], φ_reads _ _ u ω ω' (by simp only [same]) cols]
  · rw [Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, expand, sum_sub_distrib, sum_neg_distrib]
    abel

theorem exists_deals_of_selector [NeZero g] [Fintype Own] (room : Fintype.card B * Fintype.card Own ≤ Fintype.card B ^ g)
    (some : 0 < r) (sel : Selector g r Sel Small) {σ : ℕ} (pos : 0 < σ)
    (saving : Fintype.card Sel = Fintype.card Small * σ) (J : ℕ)
    (leaves : nodes * (r ^ g + 1) ^ J * Fintype.card Sel ≤ Fintype.card B) (slices : Fintype.card B * σ ^ J ≤ Fintype.card S) :
    ∃ (Idx : Type) (_ : Fintype Idx), 2 ≤ Fintype.card Idx ∧ Fintype.card Idx ≤ (Fintype.card Sel + 2) * (r ^ g + 1) ^ J ∧
      p.Deals Pos Own Idx (J + 1) (Fintype.card Small * σ ^ J) nodes := by
  induction J generalizing nodes with
  | zero =>
    refine ⟨Bool, inferInstance, by simp, by simp, deals_tiny ((Nat.mul_le_mul_right _ (le_trans ?_ leaves)).trans room)⟩
    simpa [saving] using Nat.mul_le_mul_left nodes (Nat.le_mul_of_pos_right (Fintype.card Small) pos)
  | succ J ih =>
    obtain ⟨Idx, _, lower, upper, deeper⟩ := ih (nodes := nodes * r ^ g)
      (le_trans (by rw [pow_succ', ← mul_assoc]; gcongr; omega) leaves)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos J.le_succ)).trans slices)
    have one (J) : 1 ≤ (r ^ g + 1) ^ J := Nat.one_le_pow _ _ (Nat.succ_pos _)
    refine ⟨Sel ⊕ (Fin g → Fin r) × Idx, inferInstance, ?_, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact le_add_left (lower.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos some)))
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact (Nat.add_le_add ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (one J)))
        (Nat.mul_le_mul_left _ upper)).trans_eq (by ring)
    · rw [pow_succ', ← mul_assoc, ← saving]
      refine deeper.succ sel (le_trans ?_ slices)
      rw [← mul_assoc]
      exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (one _))).trans leaves)
        (Nat.pow_le_pow_right pos J.le_succ)

/-- Depth `J`, with a saving of `k` bits in each step, deals with a core of `k * J` bits. The number of products grows with `k`, and
hardly at all with `J`. -/
theorem exists_deals [NeZero g] (p : Pads R g r B S) (Pos Own : Type) [Fintype Own]
    (room : Fintype.card B * Fintype.card Own ≤ Fintype.card B ^ g) (some : 0 < r) {k J L : ℕ} (deep : J ≠ 0)
    (few : (r ^ g + 1) ^ J ≤ 2 ^ k) (hL : 4 * g ^ g * k + k + 2 + k ≤ L) (leaves : nodes * 2 ^ L ≤ Fintype.card B)
    (slices : Fintype.card B * 2 ^ (k * J) ≤ Fintype.card S) :
    ∃ (Idx : Type) (_ : Fintype Idx), 2 ≤ Fintype.card Idx ∧ Fintype.card Idx ≤ 2 ^ L ∧
      p.Deals Pos Own Idx (J + 1) (2 ^ (k * J)) nodes := by
  obtain ⟨sel⟩ := exists_selector ((Nat.le_succ _).trans ((Nat.le_self_pow deep _).trans few))
  have count : (Fintype.card (Fin (4 * g ^ g * k + k) → Bool) + 2) * (r ^ g + 1) ^ J ≤ 2 ^ L := by
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos hL)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add 2 (_ + 2) k, pow_add 2 _ 2]
    exact Nat.mul_le_mul (by have := Nat.two_pow_pos (4 * g ^ g * k + k); omega) few
  obtain ⟨Idx, _, lower, upper, deals⟩ := exists_deals_of_selector (p := p) (Pos := Pos) (nodes := nodes) room some sel
    (Nat.two_pow_pos k) (by simp [pow_add]) J
    (le_trans (by rw [mul_assoc, mul_comm (_ ^ J)]; exact Nat.mul_le_mul_left _ (le_trans (by gcongr; omega) count)) leaves)
    (by rwa [← pow_mul])
  refine ⟨Idx, _, lower, upper.trans count, fun s ι Core _ _ few small => deals s ι Core few (small.trans ?_)⟩
  rw [Fintype.card_fin, ← pow_mul]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

end Pads
end MinRankToLPN.Merging
