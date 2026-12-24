import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Solvency of certified writes. W writes, C credits; V w = writes that w sees, K w = credits that w claims. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WriteSolvency
open Finset
variable {W C : Type} [DecidableEq W] [DecidableEq C]
def Checks (S : Finset W) (V : W → Finset W) (K : W → Finset C) (o : W → ℕ) (v : C → ℕ) : Prop :=
  ∀ w ∈ S, 0 < o w → ∑ x ∈ S ∩ V w, o x ≤ ∑ c ∈ K w, v c
def Safe (S : Finset W) (V : W → Finset W) (K : W → Finset C) : Prop :=
  ∀ o v, Checks S V K o v → ∑ x ∈ S, o x ≤ ∑ c ∈ S.biUnion K, v c
/-- every nonempty set of claimants of one credit has a member seen by all -/
def Bot (S : Finset W) (V : W → Finset W) (K : W → Finset C) : Prop :=
  ∀ c, ∀ A ⊆ S, A.Nonempty → (∀ w ∈ A, c ∈ K w) → ∃ b ∈ A, ∀ w ∈ A, b ∈ V w
/-- every nonempty set of claimants of one credit has a member that sees all of them (no blind cycle) -/
def Top (S : Finset W) (V : W → Finset W) (K : W → Finset C) : Prop :=
  ∀ c, ∀ A ⊆ S, A.Nonempty → (∀ w ∈ A, c ∈ K w) → ∃ t ∈ A, ∀ x ∈ A, x ∈ V t
theorem dec {α} [DecidableEq α] (f : α → ℕ) (a : α) (h : 0 < f a) (s : Finset α) :
    ∑ x ∈ s, Function.update f a (f a - 1) x + (if a ∈ s then 1 else 0) = ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [if_pos ha, sum_update_of_mem ha, ← add_sum_erase s f ha, sdiff_singleton_eq_erase]; omega
  · rw [if_neg ha, sum_update_of_notMem ha]; rfl
theorem eat {S : Finset W} {V : W → Finset W} {K : W → Finset C} (hr : ∀ w ∈ S, w ∈ V w) (hb : Bot S V K) : Safe S V K := by
  intro o v
  induction h : ∑ x ∈ S, o x generalizing o v with
  | zero => intro _; omega
  | succ n ih =>
    intro hc
    obtain ⟨w, hw, hp⟩ : ∃ w ∈ S, o w ≠ 0 := exists_ne_zero_of_sum_ne_zero (by omega)
    have h1 : o w ≤ ∑ x ∈ S ∩ V w, o x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_inter.2 ⟨hw, hr w hw⟩)
    have h2 := hc w hw (by omega)
    obtain ⟨c, hcK, hv⟩ : ∃ c ∈ K w, v c ≠ 0 := exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨b, hbA, hbot⟩ := hb c (S.filter fun x => c ∈ K x ∧ 0 < o x) (filter_subset _ _)
      ⟨w, mem_filter.2 ⟨hw, hcK, by omega⟩⟩ (fun x hx => (mem_filter.1 hx).2.1)
    obtain ⟨hbS, _, hbo⟩ := mem_filter.1 hbA
    have hv' : 0 < v c := by omega
    have e1 := dec o b hbo S
    have e2 := dec v c hv' (S.biUnion K)
    rw [if_pos hbS] at e1
    rw [if_pos (mem_biUnion.2 ⟨w, hw, hcK⟩)] at e2
    have := ih (Function.update o b (o b - 1)) (Function.update v c (v c - 1)) (by omega) (by
      intro x hx hpos
      have hox : 0 < o x := by
        by_cases e : x = b
        · subst e; exact hbo
        · rwa [Function.update_of_ne e] at hpos
      have a1 := dec o b hbo (S ∩ V x)
      have a2 := dec v c hv' (K x)
      have a3 := hc x hx hox
      by_cases hk : c ∈ K x
      · rw [if_pos (mem_inter.2 ⟨hbS, hbot x (mem_filter.2 ⟨hx, hk, hox⟩)⟩)] at a1
        rw [if_pos hk] at a2; omega
      · rw [if_neg hk] at a2; omega)
    omega
theorem top_bot {S : Finset W} {V : W → Finset W} {K : W → Finset C} (ht : Top S V K) : Bot S V K := by
  intro c A
  induction h : A.card generalizing A with
  | zero => intro _ hn; have := hn.card_pos; omega
  | succ n ih =>
    intro hA hn hc
    obtain ⟨t, htA, hs⟩ := ht c A hA hn hc
    by_cases he : (A.erase t).Nonempty
    · obtain ⟨b, hb, hs'⟩ := ih (A.erase t) (by rw [card_erase_of_mem htA]; omega) ((erase_subset _ _).trans hA) he
        (fun w hw => hc w (mem_of_mem_erase hw))
      refine ⟨b, mem_of_mem_erase hb, fun w hw => ?_⟩
      by_cases e : w = t
      · subst e; exact hs b (mem_of_mem_erase hb)
      · exact hs' w (mem_erase.2 ⟨e, hw⟩)
    · refine ⟨t, htA, fun w hw => ?_⟩
      have : w = t := by
        by_contra e; exact he ⟨w, mem_erase.2 ⟨e, hw⟩⟩
      subst this; exact hs w hw
/-- converse: a set A of claimants of one credit in which no member sees all pays out |A| against a claimed value of |A|-1 -/
theorem mint {S : Finset W} {V : W → Finset W} {K : W → Finset C} (hs : Safe S V K) : Top S V K := by
  intro c A hA hn hc
  by_contra hno
  push Not at hno
  have so : ∀ B : Finset W, ∑ x ∈ B, (if x ∈ A then 1 else 0) = (B ∩ A).card := by
    intro B; rw [sum_ite_mem]; simp
  have sv : ∀ B : Finset C, c ∈ B → ∑ x ∈ B, (if x = c then A.card - 1 else 0) = A.card - 1 := by
    intro B hB; rw [sum_ite_eq' B c]; simp [hB]
  have := hs (fun x => if x ∈ A then 1 else 0) (fun x => if x = c then A.card - 1 else 0) (by
    intro w _ hp
    have hwA : w ∈ A := by by_contra e; simp [e] at hp
    obtain ⟨x, hx, hxV⟩ := hno w hwA
    rw [so, sv _ (hc w hwA), ← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    simp only [mem_inter] at hy
    exact mem_erase.2 ⟨fun e => hxV (e ▸ hy.1.2), hy.2⟩)
  obtain ⟨w, hw⟩ := hn
  rw [so, sv _ (mem_biUnion.2 ⟨w, hA hw, hc w hw⟩), inter_eq_right.2 hA] at this
  have := card_pos.2 ⟨w, hw⟩
  omega
/-- With checks only on writes of positive outflow, a set is solvent iff it has no blind cycle -/
theorem polarity {S : Finset W} {V : W → Finset W} {K : W → Finset C} (hr : ∀ w ∈ S, w ∈ V w) : Safe S V K ↔ Top S V K :=
  ⟨mint, fun h => eat hr (top_bot h)⟩
/-- one rank PER CREDIT suffices; ranks of different credits are unrelated -/
theorem of_rank {S : Finset W} {V : W → Finset W} {K : W → Finset C} (rk : C → W → ℕ)
    (h : ∀ c, ∀ w ∈ S, ∀ x ∈ S, c ∈ K w → c ∈ K x → rk c x ≤ rk c w → x ∈ V w) : Top S V K := by
  intro c A hA hn hc
  obtain ⟨t, ht, hm⟩ := exists_max_image A (rk c) hn
  exact ⟨t, ht, fun x hx => h c t (hA ht) x (hA hx) (hc t ht) (hc x hx) (hm x hx)⟩
/-- pair criterion: exact when seeing is causal (respects a time) -/
theorem pair_causal {S : Finset W} {V : W → Finset W} {K : W → Finset C} (hr : ∀ w ∈ S, w ∈ V w) (tm : W → ℕ)
    (hc : ∀ w ∈ S, ∀ x ∈ V w, x ≠ w → tm x < tm w) :
    Safe S V K ↔ ∀ c, ∀ w ∈ S, ∀ x ∈ S, c ∈ K w → c ∈ K x → x ∈ V w ∨ w ∈ V x := by
  rw [polarity hr]
  constructor
  · intro h c w hw x hx a b
    obtain ⟨t, ht, hs⟩ := h c {w, x} (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption) (by simp)
      (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
    simp at ht
    rcases ht with rfl | rfl
    · exact .inl (hs x (by simp))
    · exact .inr (hs w (by simp))
  · intro h
    refine of_rank (fun _ => tm) fun c w hw x hx a b hle => ?_
    rcases h c w hw x hx a b with e | e
    · exact e
    · by_cases q : w = x
      · subst q; exact e
      · have := hc x hx w e q; omega
/-- the pair criterion fails without causality: rock-paper-scissors seeing on ONE credit mints -/
theorem rps_mints : ¬ Safe (univ : Finset (Fin 3)) (fun w => {w, w+1}) (fun _ => ({()} : Finset Unit)) := by
  intro h
  obtain ⟨t, _, hs⟩ := mint h () univ (by simp) (by simp) (by simp)
  revert t; decide
/-- the same cyclic seeing over THREE credits (not serialisable) is solvent -/
theorem rps_safe : Safe (univ : Finset (Fin 3)) (fun w => {w, w+1}) (fun w => ({w, w+1} : Finset (Fin 3))) :=
  (polarity (by decide)).2 (of_rank (fun c w => if w = c then 0 else 1) (by decide))

/-! Logs, certificates, cycles. src c = emitter of credit c (none = mint), a function of the credit id. -/
structure Cert (W C : Type) where (w : W) (V : Finset W) (K : Finset C)
structure Sys (L W C : Type) where
  le : L → L → Prop
  valid : L → Cert W C → Prop
  stable : ∀ {l l' a}, le l l' → valid l a → valid l' a
  src : C → Option W
  val : C → ℕ
  outflow : W → ℕ
  emits : W → Finset C
  emits_src : ∀ w c, c ∈ emits w ↔ src c = some w
variable {L : Type}
def Sys.out (s : Sys L W C) (w : W) : ℕ := s.outflow w + ∑ c ∈ s.emits w, s.val c
/-- post-fixed point: premises may point anywhere in S, cycles included -/
def Sys.Closed (s : Sys L W C) (l : L) (S : Finset W) : Prop :=
  ∀ w ∈ S, ∃ a, s.valid l a ∧ a.w = w ∧ ∀ c ∈ a.K, ∀ x, s.src c = some x → x ∈ S
/-- what a valid certificate guarantees: its write lies in V, and every certified part of V pays out at most the value of K -/
def Sys.Sound (s : Sys L W C) (l : L) : Prop :=
  ∀ a, s.valid l a → a.w ∈ a.V ∧ ∀ B ⊆ a.V, (∀ x ∈ B, ∃ b, s.valid l b ∧ b.w = x) → ∑ x ∈ B, s.out x ≤ ∑ c ∈ a.K, s.val c
def Sys.Lin (s : Sys L W C) (l : L) : Prop :=
  ∀ (f : W → Cert W C) (S : Finset W), (∀ w ∈ S, s.valid l (f w) ∧ (f w).w = w) → Top S (fun w => (f w).V) (fun w => (f w).K)
theorem closed_union (s : Sys L W C) {l1 l2 l S1 S2} (h1 : s.le l1 l) (h2 : s.le l2 l) (c1 : s.Closed l1 S1) (c2 : s.Closed l2 S2) :
    s.Closed l (S1 ∪ S2) := by
  intro w hw
  rcases mem_union.1 hw with h | h
  · obtain ⟨a, v, e, f⟩ := c1 w h; exact ⟨a, s.stable h1 v, e, fun c hc x hx => mem_union_left _ (f c hc x hx)⟩
  · obtain ⟨a, v, e, f⟩ := c2 w h; exact ⟨a, s.stable h2 v, e, fun c hc x hx => mem_union_right _ (f c hc x hx)⟩
theorem gfp (s : Sys L W C) (l : L) (U : Finset W) : ∃ G ⊆ U, s.Closed l G ∧ ∀ S ⊆ U, s.Closed l S → S ⊆ G := by
  classical
  refine ⟨U.filter fun w => ∃ S ⊆ U, s.Closed l S ∧ w ∈ S, filter_subset _ _, ?_, fun S a b w hw => mem_filter.2 ⟨a hw, S, a, b, hw⟩⟩
  intro w hw
  obtain ⟨S, hU, hS, hwS⟩ := (mem_filter.1 hw).2
  obtain ⟨a, v, e, f⟩ := hS w hwS
  exact ⟨a, v, e, fun c hc x hx => mem_filter.2 ⟨hU (f c hc x hx), S, hU, hS, f c hc x hx⟩⟩
/-- Every closed set of a sound log with no blind cycle (Lin) is solvent; M = any set holding all mints -/
theorem closed_solvent (s : Sys L W C) {l S} (hs : s.Sound l) (hl : s.Lin l) (hc : s.Closed l S)
    (M : Finset C) (hM : ∀ c, s.src c = none → s.val c ≠ 0 → c ∈ M) : ∑ w ∈ S, s.outflow w ≤ ∑ c ∈ M, s.val c := by
  classical
  have : ∀ w, ∃ a : Cert W C, w ∈ S → s.valid l a ∧ a.w = w ∧ ∀ c ∈ a.K, ∀ x, s.src c = some x → x ∈ S := by
    intro w
    by_cases h : w ∈ S
    · obtain ⟨a, ha⟩ := hc w h; exact ⟨a, fun _ => ha⟩
    · exact ⟨⟨w, ∅, ∅⟩, fun h' => absurd h' h⟩
  choose f hf using this
  have hsafe := (polarity (S := S) (V := fun w => (f w).V) (K := fun w => (f w).K)
    (fun w hw => by have := (hs _ (hf w hw).1).1; rwa [(hf w hw).2.1] at this)).2
    (hl f S fun w hw => ⟨(hf w hw).1, (hf w hw).2.1⟩) s.out s.val (fun w hw _ =>
      (hs _ (hf w hw).1).2 _ inter_subset_right fun x hx => ⟨f x, (hf x (mem_inter.1 hx).1).1, (hf x (mem_inter.1 hx).1).2.1⟩)
  have e1 : ∑ c ∈ S.biUnion s.emits, s.val c = ∑ w ∈ S, ∑ c ∈ s.emits w, s.val c := by
    apply sum_biUnion
    intro a _ b _ hab
    refine disjoint_left.2 fun c h1 h2 => hab ?_
    rw [s.emits_src] at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  have e2 : ∑ c ∈ S.biUnion (fun w => (f w).K), s.val c ≤ ∑ c ∈ M ∪ S.biUnion s.emits, s.val c := by
    apply sum_le_sum_of_ne_zero
    intro c hc' hv
    obtain ⟨w, hw, hk⟩ := mem_biUnion.1 hc'
    cases h : s.src c with
    | none => exact mem_union_left _ (hM c h hv)
    | some x => exact mem_union_right _ (mem_biUnion.2 ⟨x, (hf w hw).2.2 c hk x h, (s.emits_src x c).2 h⟩)
  have e3 := sum_union_inter (s₁ := M) (s₂ := S.biUnion s.emits) (f := s.val)
  simp only [Sys.out, sum_add_distrib] at hsafe
  omega
/-- Proposition 1: if a rule derives each statement from itself, the set {x} is closed -/
theorem load_mints {F : Type} (rule : List F → F → Prop) (load : ∀ x, rule [x] x) (x : F) :
    ∀ y ∈ ({x} : Set F), ∃ b, rule b y ∧ ∀ z ∈ b, z ∈ ({x} : Set F) :=
  fun y hy => ⟨[y], load y, by simpa using hy⟩

/-- netting: each party counts ALL its out-edges and SOME in-edges addressed to it; on any graph the payouts sum to at most the deposits -/
theorem deal {I E : Type} [DecidableEq I] [DecidableEq E] (N : Finset I) (outs ins : I → Finset E) (frm tgt : E → I) (v : E → ℕ) (D Pay : I → ℕ)
    (ho : ∀ i ∈ N, ∀ e ∈ outs i, frm e = i) (hi : ∀ i ∈ N, ∀ e ∈ ins i, tgt e = i ∧ frm e ∈ N ∧ e ∈ outs (frm e))
    (h : ∀ i ∈ N, Pay i + ∑ e ∈ outs i, v e ≤ D i + ∑ e ∈ ins i, v e) : ∑ i ∈ N, Pay i ≤ ∑ i ∈ N, D i := by
  have s := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib] at s
  have e1 : ∑ e ∈ N.biUnion outs, v e = ∑ i ∈ N, ∑ e ∈ outs i, v e := sum_biUnion fun a ha b hb hab =>
    disjoint_left.2 fun e h1 h2 => hab ((ho a ha e h1).symm.trans (ho b hb e h2))
  have e2 : ∑ e ∈ N.biUnion ins, v e = ∑ i ∈ N, ∑ e ∈ ins i, v e := sum_biUnion fun a ha b hb hab =>
    disjoint_left.2 fun e h1 h2 => hab ((hi a ha e h1).1.symm.trans (hi b hb e h2).1)
  have e3 : ∑ e ∈ N.biUnion ins, v e ≤ ∑ e ∈ N.biUnion outs, v e := sum_le_sum_of_subset fun e he => by
    obtain ⟨i, a, b⟩ := mem_biUnion.1 he
    exact mem_biUnion.2 ⟨frm e, (hi i a e b).2.1, (hi i a e b).2.2⟩
  omega
/-- at most k+1 mutually blind writes under the pairwise rule max + k * min ≤ B: their outflows sum to at most B -/
theorem region {I : Type} [DecidableEq I] (N : Finset I) (o : I → ℕ) (k B : ℕ) (hk : N.card ≤ k + 1) (h0 : ∀ i ∈ N, o i ≤ B)
    (h : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → o j ≤ o i → o i + k * o j ≤ B) : ∑ i ∈ N, o i ≤ B := by
  rcases N.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨a, ha, hm⟩ := exists_max_image N o hn
  rw [← add_sum_erase N o ha]
  rcases (N.erase a).eq_empty_or_nonempty with e | hn'
  · rw [e]; simpa using h0 a ha
  obtain ⟨b, hb, hm'⟩ := exists_max_image (N.erase a) o hn'
  have := sum_le_card_nsmul _ _ _ hm'
  rw [card_erase_of_mem ha] at this
  replace this : ∑ x ∈ N.erase a, o x ≤ (N.card - 1) * o b := by simpa using this
  have h2 := h a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm (hm b (mem_of_mem_erase hb))
  have : (N.card - 1) * o b ≤ k * o b := Nat.mul_le_mul_right _ (by omega)
  omega
/-- A write that must exclude each of m mutually compatible writes shows at least m keys -/
theorem keys {I T : Type} [DecidableEq I] [DecidableEq T] (N : Finset I) (tag : I → Finset T) (big : Finset T)
    (hd : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → Disjoint (tag i) (tag j)) (hx : ∀ i ∈ N, ¬ Disjoint big (tag i)) : N.card ≤ big.card := by
  have : ∀ i : N, ∃ t, t ∈ big ∧ t ∈ tag i := fun i => not_disjoint_iff.1 (hx i i.2)
  choose f hf using this
  rw [← card_attach]
  refine card_le_card_of_injOn f (fun i _ => (hf i).1) fun i _ j _ e => ?_
  by_contra n
  exact disjoint_left.1 (hd i i.2 j j.2 fun q => n (Subtype.ext q)) (hf i).2 (e ▸ (hf j).2)
/-! All checks in force -/
def SafeAll (S : Finset W) (V : W → Finset W) (K : W → Finset C) : Prop :=
  ∀ (o : W → ℕ) (v : C → ℕ), (∀ w ∈ S, ∑ x ∈ S ∩ V w, o x ≤ ∑ c ∈ K w, v c) → ∑ x ∈ S, o x ≤ ∑ c ∈ S.biUnion K, v c
/-- Theorem 1, (a) iff (b): every subset is solvent iff every nonempty set of claimants of one credit has a top -/
theorem hereditary {S : Finset W} {V : W → Finset W} {K : W → Finset C} (hr : ∀ w ∈ S, w ∈ V w) :
    (∀ A ⊆ S, SafeAll A V K) ↔ Top S V K := by
  constructor
  · intro h
    refine mint fun o v hc => ?_
    have e : ∑ x ∈ S.filter (fun x => o x ≠ 0), o x = ∑ x ∈ S, o x := sum_filter_ne_zero S
    have := h (S.filter fun x => o x ≠ 0) (filter_subset _ _) o v (fun w hw =>
      (sum_le_sum_of_subset (inter_subset_inter (filter_subset _ _) (Subset.refl _))).trans
        (hc w (mem_filter.1 hw).1 (Nat.pos_of_ne_zero (mem_filter.1 hw).2)))
    rw [e] at this
    exact this.trans (sum_le_sum_of_subset (biUnion_subset_biUnion_of_subset_left K (filter_subset _ _)))
  · intro h A hA o v hc
    exact (polarity fun w hw => hr w (hA hw)).2 (fun c B hB => h c B (hB.trans hA)) o v fun w hw _ => hc w hw
/-- a fractional kernel (weights l/N) makes ONE set solvent -/
theorem kernel {S : Finset W} {V : W → Finset W} {K : W → Finset C} (l : W → ℕ) (N : ℕ) (hN : 0 < N)
    (cov : ∀ x ∈ S, N ≤ ∑ w ∈ S, if x ∈ V w then l w else 0) (pack : ∀ c, (∑ w ∈ S, if c ∈ K w then l w else 0) ≤ N) : SafeAll S V K := by
  intro o v hc
  apply Nat.le_of_mul_le_mul_left _ hN
  calc N * ∑ x ∈ S, o x = ∑ x ∈ S, N * o x := mul_sum _ _ _
    _ ≤ ∑ x ∈ S, ∑ w ∈ S, (if x ∈ V w then l w * o x else 0) := sum_le_sum fun x hx => by
        refine (Nat.mul_le_mul_right _ (cov x hx)).trans (le_of_eq ?_)
        rw [sum_mul]; exact sum_congr rfl fun w _ => by split_ifs <;> simp
    _ = ∑ w ∈ S, l w * ∑ x ∈ S ∩ V w, o x := by
        rw [sum_comm]; exact sum_congr rfl fun w _ => by rw [sum_ite_mem, mul_sum]
    _ ≤ ∑ w ∈ S, l w * ∑ c ∈ K w, v c := sum_le_sum fun w hw => Nat.mul_le_mul_left _ (hc w hw)
    _ = ∑ w ∈ S, ∑ c ∈ S.biUnion K, (if c ∈ K w then l w * v c else 0) := sum_congr rfl fun w hw => by
        rw [sum_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem K hw), mul_sum]
    _ ≤ ∑ c ∈ S.biUnion K, N * v c := by
        rw [sum_comm]; refine sum_le_sum fun c _ => le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (pack c))
        rw [sum_mul]; exact sum_congr rfl fun w _ => by split_ifs <;> simp
    _ = N * ∑ c ∈ S.biUnion K, v c := (mul_sum _ _ _).symm
/-- Cover: 0 and 2 claim one credit and are mutually blind; 1 sees 0 and claims another; causal, and every prefix is solvent -/
theorem cover (n : Fin 3) : SafeAll (univ.filter (· ≤ n)) (fun w => if w = 1 then {0, 1} else {w}) (fun w => ({decide (w = 1)} : Finset Bool)) :=
  kernel (fun w => if w = 0 ∧ n ≠ 0 then 0 else 1) 1 (by decide) (by revert n; decide) (by revert n; decide)
/-- y last (seen by nobody else), blind to x on credit c, whoever sees x claims c: this prefix mints -/
theorem prefix_mints {S : Finset W} {V : W → Finset W} {K : W → Finset C} {x y : W} {c : C} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (cy : c ∈ K y) (blind : x ∉ V y) (last : ∀ w ∈ S, y ∈ V w → w = y) (mono : ∀ w ∈ S, x ∈ V w → c ∈ K w) : ¬ SafeAll S V K := by
  intro h
  have so : ∀ B : Finset W, ∑ z ∈ B, ((if z = x then 1 else 0) + (if z = y then 1 else 0)) = (if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) := by
    intro B; rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  have sv : ∀ B : Finset C, ∑ z ∈ B, (if z = c then 1 else 0) = (if c ∈ B then 1 else 0) := fun B => sum_ite_eq' _ _ _
  have := h (fun z => (if z = x then 1 else 0) + (if z = y then 1 else 0)) (fun z => if z = c then 1 else 0) (by
    intro w hw
    rw [so, sv]
    by_cases a : y ∈ V w
    · have := last w hw a; subst this; simp [blind, cy]; split_ifs <;> omega
    · by_cases b : x ∈ V w
      · simp [a, mono w hw b]; split_ifs <;> omega
      · simp [a, b])
  rw [so, sv, if_pos hx, if_pos hy] at this
  split_ifs at this <;> omega
#print axioms hereditary
#print axioms kernel
#print axioms cover
#print axioms prefix_mints
#print axioms polarity
#print axioms pair_causal
#print axioms rps_mints
#print axioms rps_safe
#print axioms closed_solvent
#print axioms gfp
#print axioms deal
#print axioms region
#print axioms keys
end WriteSolvency
