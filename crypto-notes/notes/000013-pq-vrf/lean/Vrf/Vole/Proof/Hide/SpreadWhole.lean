import Vrf.Vole.Proof.Hide.Spread
import Vrf.Vole.Proof.Hide.VeilWhole
/-! # The points of a proof on one tree are spread -/
noncomputable section
namespace Vrf.Vole
open Classical Common Function Gadget Shape Vrf.Ahead
open scoped ENNReal
namespace Tr
variable {P ι : Type} (hid : ι → Prop)
/-- The addresses and the nodes inside the opened subtrees. -/
def deep : Tr P ι → List (P ⊕ ι)
  | leaf _ => []
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then (node p l r).under else l.deep ++ r.deep
def inner : Tr P ι → List (Kid P ι)
  | leaf _ => []
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then (node p l r).kids else l.inner ++ r.inner
local instance (priority := high) : BEq (P ⊕ ι) := instBEqOfDecidableEq
theorem dark_deep (t : Tr P ι) : ((t.dark hid ++ t.cover hid) ++ t.deep hid).Subperm (t.addr :: t.under) := by
  refine List.subperm_ext_iff.2 fun a m => ?_
  clear m
  induction t with
  | leaf x => rw [dark, cover]; split <;> simp [addr, under, deep]
  | node p l r hl hr =>
    rw [dark, cover, deep]
    split <;> simp only [under, addr, List.count_append, List.count_cons, List.cons_append, List.count_nil] at * <;> omega
theorem inner_keys (t : Tr P ι) : (t.inner hid).map Prod.fst = t.lit hid := by
  induction t with
  | leaf x => rfl
  | node p l r hl hr => rw [inner, lit]; split <;> simp only [kids_keys, List.map_append, *]
theorem inner_deep (t : Tr P ι) : ∀ k ∈ t.inner hid, k ∈ t.kids ∧ k.2.1 ∈ t.deep hid ∧ k.2.2 ∈ t.deep hid := by
  induction t with
  | leaf x => simp [inner]
  | node p l r hl hr =>
    rw [inner, deep]; split
    · exact fun k m => ⟨m, kids_under _ k m⟩
    · simp only [kids, List.cons_append, List.mem_append, List.mem_cons]; grind
end Tr
namespace Whole
open Tr
variable {F : Whole} (c : F.G.Chal)
def regrow (σ : F.z.Salt) (o : List F.Seed) : Prog F.Z F.V (Option (F.G.Leaves F.Seed)) := F.T.regrow σ c o
theorem spots_regrow (σ o) : Spots isKid uses (regrow c σ o) {i | F.emb i ∈ F.tree.1.under ++ F.tree.2.under} := by
  simp only [regrow, T, wholeTree]
  split
  · trivial
  refine spots_seq _ under_nodup.2.2.1 (Tr.spots_regrow _ _ _ (reads σ (List.subset_append_left ..)) under_nodup.1 _) fun y => ?_
  split
  · refine spots_last (Tr.spots_regrow _ _ _ (reads σ (List.subset_append_right ..)) under_nodup.2.1 _) fun y => ?_
    split <;> trivial
  · trivial
theorem only_lit (σ o) : Only (fun z => ∃ p s, z = .node σ p s ∧ p ∈ F.tree.1.lit (hid c) ++ F.tree.2.lit (hid c)) (regrow c σ o) :=
  only_ite (fun _ => trivial) fun _ => only_bind (only_regrow _ _
    (fun p m s => only_node ⟨_, _, rfl, List.mem_append_left _ m⟩) _) fun y => by
      split
      · refine only_bind (only_regrow _ _ (fun p m s => only_node ⟨_, _, rfl, List.mem_append_right _ m⟩) _) fun y => ?_
        split <;> trivial
      · trivial
theorem lit_deep {p} (h : p ∈ F.tree.1.lit (hid c) ++ F.tree.2.lit (hid c)) :
    ∃ k ∈ F.kids, k.1 = p ∧ ∀ a, a = k.2.1 ∨ a = k.2.2 → a ∈ F.all ∧ a ∉ dark c ++ cover c := by
  have sub : ((dark c ++ cover c) ++ (F.tree.1.deep (hid c) ++ F.tree.2.deep (hid c))).Subperm F.all :=
    (List.Perm.subperm (Multiset.coe_eq_coe.1 (by simp only [dark, cover, ← Multiset.coe_add]; ac_rfl))).trans
      ((dark_deep (hid c) _).append (dark_deep (hid c) _))
  have n : ((dark c ++ cover c) ++ (F.tree.1.deep (hid c) ++ F.tree.2.deep (hid c))).Nodup := by
    obtain ⟨l, p, s⟩ := sub
    exact p.nodup_iff.1 (s.nodup all_nodup)
  have key (a) (m : a ∈ F.tree.1.deep (hid c) ++ F.tree.2.deep (hid c)) : a ∈ F.all ∧ a ∉ dark c ++ cover c :=
    ⟨sub.subset (List.mem_append_right _ m), fun m' => (List.nodup_append.1 n).2.2 a m' a m rfl⟩
  rw [← inner_keys, ← inner_keys, ← List.map_append] at h
  obtain ⟨k, m, rfl⟩ := List.mem_map.1 h
  rcases List.mem_append.1 m with m | m <;> obtain ⟨a, b, d⟩ := inner_deep _ _ k m
  · exact ⟨k, List.mem_append_left _ a, rfl, by rintro _ (rfl | rfl) <;> exact key _ (List.mem_append_left _ ‹_›)⟩
  · exact ⟨k, List.mem_append_right _ a, rfl, by rintro _ (rfl | rfl) <;> exact key _ (List.mem_append_right _ ‹_›)⟩
theorem inTree_eq {σ w z} {u x : F.Rest} (h : ∀ a ∈ dark c, u.at a = x.at a) :
    F.veil.inTree σ w c ((cover c).map x.at) u z = F.veil.inTree σ w c ((cover c).map x.at) x z := by
  have (i : Fin F.G.τ) : u (.inr ⟨i, part c i⟩) = x (.inr ⟨i, part c i⟩) := h _ (leaf_dark c i)
  simp only [Veil.inTree, veil, hidden_eq c σ h, hidden_eq c σ (u := x) fun _ _ => rfl, this]
theorem regrow_table (h : size c ≤ F.cap) (σ) (x : F.Rest) : ∃ s, val (table x) (regrow c σ ((cover c).map x.at)) = some s ∧
    ∀ i j, j ≠ part c i → s i j = x.at (.inr ⟨i, j⟩) := by
  have a := (congrArg (val (table x)) (reveal_short c h σ (tops x.at) 0)).trans
    (reveal_eq c fun k m => keeps x σ k ((way_sub c).subset m)).1
  obtain ⟨s, hs, hs'⟩ := correct.opens _ σ _ 0 c _ a
  refine ⟨s, hs, fun i j n => (hs' i j n).trans ?_⟩
  simp only [T, wholeTree, val_bind, val_pure, tops, (grow_eq _ fun k m => keeps x σ k (List.mem_append_left _ m)).1,
    (grow_eq _ fun k m => keeps x σ k (List.mem_append_right _ m)).1, ← List.map_append]
  rw [(lookup_mem (by simpa [comp_def] using F.formed.1)).2 (List.mem_map_of_mem (f := fun y => (y, x.at (.inr y))) (F.formed.2.1 ⟨i, j⟩))]; rfl
theorem regrow_seeds (σ) (x : F.Rest) {z} (h : called (table x) (regrow c σ ((cover c).map x.at)) z) :
    ∃ p, p ∈ F.tree.1.nodes ++ F.tree.2.nodes ∧ z = .node σ p (x.at (.inl p)) := by
  obtain ⟨⟨_, _, k, m, e⟩, -⟩ := (spots_regrow c σ _).only.called h
  suffices ∃ p, z = .node σ p (x.at (.inl p)) by
    obtain ⟨p, rfl⟩ := this
    cases e; exact ⟨_, by simpa [kids, kids_keys] using List.mem_map_of_mem (f := Prod.fst) m, rfl⟩
  have kl : Keeps (F.node σ) (table x) x.at F.tree.1.kids := fun k m => keeps x σ k (List.mem_append_left _ m)
  have kr : Keeps (F.node σ) (table x) x.at F.tree.2.kids := fun k m => keeps x σ k (List.mem_append_right _ m)
  have := val_regrow (table x) (F.node σ) (hid c) F.tree.1 (x.at F.tree.1.addr) ((F.tree.2.cover (hid c)).map x.at)
  rw [(Tr.reveal_eq _ _ fun k m => kl k ((Tr.way_sub ..).subset m)).1] at this
  simp only [regrow, T, wholeTree, called_ite] at h
  split at h
  · exact h.elim
  rcases (called_bind ..).1 h with h | h
  · exact (regrow_called (hid c) _ kl _ (by rw [← List.map_append]; exact h)).imp fun _ => (called_call _).1
  · rw [show val (table x) (F.tree.1.regrow (F.node σ) (fun x => x.2 = part c x.1) ((cover c).map x.at)) = _ from
      (by rw [← List.map_append] at this; exact this :
        val (table x) (F.tree.1.regrow (F.node σ) (hid c) ((cover c).map x.at)) = some (_, (F.tree.2.cover (hid c)).map x.at))] at h
    rcases (called_bind ..).1 h with h | h
    · exact (regrow_called (hid c) _ kr [] (by rw [List.append_nil]; exact h)).imp fun _ => (called_call _).1
    · split at h <;> exact h.elim
theorem merge_step (σ w z) {x y p : F.Rest} (hx : ∀ a ∈ F.all, a ∈ dark c ++ cover c → p.at a = x.at a)
    (hy : ∀ a ∈ F.all, a ∉ dark c ++ cover c → p.at a = y.at a) (H : Prop → Option (F.G.Leaves F.Seed) × Tab F.V → ℝ≥0∞) :
    H (F.veil.inTree σ w c ((cover c).map x.at) x z)
        (val (table y) (regrow c σ ((cover c).map x.at)), noted (table y) (regrow c σ ((cover c).map x.at)) fun _ => none) =
      H (F.veil.inTree σ w c ((cover c).map p.at) p z)
        (val (table p) (regrow c σ ((cover c).map p.at)), noted (table p) (regrow c σ ((cover c).map p.at)) fun _ => none) := by
  have e (a) (m : a ∈ dark c ++ cover c) : x.at a = p.at a := (hx a ((dark_cover c).subset m) m).symm
  have e' : ∀ z, (∃ p s, z = .node σ p s ∧ p ∈ F.tree.1.lit (hid c) ++ F.tree.2.lit (hid c)) → table y z = table p z := by
    rintro _ ⟨_, s, rfl, m⟩
    obtain ⟨k, m', rfl, h⟩ := lit_deep c m
    rw [table_kid _ σ s m', table_kid _ σ s m', hy _ (h _ (.inl rfl)).1 (h _ (.inl rfl)).2, hy _ (h _ (.inr rfl)).1 (h _ (.inr rfl)).2]
  rw [List.map_congr_left fun a m => e a (List.mem_append_right _ m), inTree_eq c fun a m => e a (List.mem_append_left _ m),
    (only_lit c σ _).val_eq e']
  congr 2; funext z
  simp only [noted, ← (only_lit c σ _).called_iff e']
  split
  · next h => rw [e' z ((only_lit c σ _).called h)]
  · rfl
theorem spread (F : Whole) (used : ∀ e, F.G.g e ≠ 0) {ε : ℝ≥0∞} (h₁ : 2 / 2 ^ Fintype.card F.Tail ≤ ε)
    (h₂ : (Fintype.card F.Seed : ℝ≥0∞)⁻¹ ≤ ε) : F.veil.Spread ε := by
  refine F.veil.spread_of (ε' := (2 ^ Fintype.card F.Tail)⁻¹) h₁ fun σ w c hc => ⟨F.Rest, inferInstance, inferInstance,
    fun x => F.veil.inTree σ w c ((cover c).map x.at) x, fun x => (val (table x) (regrow c σ ((cover c).map x.at))).getD default,
    fun x => noted (table x) (regrow c σ ((cover c).map x.at)) fun _ => none, fun z H => ?_, fun x z h => ?_,
    fun _ _ _ _ => F.veil.not_label, fun z => ?_, fun hidden fix k l => mean_le _ fun x _ => ?_⟩
  · refine (mean_map (unif (Fin (size c) → F.Seed)) List.ofFn fun o => mean (unif F.Rest) fun u =>
      mean (lawWith (ro Pt.law) (regrow c σ o) fun _ => none) (H (F.veil.inTree σ w c o u z))).trans ?_
    simp only [spots_law (spots_regrow c σ _), ← U_eq]
    rw [open_merge c (fun o u => mean (U F.Rest) fun y => H (F.veil.inTree σ w c o u z)
      (val (table y) (regrow c σ o), noted (table y) (regrow c σ o) fun _ => none)) fun u x h => by rw [inTree_eq c (off_cover c h)],
      U_merge {i | F.emb i ∉ dark c ++ cover c} (fun x y : F.Rest => H (F.veil.inTree σ w c ((cover c).map x.at) x z)
        (val (table y) (regrow c σ ((cover c).map x.at)), noted (table y) (regrow c σ ((cover c).map x.at)) fun _ => none))
        fun x y => ?_]
    · refine congrArg _ (funext fun x => ?_)
      obtain ⟨s, hs, -⟩ := regrow_table c hc σ x
      simp only [hs, Option.getD_some]
    · exact merge_step c σ w z (fun a m n => (at_mix (· ∉ dark c ++ cover c) x y m).trans (if_neg (not_not.2 n)))
        (fun a m n => (at_mix (· ∉ dark c ++ cover c) x y m).trans (if_pos n)) H
  · obtain ⟨p, -, e⟩ := regrow_seeds c σ x (by simpa [noted_ne] using h)
    exact ⟨_, _, e⟩
  · refine le_trans (mean_ind_mono _ fun x _ h => ?_) ((F.seed_share σ z).trans h₂)
    rcases h with h | h | ⟨i, j, n, h⟩
    · exact .inl (regrow_seeds c σ x (by simpa [noted_ne] using h))
    · exact F.inTree_seed h
    · obtain ⟨s, hs, hs'⟩ := regrow_table c hc σ x
      exact .inr ⟨i, j, by rw [h]; simp only [hs, Option.getD_some, hs' i j n]⟩
  · refine (U_shift (M := Bits F.Tail) _ (fun b => ?_) l).trans_le (by simp [Nat.card_eq_fintype_card])
    obtain ⟨p, hp⟩ := exists_one (used k)
    let j : Idx (F.G.n p.1.1) := update (part c p.1.1) p.1.2 (c p + 1)
    let D : F.Leaf → Bits F.Tail := Pi.single ⟨_, j⟩ b
    let sh (τ : F.S.Raw) : F.S.Raw := fun x => ((τ x).1, (τ x).2.1 + D x, (τ x).2.2)
    have inv : Involutive sh := fun τ => funext fun x => by simp only [sh, add_assoc, add_self2, add_zero]
    refine ⟨inv.toPerm, fun τ => (label_shift (fun i j => Sum.elim 0 (D ⟨i, j⟩)) (fun i j n => ?_) fix k).trans (congrArg _ ?_)⟩
    · funext a; cases a <;> simp [share, tapes, n, sh]
    · rw [Finset.sum_eq_single p, Finset.sum_eq_single j]
      · funext a; simp [hp, D]
      · intro j' _ n; funext a; cases a <;> simp [D, Pi.single_apply, n]
      · simp [j]
      · rintro ⟨⟨i, t⟩, h⟩ - n
        rw [Finset.sum_eq_zero, smul_zero]
        intro j' hj
        have : (⟨i, j'⟩ : F.Leaf) ≠ ⟨_, j⟩ := fun e => by
          obtain rfl : i = p.1.1 := congrArg Sigma.fst e
          obtain rfl : j' = j := eq_of_heq (Sigma.mk.inj e).2
          have : t ≠ p.1.2 := fun e => n (by subst e; rfl)
          simp [j, update_of_ne this, part, cutAt, spot, join, h] at hj
        funext a; cases a <;> simp [D, Pi.single_apply, this]
      · simp
end Whole
end Vrf.Vole
