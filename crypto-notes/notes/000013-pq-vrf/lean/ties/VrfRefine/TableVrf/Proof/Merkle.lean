import VrfRefine.TableVrf.Proof.Words
import Vrf.Hash.Proof.Schemes
/-! The trees and paths of merkle.rs. A tree of type N is read through a family of maps to nodes: one map for a plain tree, and one
for each lane. -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash
open Common (Bytes)
variable {N ι : Type} [Inhabited N] (p : Node → Node → Node)
abbrev par (p : Node → Node → Node) : ℕ → ℕ → Node → Node → Node := fun _ _ => p

/-- The place of the first node of level l, in a tree of height h. -/
def off (h l : ℕ) : ℕ := 2 ^ (h + 1) - 2 ^ (h + 1 - l)
theorem off_zero (h : ℕ) : off h 0 = 0 := by simp [off]
theorem off_facts {h l : ℕ} (hl : l < h) : ∃ u, 2 ^ (h - l) = 2 * u ∧ 2 ^ (h - (l + 1)) = u ∧ 0 < u ∧ 2 * u ≤ 2 ^ h ∧
    off h l = 2 * 2 ^ h - 4 * u ∧ off h (l + 1) = 2 * 2 ^ h - 2 * u := by
  have e : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by rw [← pow_succ']; congr 1; omega
  refine ⟨_, e, rfl, by positivity, e ▸ Nat.pow_le_pow_right (by decide) (by omega), ?_, ?_⟩
  · rw [off, pow_succ', show h + 1 - l = h - l + 1 by omega, pow_succ', e]; omega
  · rw [off, pow_succ', show h + 1 - (l + 1) = h - l by omega, e]
theorem off_top (h : ℕ) : off h h = 2 * 2 ^ h - 2 := by rw [off, pow_succ']; simp
/-- Under each map, the tree t holds all nodes of the tree of height h over the leaves. -/
def IsTree (rd : ι → N → Node) (h : ℕ) (leaf : ι → ℕ → Node) (t : merkle.Tree N) : Prop :=
  t.nodes.val.length = 2 * 2 ^ h - 1 ∧ ∀ k, ∀ l ≤ h, ∀ i < 2 ^ (h - l), rd k t.nodes.val[off h l + i]! = nodeI (par p) (leaf k) l i
variable {p} {rd : ι → N → Node} {h : ℕ} {leaf : ι → ℕ → Node}

theorem tree_new (B : merkle.Branch N) (hB : ∀ a b, B.parent a b ⦃ y => ∀ k, rd k y = p (rd k a) (rd k b) ⦄)
    (v : alloc.vec.Vec N) (hh : h ≤ 20) (hv : v.val.length = 2 ^ h) (hl : ∀ k, ∀ i < 2 ^ h, rd k v.val[i]! = leaf k i) :
    merkle.Tree.new B v ⦃ IsTree p rd h leaf ⦄ := by
  have big := usize_big
  have : 2 ^ h ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hh
  have : 0 < 2 ^ h := by positivity
  unfold merkle.Tree.new
  step*
  subst leaves1_post
  have hp : parents.val = 2 ^ h - 1 := by simp [*]
  have loop : merkle.Tree.new_loop B ⟨0#usize, parents⟩ leaves1 ⦃ r => r.val.length = 2 ^ h + parents.val ∧
      (∀ i < 2 ^ h, r.val[i]! = leaves1.val[i]!) ∧
      ∀ k, ∀ j < parents.val, rd k r.val[2 ^ h + j]! = p (rd k r.val[2 * j]!) (rd k r.val[2 * j + 1]!) ⦄ := by
    unfold merkle.Tree.new_loop
    refine index_loop _ (fun n (r : alloc.vec.Vec N) => r.val.length = 2 ^ h + n ∧ (∀ i < 2 ^ h, r.val[i]! = leaves1.val[i]!) ∧
      ∀ k, ∀ j < n, rd k r.val[2 ^ h + j]! = p (rd k r.val[2 * j]!) (rd k r.val[2 * j + 1]!)) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
    · rintro j it it' s hj e ⟨h1, h2, h3⟩
      simp only [merkle.Tree.new_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨x, hx⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨y, hy⟩
      step with hB as ⟨z, hz⟩
      step as ⟨s', hs'⟩
      have old : ∀ i < s.val.length, s'.val[i]! = s.val[i]! := fun i hi => by
        rw [hs', getElem!_pos _ i (by simp; omega), getElem!_pos _ i hi, List.getElem_append_left]
      refine ⟨_, rfl, by simp [hs', h1]; omega, fun i hi => by rw [old i (by omega), h2 i hi], fun k i hi => ?_⟩
      rw [old (2 * i) (by omega), old (2 * i + 1) (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · rw [old _ (by omega), h3 k i c]
      · rw [← h1, hs', getElem!_pos _ _ (by simp), List.getElem_append_right le_rfl, getElem!_pos _ _ (by omega),
          getElem!_pos _ _ (by omega)]
        simp [hz, hx, hy, ha, hc, hb]
    · intro it it' s e hs
      simp only [merkle.Tree.new_loop.body, e, bind_tc_ok]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, hs⟩
  step with loop as ⟨r, h1, h2, h3⟩
  refine ⟨by dsimp only; omega, fun k l => ?_⟩
  induction l with
  | zero => intro _ i hi; rw [off_zero, Nat.zero_add, h2 i hi, hl k i hi]; rfl
  | succ l ih =>
    intro hl i hi
    obtain ⟨u, e1, e2, e3, e4, e5, e6⟩ := off_facts (show l < h by omega)
    have a := ih (by omega) (2 * i) (by omega)
    have b := ih (by omega) (2 * i + 1) (by omega)
    dsimp only at a b ⊢
    rw [nodeI_succ, ← a, ← b, show off h (l + 1) + i = 2 ^ h + (2 ^ h - 2 * u + i) by omega, h3 k _ (by omega)]
    congr 3 <;> omega
theorem tree_root (B : merkle.Branch N) {t : merkle.Tree N} (ht : IsTree p rd h leaf t) :
    merkle.Tree.root B t ⦃ y => ∀ k, rd k y = nodeI (par p) (leaf k) h 0 ⦄ := by
  have : 0 < 2 ^ h := by positivity
  have h1 := ht.1
  unfold merkle.Tree.root
  step*
  rename_i k
  rw [← ht.2 k h le_rfl 0 (by simp), off_top, getElem!_pos _ _ (by omega)]
  simp only [*]; congr 2; simp [*]; omega
theorem tree_siblings (B : merkle.Branch N) {t : merkle.Tree N} (ht : IsTree p rd h leaf t) (hh : h ≤ 20) (c : U32)
    (hc : c.val < 2 ^ h) (v : alloc.vec.Vec N) (hv : v.val.length ≤ 100) : merkle.Tree.append_siblings B t c v ⦃ r =>
      ∃ w, r.val = v.val ++ w ∧ w.length = h ∧ ∀ k, w.map (rd k) = siblingsI (par p) (leaf k) h c.val ⦄ := by
  have big := usize_big
  have : 2 ^ h ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hh
  have h1 := ht.1
  have : 0 < 2 ^ h := by positivity
  unfold merkle.Tree.append_siblings
  step as ⟨root, hr⟩
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hr : root.val = 2 * 2 ^ h - 2 := by simp [hr]; omega
  have hn : n.val = 2 ^ h := by omega
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  have hd : d.val = h := by rw [hd, U32.cast_Usize_val_eq, hb, hn, Nat.log2_two_pow]
  step as ⟨v', hv'⟩
  subst v'
  step as ⟨a, ha⟩
  have ha : a.val = c.val := ha ▸ U32.cast_Usize_val_eq c
  unfold merkle.Tree.append_siblings_loop
  refine loop.spec_decr_nat (fun x => root.val - x.2.val) (fun x => ∃ l ≤ h, x.2.val = off h l + c.val / 2 ^ l ∧ ∃ w,
    x.1.val = v.val ++ w ∧ w.length = l ∧ ∀ k, w.map (rd k) = siblingsI (par p) (leaf k) l c.val) _ _ _ ?_
    ⟨0, by omega, by simp [off_zero, ha], [], by simp, rfl, fun _ => rfl⟩
  rintro ⟨s, x⟩ ⟨l, hl, hx, w, e1, e2, e3⟩
  dsimp only at hx e1
  simp only [merkle.Tree.append_siblings_loop.body]
  rcases Nat.lt_or_eq_of_le hl with hl | rfl
  · obtain ⟨u, f1, f2, f3, f4, f5, f6⟩ := off_facts hl
    have hq : c.val / 2 ^ l < 2 * u := by
      rw [← f1, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show h - l + l = h by omega]; exact hc
    have hd : c.val / 2 ^ (l + 1) = c.val / 2 ^ l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    generalize hq' : c.val / 2 ^ l = q at *
    rw [if_pos ((UScalar.lt_equiv ..).2 (by omega))]
    step as ⟨j, hj⟩
    have hj : j.val = off h l + (q ^^^ 1) := by
      rw [hj, UScalar.val_xor, show (1#usize).val = 1 from rfl, xor_one, xor_one, hx]; split_ifs <;> omega
    have hs : q ^^^ 1 < 2 * u := by rw [xor_one]; split_ifs <;> omega
    have : s.val.length < Usize.max := by simp [e1]; omega
    step as ⟨y, hy⟩
    step as ⟨s', hs'⟩
    step as ⟨b, hb⟩
    step as ⟨x', hx'⟩
    refine ⟨⟨l + 1, hl, by omega, w ++ [y], by simp [hs', e1], by simp [e2], fun k => ?_⟩, by omega⟩
    rw [List.map_append, e3, siblingsI_eq, siblingsI_eq, List.range_succ, List.map_append, List.map_singleton, List.map_singleton,
      hq', ← ht.2 k l hl.le _ (by omega), ← hj, getElem!_pos _ _ (by omega), hy]
  · rw [off_top, Nat.div_eq_of_lt hc] at hx
    rw [if_neg ((UScalar.lt_equiv ..).not.2 (by omega))]
    exact WP.spec_ok _ |>.2 ⟨w, e1, e2, e3⟩

/-- A subtree is a tree over its own leaves, and the nodes of a level are the leaves of the tree above them. -/
theorem nodeI_sub (f : ℕ → Node) (a c l i : ℕ) (hl : l ≤ a) :
    nodeI (par p) (fun j => f (c * 2 ^ a + j)) l i = nodeI (par p) f l (c * 2 ^ (a - l) + i) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    have e : 2 ^ (a - l) = 2 * 2 ^ (a - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    rw [nodeI_succ, nodeI_succ, ih _ (by omega), ih _ (by omega), e, mul_left_comm]
    generalize c * 2 ^ (a - (l + 1)) = u
    rw [show 2 * u + 2 * i = 2 * (u + i) by ring, show 2 * u + (2 * i + 1) = 2 * (u + i) + 1 by ring]
theorem nodeI_over (f : ℕ → Node) (a l i : ℕ) : nodeI (par p) (nodeI (par p) f a) l i = nodeI (par p) f (a + l) i := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => rw [nodeI_succ, ih, ih]; rfl
theorem siblingsI_split (f : ℕ → Node) (a b c : ℕ) : siblingsI (par p) f (a + b) c =
    siblingsI (par p) (fun j => f (c / 2 ^ a * 2 ^ a + j)) a (c % 2 ^ a) ++ siblingsI (par p) (nodeI (par p) f a) b (c / 2 ^ a) := by
  simp only [siblingsI_eq, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun l hl => ?_
    have hl := List.mem_range.1 hl
    have e : 2 ^ (a - l) = 2 * 2 ^ (a - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    have e' : c / 2 ^ l = c / 2 ^ a * 2 ^ (a - l) + c % 2 ^ a / 2 ^ l := by
      conv_lhs => rw [← Nat.div_add_mod' c (2 ^ a), show 2 ^ a = 2 ^ (a - l) * 2 ^ l by rw [← pow_add]; congr 1; omega,
        ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
      rw [← pow_add, show a - l + l = a by omega]
    rw [nodeI_sub f a _ l _ hl.le, e', e, xor_one, xor_one, mul_left_comm]
    generalize c / 2 ^ a * 2 ^ (a - (l + 1)) = u, c % 2 ^ a / 2 ^ l = v
    congr 1; split_ifs <;> omega
  · refine List.map_congr_left fun l _ => ?_
    rw [Function.comp, nodeI_over, pow_add, Nat.div_div_eq_div_mul]

/-! ## Paths -/
theorem climb_spec [X : Ext] (hp : ∀ a b, X.hash_parent a b ⦃ y => full y = p (full a) (full b) ⦄) (π : Row) (c : U32)
    (x : node.Node U32) : merkle.Path.climb π c x ⦃ y => full y = climbI (par p) 0 c.val (full x) (π.val.map full) ⦄ := by
  unfold merkle.Path.climb merkle.Path.climb_loop
  refine index_loop (σ := node.Node U32 × U32) _ (fun l s => climbI (par p) l s.2.val (full s.1) ((π.val.drop l).map full) =
    climbI (par p) 0 c.val (full x) (π.val.map full)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨y, i⟩ hl e hs
    have hl : l.val < π.val.length := by simpa using hl
    rw [List.drop_eq_getElem_cons hl, List.map_cons, climbI_cons] at hs
    simp only [merkle.Path.climb_loop.body, e, bind_tc_ok, hash.parent]
    step as ⟨r, hr⟩
    split
    · step as ⟨n, hn⟩
      step with hp as ⟨z, hz⟩
      step as ⟨j, hj⟩
      exact ⟨_, rfl, by rw [← hs, if_pos (by scalar_tac), hz, hn, hj]⟩
    · step as ⟨n, hn⟩
      step with hp as ⟨z, hz⟩
      step as ⟨j, hj⟩
      exact ⟨_, rfl, by rw [← hs, if_neg (by scalar_tac), hz, hn, hj]⟩
  · rintro it it' ⟨y, i⟩ e hs
    simp only [merkle.Path.climb_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, by simpa [climbI_nil] using hs⟩
/-- A list of nodes as bytes. -/
def flat (l : List (node.Node U32)) : Bytes := (l.map full).flatMap .ofFn
theorem flat_snoc (l : List (node.Node U32)) (x : node.Node U32) : flat (l ++ [x]) = flat l ++ spell x.val := by
  simp [flat, ← ofFn_full, -List.ofFn_succ]
theorem flat_length (l : List (node.Node U32)) : (flat l).length = 32 * l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => simp [flat_snoc, ih]; omega
@[step] theorem path_read_spec (b : Slice U8) (a n : Usize) (h : a.val + 32 * n.val ≤ b.val.length) :
    merkle.Path.read b a n ⦃ r => r.val.length = n.val ∧ flat r.val = bytes ((b.val.drop a.val).take (32 * n.val)) ⦄ := by
  unfold merkle.Path.read merkle.Path.read_loop
  simp only [then_ok]
  have := b.property
  have := bytes_val
  refine index_loop _ (fun k (r : Row) => r.val.length = k ∧ flat r.val = bytes ((b.val.drop a.val).take (32 * k))) _ _ _ _
    (by simp) (by simp [flat]) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [merkle.Path.read_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨x, hx⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [*], ?_⟩
    rw [hs', flat_snoc, h2, hx, Nat.mul_succ 32, List.take_add (i := 32 * i.val), bytes_append, List.drop_drop, hv, hu, this]
  · intro it it' s e hs
    simp only [merkle.Path.read_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, hs⟩
@[step] theorem path_write_spec (π : Row) (b : Slice U8) (a : Usize) (h : a.val + 32 * π.val.length ≤ b.val.length) :
    merkle.Path.write π b a ⦃ r => r.val.length = b.val.length ∧
      bytes r.val = bytes (b.val.take a.val) ++ flat π.val ++ bytes (b.val.drop (a.val + 32 * π.val.length)) ⦄ := by
  unfold merkle.Path.write merkle.Path.write_loop
  have := b.property
  have := bytes_val
  refine index_loop _ (fun k (r : Slice U8) => r.val.length = b.val.length ∧ bytes r.val =
    bytes (b.val.take a.val) ++ flat (π.val.take k) ++ bytes (b.val.drop (a.val + 32 * k))) _ _ _ _
    (by simp) (by simp [← bytes_append, flat]) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < π.val.length := by simpa using hi
    simp only [merkle.Path.write_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    rw [this] at hu
    step as ⟨x, hx⟩
    step as ⟨s', hl, hs'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have q : (bytes (b.val.take a.val) ++ flat (π.val.take i.val)).length = v.val := by simp [flat_length]; omega
    rw [hs', bytes_take, bytes_drop, h2, List.take_left' q, ← List.drop_drop, List.drop_left' q, ← bytes_drop, List.drop_drop,
      List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, flat_snoc, ← hx]
    simp [Nat.mul_succ, Nat.add_assoc]
  · intro it it' s e hs
    simp only [merkle.Path.write_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, by simpa using hs⟩
end VrfRefine.TableVrf
