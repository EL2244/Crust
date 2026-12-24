import VrfRefine.Rotatable.Proof.TreeRuns
import VrfRefine.Rotatable.Proof.Loops
/-! # The crate's tree -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Vrf.Vole.Gadget Classical Rust

def wd (x : U128) : Word 128 := ⟨x.val, x.hBounds⟩
theorem word_val (x : U128) : word 128 x.val = wd x := Fin.ext (Nat.mod_eq_of_lt x.hBounds)
@[step] theorem hidden_index_spec (c : U128) (i : Usize) (h : i.val < 11) :
    vole.tree.hidden_index c i ⦃ r => r.val = c.val / 2 ^ (11 * i.val) % 2048 ⦄ := by
  unfold vole.tree.hidden_index
  simp only [global_simps]
  step*
  have e : i2.val = 2048 := by scalar_tac
  have : i3.val < 2048 := by rw [i3_post, e]; omega
  have := usize_big
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), i3_post, i1_post, i_post, e, Nat.shiftRight_eq_div_pow, mul_comm]
@[step] theorem leaf_node_spec (i j : Usize) (h : i.val < 11) (hj : j.val < 2048) :
    vole.tree.leaf_node i j ⦃ r => r.val = 22528 + 11 * j.val + i.val ⦄ := by
  unfold vole.tree.leaf_node
  simp only [global_simps]
  step*
theorem mark_spec (m : alloc.vec.Vec Bool) (q : Usize) (hm : m.val.length = 45056) (hq : q.val < 45056) :
    vole.tree.copath_loop0_loop0 m q ⦃ r => r.val.length = 45056 ∧
      ∀ p, 0 < p → p < 45056 → (r.val[p]! = true ↔ m.val[p]! = true ∨ ∃ k, q.val / 2 ^ k = p) ⦄ := by
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.1.val.length = 45056 ∧ (∃ n, x.2.val = q.val / 2 ^ n ∧
    ∀ p, 0 < p → p < 45056 → (x.1.val[p]! = true ↔ m.val[p]! = true ∨ ∃ k < n, q.val / 2 ^ k = p))) _ _ _ ?_
    ⟨hm, 0, by simp, by simp⟩
  rintro ⟨v, a⟩ ⟨h1, n, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  have : a.val ≤ q.val := h2 ▸ Nat.div_le_self ..
  unfold vole.tree.copath_loop0_loop0.body
  split
  · step*
    refine ⟨by simp [*], ⟨n + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, ← h2]; assumption, fun p p0 p1 => ?_⟩, by scalar_tac⟩
    simp only [*, alloc.vec.Vec.set_val_eq]
    by_cases e : p = q.val / 2 ^ n
    · rw [List.set_getElem!_eq _ _ _ _ (by omega)]
      exact iff_of_true rfl (.inr ⟨n, by omega, e.symm⟩)
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), h3 p p0 p1]
      refine or_congr_right ⟨fun ⟨k, l, e⟩ => ⟨k, by omega, e⟩, fun ⟨k, l, e'⟩ => ⟨k, ?_, e'⟩⟩
      by_contra; exact e (by rw [← e', show k = n by omega])
  · simp only [WP.spec_ok]
    refine ⟨h1, fun p p0 p1 => (h3 p p0 p1).trans (or_congr_right ⟨fun ⟨k, _, e⟩ => ⟨k, e⟩, fun ⟨k, e⟩ => ⟨k, ?_, e⟩⟩)⟩
    by_contra c
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← h2, show a.val = 0 by scalar_tac] at e
    simp at e; omega
@[step] theorem copath_spec (c : U128) : vole.tree.copath c ⦃ r => nats r.val = copath (bits spotNo c.val) ⦄ := by
  unfold vole.tree.copath
  simp only [global_simps]
  step as ⟨n, hn⟩
  step as ⟨m, hm, hm'⟩
  have marks : vole.tree.copath_loop0 ⟨0#usize, 11#usize⟩ c m ⦃ r => r.val.length = 45056 ∧
      ∀ p, 0 < p → p < 45056 → (r.val[p]! = true ↔ OnPath (bits spotNo c.val) p) ⦄ := by
    refine index_loop _ (fun k (v : alloc.vec.Vec Bool) => v.val.length = 45056 ∧ ∀ p, 0 < p → p < 45056 → (v.val[p]! = true ↔
      ∃ i : Fin 11, i.val < k ∧ ∃ l, leafNode i (index (part (bits spotNo c.val : G.Chal) i)) / 2 ^ l = p)) _ _ _ _ (by simp)
      ⟨hm'.trans hn, fun p _ h => by rw [hm, replicate_get _ _ _ (by omega)]; simp⟩ ?_ ?_
    · rintro i it it' v hi e ⟨h1, h2⟩
      simp only [vole.tree.copath_loop0.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨q, hq⟩
      step with mark_spec as ⟨w, w1, w2⟩
      refine ⟨_, rfl, w1, fun p p0 p1 => ?_⟩
      have : q.val = leafNode ⟨i.val, hi⟩ (index (part (bits spotNo c.val : G.Chal) (⟨i.val, hi⟩ : Fin 11))) := by
        rw [index_part, leafNode, hq, hj]
      rw [w2 p p0 p1, h2 p p0 p1, this]
      refine ⟨?_, fun ⟨a, l, e⟩ => ?_⟩
      · rintro (⟨a, l, e⟩ | e); exacts [⟨a, by omega, e⟩, ⟨_, by simp, e⟩]
      · by_cases d : a.val < i.val
        · exact .inl ⟨a, d, e⟩
        · obtain rfl : a = ⟨i.val, hi⟩ := Fin.ext (by simp; omega)
          exact .inr e
    · rintro it it' v e ⟨h1, h2⟩
      simp only [vole.tree.copath_loop0.body, e, bind_tc_ok, WP.spec_ok]
      exact ⟨_, rfl, h1, fun p p0 p1 => (h2 p p0 p1).trans ⟨fun ⟨i, _, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩⟩
  step with marks as ⟨v, v1, v2⟩
  step as ⟨n', hn'⟩
  refine index_loop _ (fun k (w : alloc.vec.Vec Usize) => 2 ≤ k ∧ w.val.length ≤ k ∧ nats w.val = (List.range' 2 (k - 2)).filter fun p =>
    OnPath (bits spotNo c.val) (p / 2) ∧ ¬ OnPath (bits spotNo c.val) p) _ _ _ _ (by scalar_tac) ⟨by simp, by simp, by simp [nats]⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h0, h1, h2⟩
    have := usize_big
    simp only [vole.tree.copath_loop1.body, e, bind_tc_ok]
    have a1 := v2 (i.val / 2) (by omega) (by omega)
    have a2 := v2 i.val (by omega) (by omega)
    have r : List.range' 2 (i.val + 1 - 2) = List.range' 2 (i.val - 2) ++ [i.val] := by
      rw [show i.val + 1 - 2 = i.val - 2 + 1 by omega, List.range'_concat]; congr 2; omega
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    have b1 : b = true ↔ OnPath (bits spotNo c.val) (i.val / 2) := by rw [← a1, hb, ← hj, getElem!_pos v.val j.val (by omega)]
    split
    · step as ⟨b', hb'⟩
      have b2 : b' = true ↔ OnPath (bits spotNo c.val) i.val := by rw [← a2, hb', getElem!_pos v.val i.val (by omega)]
      split
      · exact ⟨_, rfl, by omega, by omega, by rw [r, List.filter_append, h2]; simp [b2.1 ‹_›]⟩
      · step as ⟨w', hw⟩
        refine ⟨_, rfl, by omega, by rw [hw]; simp; omega, ?_⟩
        rw [r, List.filter_append, ← h2, hw]; simp [nats, b1.1 ‹_›, b2.not.1 ‹_›]
    · exact ⟨_, rfl, by omega, by omega, by rw [r, List.filter_append, h2]; simp [b1.not.1 ‹_›]⟩
  · rintro it it' w e ⟨h0, h1, h2⟩
    simp only [vole.tree.copath_loop1.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, by rw [h2, hn']; rfl⟩

variable {cap : ℕ} {g : Table cap} [X : Ext]
omit X in
theorem children_val (σ : Word 128) (p : ℕ) (s : Word 128) : val g (Form.children σ p s) =
    (word 128 (out g (.tree σ p s) 0 128), word 128 (out g (.tree σ p s) 128 128)) := by
  simp only [Form.children, val_map, val_H]
  rw [word_field, field_out g _ 256 128 128 le_rfl, ← field_out g _ 256 0 128 (by omega), ← word_field]; simp
/-- The seeds that the vector holds. -/
def seedsOf (t : List (Option U128)) (p : ℕ) : Option (Word 128) := t[p]!.map wd
theorem grow_spec (hX : Computes X g) (σ : U128) (nodes : Slice Usize) (seeds : Slice U128)
    (hl : nodes.val.length ≤ seeds.val.length) (hn : ∀ q ∈ nats nodes.val, q < 45056) (nd : (nats nodes.val).Nodup)
    (U : ℕ → Prop) (up : ∀ p, U p → U (p / 2)) (free : ∀ p, U p → p ∉ nats nodes.val) :
    vole.tree.grow σ nodes seeds ⦃ t => t.val.length = 45056 ∧ Closed g (wd σ) (seedsOf t.val) ∧
      (∀ p, U p → seedsOf t.val p = none) ∧
      ∀ q ∈ nats nodes.val, q < 2 ∨ U (q / 2) → seedsOf t.val q = some (wd seeds.val[(nats nodes.val).idxOf q]!) ⦄ := by
  unfold vole.tree.grow
  simp only [global_simps]
  step as ⟨n, hn'⟩
  step with alloc.vec.from_elem_spec (core.option.Option.Insts.CoreCloneClone core.clone.CloneU128) none n rfl as ⟨m, hm, hm'⟩
  have start : vole.tree.grow_loop0 ⟨0#usize, nodes.len⟩ nodes seeds m ⦃ r => r.val.length = 45056 ∧
      ∀ p, seedsOf r.val p = if p ∈ nats nodes.val then some (wd seeds.val[(nats nodes.val).idxOf p]!) else none ⦄ := by
    refine index_loop _ (fun k (v : alloc.vec.Vec (Option U128)) => v.val.length = 45056 ∧ ∀ p, seedsOf v.val p =
      if p ∈ (nats nodes.val).take k then some (wd seeds.val[(nats nodes.val).idxOf p]!) else none) _ _ _ _ (by simp)
      ⟨hm'.trans hn', fun p => by rw [seedsOf, hm, replicate_none]; simp⟩ ?_ ?_
    · rintro i it it' v hi e ⟨h1, h2⟩
      have hi' : i.val < (nats nodes.val).length := by simpa [nats] using hi
      have := hn _ (List.getElem_mem hi')
      simp only [vole.tree.grow_loop0.body, e, bind_tc_ok]
      step as ⟨s, hs⟩
      step as ⟨q, hq⟩
      have qe : q.val = (nats nodes.val)[i.val] := by simp [nats, hq]
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [*], fun p => ?_⟩
      rw [List.take_succ_eq_append_getElem hi', ← qe]
      simp only [hb, alloc.vec.Vec.set_val_eq, seedsOf, List.mem_append, List.mem_singleton]
      by_cases d : p = q.val
      · rw [List.set_getElem!_eq _ _ _ _ (by omega), if_pos (.inr d), d, qe, nd.idxOf_getElem, hs]
        simp [getElem!_pos seeds.val i.val (by scalar_tac)]
      · rw [List.set_getElem!_ne _ _ _ _ (by omega)]; simpa [d, seedsOf] using h2 p
    · rintro it it' v e ⟨h1, h2⟩
      simp only [vole.tree.grow_loop0.body, e, bind_tc_ok, WP.spec_ok]
      exact ⟨_, rfl, h1, by simpa [List.take_of_length_le, nats] using h2⟩
  step with start as ⟨v, v1, v2⟩
  refine index_loop _ (fun k (t : alloc.vec.Vec (Option U128)) => 0 < k ∧ t.val.length = 45056 ∧ (∀ p s, 0 < p → p < k → seedsOf t.val p = some s →
      seedsOf t.val (2 * p) = some (val g (Form.children (wd σ) p s)).1 ∧
      seedsOf t.val (2 * p + 1) = some (val g (Form.children (wd σ) p s)).2) ∧ (∀ p, U p → seedsOf t.val p = none) ∧
      ∀ q ∈ nats nodes.val, q < 2 ∨ U (q / 2) → seedsOf t.val q = some (wd seeds.val[(nats nodes.val).idxOf q]!)) _ _ _ _
      (by simp) ⟨by simp, v1, fun p s a b => by simp at b; omega, fun p u => by rw [v2, if_neg (free p u)],
        fun q m _ => by rw [v2, if_pos m]⟩ ?_ ?_
  · rintro i it it' t hi e ⟨h0, h1, h2, h3, h4⟩
    have := usize_big
    have hi : i.val < 22528 := hi
    simp only [vole.tree.grow_loop1.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    have so : seedsOf t.val i.val = o.map wd := by simp [seedsOf, ho, getElem!_pos t.val i.val (by omega)]
    cases o with
    | none =>
      refine ⟨_, rfl, by omega, h1, fun p s a b d => ?_, h3, h4⟩
      by_cases c : p = i.val
      · rw [c, so] at d; cases d
      · exact h2 p s a (by omega) d
    | some s =>
      dsimp only [hash.tree]
      step with hX.tree σ i s as ⟨k, hk⟩
      step as ⟨k0, e0⟩; step as ⟨a, ha⟩; step as ⟨_, b0, _, hb0⟩; step as ⟨k1, e1⟩; step as ⟨a', ha'⟩
      step as ⟨a2, ha2⟩
      have : (b0 (some k0)).val.length = 45056 := by simp [hb0, h1]
      step as ⟨_, b1, _, hb1⟩
      have kv : val g (Form.children (wd σ) i.val (wd s)) = (wd k0, wd k1) := by
        have l : k.val = [k0, k1] := by
          rw [e0, e1]; exact List.ext_getElem (by simp) fun | 0, _, _ => rfl | 1, _, _ => rfl | n + 2, h, _ => by simp at h
        simp only [l, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk
        rw [children_val, ← word_val k0, ← word_val k1, hk.1, hk.2]; rfl
      have new : ∀ p, seedsOf (b1 (some k1)).val p = if p = 2 * i.val + 1 then some (wd k1) else
          if p = 2 * i.val then some (wd k0) else seedsOf t.val p := fun p => by
        simp only [hb1, hb0, alloc.vec.Vec.set_val_eq, seedsOf]
        split_ifs
        · rw [List.set_getElem!_eq _ _ _ _ (by simp; omega)]; rfl
        · rw [List.set_getElem!_ne _ _ _ _ (by omega), List.set_getElem!_eq _ _ _ _ (by omega)]; rfl
        · rw [List.set_getElem!_ne _ _ _ _ (by omega), List.set_getElem!_ne _ _ _ _ (by omega)]
      have nu : ¬ U i.val := fun u => by simp [h3 _ u] at so
      refine ⟨_, rfl, by omega, by simp [*], fun p s' p0 b d => ?_, fun p u => ?_, fun q m u => ?_⟩
      · rw [new, if_neg (by omega), if_neg (by omega)] at d
        by_cases c : p = i.val
        · subst c; obtain rfl : wd s = s' := by simpa [so] using d
          simp [new, kv]
        · simp only [new]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact h2 p s' p0 (by omega) d
      · have := up p u
        rw [new, if_neg, if_neg, h3 p u] <;> rintro rfl
        exacts [nu (by simpa using this), nu (by rwa [show (2 * i.val + 1) / 2 = i.val by omega] at this)]
      · rw [new, if_neg, if_neg, h4 q m u] <;> rintro rfl <;> rcases u with u | u
        exacts [by omega, nu (by simpa using u), by omega, nu (by rwa [show (2 * i.val + 1) / 2 = i.val by omega] at u)]
  · rintro it it' t e ⟨_, h1, h2, h3, h4⟩
    simp only [vole.tree.grow_loop1.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, h1, h2, h3, h4⟩
end VrfRefine.Rotatable
