import ThresholdCircuits.Regions.Router

/-!
# The network after one stage

The new graph consists of clusters `Γ`, indexed by `O`, and the old graph covers it with the fibre `Γ × X`. We keep the
edges of one colour. The other edges lie inside the old clusters, and we contract each old cluster to one of the
vertices below it, its *host* (the paper's parent). A kept edge now runs from its host to the vertex below its old end,
its *port*, then along an edge of the new graph, and on to another host. A router takes care of the wires between hosts
and ports.

This file defines the entries of the new vertices. Its one result, `Covering.sum_terms`, is a change of variables: the
terms of the new network are those of the old one, with the terms of the routers in place of the wires.
-/

noncomputable section

-- The types of terms are long products of function types.
set_option synthInstance.maxSize 1024

namespace ThresholdCircuits.Stage

open Finset

variable {Gen Γ X O Label : Type} {keep : Gen → Prop} {B B' N : ℕ}

/-- The ends of the kept edges at a vertex. -/
abbrev Kept (keep : Gen → Prop) : Type := {g // keep g} × Bool

/-- The generators that stay inside the clusters. -/
abbrev Rest (keep : Gen → Prop) : Type := {g // ¬keep g}

/-- The old vertices: a new vertex, and a point of the fibre above it. -/
abbrev Old (Γ O X : Type) : Type := (Γ × O) × Γ × X

/-- The old vertex number `c` of the host `v` is `hosted (v, c)`. This map is its own inverse. -/
def hosted : Equiv.Perm (Old Γ O X) :=
  ⟨fun w => ((w.2.1, w.1.2), w.1.1, w.2.2), fun w => ((w.2.1, w.1.2), w.1.1, w.2.2), fun _ => rfl, fun _ => rfl⟩

/-- The two graphs, in coordinates in which the edges inside the clusters follow `step` and fix the fibre. -/
structure Covering (keep : Gen → Prop) (step : Gen → Γ → Γ) (O X : Type) where
  /-- The edges of the new graph. -/
  act : Gen → Γ × O → Γ × O
  /-- How an edge of the new graph permutes the fibre. -/
  twist : Γ × O → Gen → Γ × X → Γ × X
  act_act : ∀ g v, act g (act g v) = v
  bijective : ∀ v g, (twist v g).Bijective
  act_rest : ∀ (g : Rest keep) v, act g v = (step g v.1, v.2)
  twist_rest : ∀ (g : Rest keep) v f, twist v g f = f

/-- The edges of the old graph. -/
def Covering.above {step : Gen → Γ → Γ} (𝒞 : Covering keep step O X) (g : Gen) (w : Old Γ O X) : Old Γ O X :=
  (𝒞.act g w.1, 𝒞.twist w.1 g w.2)

/-- The strings inside a new vertex: those of the old vertices that it hosts, and those that pass through it as a
port. -/
abbrev Slot (Γ X : Type) (keep : Gen → Prop) : Type := (Γ × X) × Gen × Bool ⊕ (Γ × X) × Kept keep

/-! ## The entry of a new vertex -/

variable [Fintype Gen] [Fintype Γ] [Fintype X] [DecidablePred keep]

/-- All the kept strings that run between one host and one port. -/
def bundle (u : Γ × X → Kept keep → List (Bits N)) (a : Γ) : List (Bits N) :=
  pack fun q : X × Kept keep => u (a, q.1) q.2

/-- The hosted vertices fit together, and the kept edges carry the strings of the port. -/
def Fits (step : Gen → Γ → Γ) (twist : Gen → Γ × X → Γ × X) (x : Gen × Bool → List (Bits N))
    (z : Slot Γ X keep → List (Bits N)) : Prop :=
  (∀ q : (Γ × X) × Rest keep, z (.inl (q.1, q.2, false)) = z (.inl ((step q.2 q.1.1, q.1.2), q.2, true))) ∧
    ∀ k : Kept keep, pack (fun f => z (.inr (bif k.2 then twist k.1 f else f, k))) = x (k.1, k.2)

open Classical in
/-- The entry of the new vertex `p`, with the strings `x` on its edges, before we sum over the strings `z` inside it.
It is the product of the entries `T` of the hosted vertices and the entry of the router. -/
def merge (step : Gen → Γ → Γ) (𝓡 : Router Γ (Rest keep) N) (p : Γ) (twist : Gen → Γ × X → Γ × X)
    (T : Γ × X → (Gen × Bool → List (Bits N)) → ℤ) (o : 𝓡.Outcome) (x : Gen × Bool → List (Bits N))
    (z : Slot Γ X keep → List (Bits N)) : ℤ :=
  (if Fits step twist x z then 1 else 0) * ((∏ c, T c fun k => z (.inl (c, k))) *
    𝓡.node p o (bundle fun c (k : Kept keep) => z (.inl (c, k.1, k.2))) (bundle fun f k => z (.inr (f, k)))
      fun k => x (k.1, k.2))

/-- If an entry is not zero, then neither are its three factors. -/
theorem merge_ne_zero {step} {𝓡 : Router Γ (Rest keep) N} {p} {twist : Gen → Γ × X → Γ × X} {T o x z}
    (h : merge step 𝓡 p twist T o x z ≠ 0) :
    Fits step twist x z ∧ (∀ c, T c (fun k => z (.inl (c, k))) ≠ 0) ∧
      𝓡.node p o (bundle fun c (k : Kept keep) => z (.inl (c, k.1, k.2))) (bundle fun f k => z (.inr (f, k)))
        (fun k => x (k.1, k.2)) ≠ 0 :=
  have rest := right_ne_zero_of_mul h
  ⟨by_contra fun unfit => left_ne_zero_of_mul h (ite_eq_right unfit),
    fun c => prod_ne_zero_iff.1 (left_ne_zero_of_mul rest) c (mem_univ c), right_ne_zero_of_mul rest⟩

/-- The bundles in the cluster `o`, from the host `p` to the port `a`. -/
def bundles (u : Old Γ O X → Kept keep → Str (Bits N) B) (o : O) (p a : Γ) : List (Bits N) :=
  pack fun q : X × Kept keep => (u ((a, o), p, q.1) q.2).1

/-- There is room for all strings: `B` tokens on an old edge, `B₁` in a bundle, and `B'` on a new edge. -/
structure Room (Γ X : Type) [Fintype Γ] [Fintype X] (keep : Gen → Prop) [DecidablePred keep] (C N B B₁ B' : ℕ) :
    Prop where
  header : B < N
  bundle : Fintype.card (X × Kept keep) * (B + 1) ≤ B₁
  routed : C * (B₁ + 1) ≤ B'
  kept : Fintype.card (Γ × X) * (B + 1) ≤ B'

/-- The strings that old tiles have on the kept edges. -/
def keptStrings (keep : Gen → Prop) (x : Old Γ O X → Tile Label Gen (Bits N) B) (w : Old Γ O X) (k : Kept keep) :
    Str (Bits N) B :=
  (x w).2 (k.1, k.2)

/-- What takes the place of the wires: the strings at the ports, and a term of the router in each cluster. -/
abbrev Rerouted (𝓡 : Router Γ (Rest keep) N) (O X : Type) (B B' : ℕ) : Type :=
  Σ _ : Old Γ O X → Kept keep → Str (Bits N) B, O → Γ → Tile 𝓡.Outcome (Rest keep) (Bits N) B'

/-- A term of the old network, after the wires have been expanded. -/
abbrev OldTerm (𝓡 : Router Γ (Rest keep) N) (Label O X : Type) (B B' : ℕ) : Type :=
  (Old Γ O X → Tile Label Gen (Bits N) B) × Rerouted 𝓡 O X B B'

/-- A term of the new network, together with the strings inside its vertices. -/
abbrev NewTerm (𝓡 : Router Γ (Rest keep) N) (Label O X : Type) (B B' : ℕ) : Type :=
  (Γ × O → Tile ((Γ × X → Label) × 𝓡.Outcome) Gen (Bits N) B') × (Γ × O → Slot Γ X keep → Str (Bits N) B)

variable {step : Gen → Γ → Γ} (𝒞 : Covering keep step O X) {𝓡 : Router Γ (Rest keep) N}
  (T : Old Γ O X → Label → (Gen × Bool → List (Bits N)) → ℤ)

/-- Read an old term off a new one. -/
def back (q : NewTerm 𝓡 Label O X B B') : OldTerm 𝓡 Label O X B B' :=
  (fun w => ((q.1 (hosted w).1).1.1 (hosted w).2, fun k => q.2 (hosted w).1 (.inl ((hosted w).2, k))),
    ⟨fun w k => q.2 w.1 (.inr (w.2, k)), fun o p => ((q.1 (p, o)).1.2, fun k => (q.1 (p, o)).2 (k.1, k.2))⟩)

namespace Covering

/-! ## The change of variables -/

section Forth

omit [Fintype Gen]

variable (room : Fintype.card (Γ × X) * (B + 1) ≤ B') (q : OldTerm 𝓡 Label O X B B')

/-- The new term that belongs to an old one. A kept edge carries the packed strings of its port, and any other edge
carries the string of the router. -/
def forth : NewTerm 𝓡 Label O X B B' :=
  (fun v => ((fun c => (q.1 (hosted (v, c))).1, (q.2.2 v.2 v.1).1), fun k =>
      if h : keep k.1 then
        ⟨pack fun f => (q.2.1 (v, bif k.2 then 𝒞.twist (𝒞.act k.1 v) k.1 f else f) (⟨k.1, h⟩, k.2)).1,
          (length_pack_le _).trans room⟩
      else (q.2.2 v.2 v.1).2 (⟨k.1, h⟩, k.2)),
    fun v => Sum.elim (fun s => (q.1 (hosted (v, s.1))).2 s.2) fun s => q.2.1 (v, s.1) s.2)

theorem forth_rest (v) (g : Rest keep) (d) : ((𝒞.forth room q).1 v).2 (g, d) = (q.2.2 v.2 v.1).2 (g, d) := dite_eq_right g.2

theorem forth_kept (v) (g : {g // keep g}) (d) : (((𝒞.forth room q).1 v).2 (g, d)).1 =
    pack fun f => (q.2.1 (v, bif d then 𝒞.twist (𝒞.act g v) g f else f) (g, d)).1 :=
  congrArg Subtype.val (dite_eq_left g.2)

theorem back_forth : back (𝒞.forth room q) = q := by simp only [back, forth_rest]; rfl

/-- The new strings match if and only if the strings at the ports match, and so do those of the routers. -/
theorem matched_forth (hB : B < N) : (Matched 𝒞.act fun v k => (((𝒞.forth room q).1 v).2 k).1) ↔
    (Matched (fun g : {g // keep g} => 𝒞.above g) fun w k => (q.2.1 w k).1) ∧
      ∀ o, Matched (fun g : Rest keep => step g) fun p k => ((q.2.2 o p).2 k).1 := by
  let Agree (v : Γ × O) (g : Gen) : Prop :=
    (((𝒞.forth room q).1 v).2 (g, false)).1 = (((𝒞.forth room q).1 (𝒞.act g v)).2 (g, true)).1
  have kept (v : Γ × O) (g : {g // keep g}) :
      Agree v g ↔ ∀ f, (q.2.1 (v, f) (g, false)).1 = (q.2.1 (𝒞.above g (v, f)) (g, true)).1 := by
    dsimp only [Agree]
    rw [forth_kept, forth_kept, pack_inj hB, 𝒞.act_act]
    exact forall_congr' fun _ => Subtype.ext_iff
  have rest (v : Γ × O) (g : Rest keep) :
      Agree v g ↔ ((q.2.2 v.2 v.1).2 (g, false)).1 = ((q.2.2 v.2 (step g v.1)).2 (g, true)).1 := by
    dsimp only [Agree]
    rw [forth_rest, forth_rest, 𝒞.act_rest]
  refine ⟨fun h => ⟨fun w g => (kept w.1 g).1 (h _ _) w.2, fun o p g => (rest (p, o) g).1 (h _ _)⟩, fun h v g => ?_⟩
  by_cases hg : keep g
  exacts [(kept v ⟨g, hg⟩).2 fun _ => h.1 _ _, (rest v ⟨g, hg⟩).2 (h.2 _ _ _)]

/-- The new vertices pass their tests if and only if the old strings match inside the old clusters. -/
theorem fits_forth :
    (∀ v, Fits step (fun g => 𝒞.twist (𝒞.act g v) g) (fun k => (((𝒞.forth room q).1 v).2 k).1)
      fun k => ((𝒞.forth room q).2 v k).1) ↔
    Matched (fun g : Rest keep => 𝒞.above g) fun w k => ((q.1 w).2 (k.1, k.2)).1 := by
  simp only [Matched, above, 𝒞.act_rest, 𝒞.twist_rest]
  exact ⟨fun h w g => (h (hosted w).1).1 ((hosted w).2, g), fun h v =>
    ⟨fun s => h (hosted (v, s.1)) s.2, fun k => (𝒞.forth_kept room q v k.1 k.2).symm⟩⟩

end Forth

variable [Fintype O]

open Classical in
/-- A term of the old network, with the strings `u` in the middle of its kept edges. -/
def cutOpen (x : Old Γ O X → Tile Label Gen (Bits N) B) (u : Old Γ O X → Kept keep → Str (Bits N) B) : ℤ :=
  if (Matched (fun g : Rest keep => 𝒞.above g) fun w k => ((x w).2 (k.1, k.2)).1) ∧
      Matched (fun g : {g // keep g} => 𝒞.above g) fun w k => (u w k).1 then
    ∏ w, T w (x w).1 fun k => ((x w).2 k).1
  else 0

omit [Fintype Gen] [DecidablePred keep] in
theorem cutOpen_self (x : Old Γ O X → Tile Label Gen (Bits N) B) :
    𝒞.cutOpen T x (keptStrings keep x) = tileValue 𝒞.above T x := by
  classical
  exact if_congr ⟨fun h w g => (em (keep g)).elim (fun hg => h.2 w ⟨g, hg⟩) fun hg => h.1 w ⟨g, hg⟩,
    fun h => ⟨fun w g => h w g, fun w g => h w g⟩⟩ rfl rfl

/-- The value of an old term, in which the routers carry the kept strings from the hosts to the ports. -/
def oldValue (x : Old Γ O X → Tile Label Gen (Bits N) B) (m : Rerouted 𝓡 O X B B') : ℤ :=
  𝒞.cutOpen T x m.1 * ∏ o, 𝓡.value (step ·) (bundles (keptStrings keep x) o) (bundles m.1 o) (m.2 o)

open Classical in
/-- The value of a new term, before we sum over the strings inside the vertices. -/
def newValue (q : NewTerm 𝓡 Label O X B B') : ℤ :=
  (if Matched 𝒞.act fun v k => ((q.1 v).2 k).1 then 1 else 0) *
    ∏ v, merge step 𝓡 v.1 (fun g => 𝒞.twist (𝒞.act g v) g) (fun c => T (hosted (v, c)) ((q.1 v).1.1 c)) (q.1 v).1.2
      (fun k => ((q.1 v).2 k).1) fun k => (q.2 v k).1

variable (room : Fintype.card (Γ × X) * (B + 1) ≤ B')

/-- Every new term that is not zero belongs to an old one. -/
theorem forth_back {q : NewTerm 𝓡 Label O X B B'} (h : 𝒞.newValue T q ≠ 0) : 𝒞.forth room (back q) = q := by
  refine Prod.ext (funext fun v => Prod.ext rfl (funext fun ⟨g, d⟩ => ?_))
    (funext fun v => funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have fits := (merge_ne_zero (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) v (mem_univ v))).1
  by_cases hg : keep g
  · exact Subtype.ext ((𝒞.forth_kept room _ v ⟨g, hg⟩ d).trans (fits.2 (⟨g, hg⟩, d)))
  · exact 𝒞.forth_rest room _ v ⟨g, hg⟩ d

/-- The two have the same value. -/
theorem newValue_forth (hB : B < N) (q : OldTerm 𝓡 Label O X B B') :
    𝒞.newValue T (𝒞.forth room q) = 𝒞.oldValue T q.1 q.2 := by
  classical
  have entries :
      ∏ v, ∏ c, T (hosted (v, c)) (((𝒞.forth room q).1 v).1.1 c) (fun k => ((𝒞.forth room q).2 v (.inl (c, k))).1) =
        ∏ w, T w (q.1 w).1 fun k => ((q.1 w).2 k).1 := by
    rw [← Equiv.prod_comp hosted, Fintype.prod_prod_type (α₂ := Γ × X)]; rfl
  simp only [oldValue, Router.value, tileValue, cutOpen]
  simp only [newValue, merge, prod_mul_distrib, Fintype.prod_ite_zero, prod_const_one, 𝒞.matched_forth room q hB,
    fits_forth, entries, forth_rest]
  rw [Fintype.prod_prod_type_right (α₂ := O)]
  split_ifs <;> first | (simp only [mul_zero, zero_mul]; done) | (simp only [one_mul]; rfl) | tauto

variable [DecidableEq Gen] [DecidableEq Γ] [DecidableEq X]

variable (𝓡 B) in
/-- The entry of a new vertex. Its label consists of the labels of the hosted vertices and the outcome of the router. -/
def entry (v : Γ × O) (d : (Γ × X → Label) × 𝓡.Outcome) (x : Gen × Bool → List (Bits N)) : ℤ :=
  ∑ z : Slot Γ X keep → Str (Bits N) B,
    merge step 𝓡 v.1 (fun g => 𝒞.twist (𝒞.act g v) g) (fun c => T (hosted (v, c)) (d.1 c)) d.2 x fun k => (z k).1

include room in
/-- **The terms of the new network are those of the old one,** with the terms of the routers in place of wires. The
weight `φ` may depend on the old labels and on the outcomes. -/
theorem sum_terms [DecidableEq O] [Fintype Label] (hB : B < N) (φ : (Old Γ O X → Label) → (Γ × O → 𝓡.Outcome) → ℝ) :
    ∑ x : Γ × O → Tile ((Γ × X → Label) × 𝓡.Outcome) Gen (Bits N) B',
        φ (fun w => (x (hosted w).1).1.1 (hosted w).2) (fun v => (x v).1.2) * tileValue 𝒞.act (𝒞.entry B 𝓡 T) x =
      ∑ x, ∑ m : Rerouted 𝓡 O X B B', φ (fun w => (x w).1) (fun v => (m.2 v.2 v.1).1) * 𝒞.oldValue T x m := by
  have expand (x : Γ × O → Tile ((Γ × X → Label) × 𝓡.Outcome) Gen (Bits N) B') :
      tileValue 𝒞.act (𝒞.entry B 𝓡 T) x = ∑ z, 𝒞.newValue (B := B) T (x, z) := by
    simp only [newValue, tileValue, entry, Fintype.prod_sum]
    split_ifs <;> simp
  simp only [expand, Int.cast_sum, mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (𝒞.forth room) (Function.LeftInverse.injective (𝒞.back_forth room)) _ _
    (fun q hq => ?_) fun q => congrArg (_ * Int.cast ·) (𝒞.newValue_forth T room hB q).symm).symm
  exact mul_eq_zero_of_right _ (Int.cast_eq_zero.2 (by_contra fun ne => hq ⟨_, 𝒞.forth_back T room ne⟩))

end Covering

end ThresholdCircuits.Stage
