import Vrf.Ring.Cipher.Proof.Arcs
/-! # The tree on the cipher: tops, opening, hidden entries, and the pairs that the verifier reads -/
noncomputable section
namespace Vrf.Ring.HideAes
open Classical Common Common.Subgaussian Function Vrf.Vole Gadget Fintype Setup Hide
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
variable {S : Setup} {X M : Type} (a : S.Aes X M)
abbrev Cip (S : Setup) := Plant.Fam S.Seed Unit
/-- The table has the nodes and leaves of the cipher E. -/
def Grown (E : Cip S) (g : Pts S X M) : Prop :=
  (∀ σ p s, g (.node σ p s) = (E (s, ()) (a.node σ p 0), E (s, ()) (a.node σ p 1))) ∧
  ∀ σ i j s, g (.leaf σ i j s) = a.cut i fun n => E (s, ()) (a.leaf σ ⟨i, j⟩ n)
def grown (E : Cip S) : Pts S X M
  | .node σ p s => (E (s, ()) (a.node σ p 0), E (s, ()) (a.node σ p 1))
  | .leaf σ i j s => a.cut i fun n => E (s, ()) (a.leaf σ ⟨i, j⟩ n)
  | _ => Classical.arbitrary _
abbrev Shw := (Node S ⊕ S.Leaf) ⊕ Spare a
abbrev Places := (Node S ⊕ S.Leaf) ⊕ Shw a → S.Seed
abbrev Tapes := (i : Fin S.G.τ) → (Sh S X M).Tape i
def opened (X M : Type) (c : S.G.Chal) : List (Adr S) := S.tree.1.open' (hid X M c) ++ S.tree.2.open' (hid X M c)
def opens (c : S.G.Chal) (y : Shw a → S.Seed) : List S.Seed := (opened X M c).map fun b => y (.inl (pin b))
def tapes (y : Shw a → S.Seed) : Tapes (S := S) (X := X) (M := M) := fun i => a.cut i fun n => y (.inr (i, n))
def tops (c : S.G.Chal) (ω : Places a) : S.Seed × S.Seed :=
  (ω (pinC a (S.tree.1.place (hid X M c))), ω (pinC a (S.tree.2.place (hid X M c))))
def pairs : S.Point X M → List (S.Seed × S.Seed)
  | .node σ p s => [(s, a.node σ p 0), (s, a.node σ p 1)]
  | .leaf σ i j s => List.ofFn fun n => (s, a.leaf σ ⟨i, j⟩ n)
  | _ => []
def points (g : Pts S X M) (σ : S.z.Salt) (c : S.G.Chal) (o : List S.Seed) : List (S.Point X M) := trace g ((O S X M).T.regrow σ c o) ++
  (Finset.univ.filter fun x : S.Leaf => x.2 ≠ part c x.1).toList.map fun x => .leaf σ x.1 x.2 (seeds g σ c o x.1 x.2)
variable {a}
theorem grown_ok (E) : Grown a E (grown a E) := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem Grown.same {E g g'} (h : Grown a E g) (h' : Grown a E g') {σ} {z : S.Point X M} (n : z.isTree σ) : g z = g' z := by
  cases z <;> first | exact n.elim | exact (h.1 ..).trans (h'.1 ..).symm | exact (h.2 ..).trans (h'.2 ..).symm
theorem good_place (t : Tr S.P S.Leaf) (h : t.addr ∈ S.tree.1.adrs ++ S.tree.2.adrs) (hd) : GoodC (a := a) (t.place hd) :=
  fun _ e => Option.some.inj ((Tr.spot_place hd t).symm.trans e) ▸ good_of h
theorem good_one (hd) : GoodC (a := a) (S.tree.1.place hd) := good_place _ (List.mem_append_left _ S.tree.1.addr_mem) hd
theorem good_two (hd) : GoodC (a := a) (S.tree.2.place hd) := good_place _ (List.mem_append_right _ S.tree.2.addr_mem) hd
theorem tops_law (c) (φ : S.Seed × S.Seed → ℝ≥0∞) : mean (unif (Places a)) (fun ω => φ (tops a c ω)) = mean (unif _) φ := by
  have ne : pinC a (S.tree.1.place (hid X M c)) ≠ pinC a (S.tree.2.place (hid X M c)) := fun e =>
    List.disjoint_of_nodup_append (nodup_adrs (S := S)) S.tree.1.addr_mem (by
      have := congrArg Tr.spot (pinC_inj (good_one _) (good_two _) e)
      rw [Tr.spot_place, Tr.spot_place] at this
      exact Option.some.inj this ▸ S.tree.2.addr_mem)
  rw [mean_unif_update (pinC a (S.tree.1.place (hid X M c))), mean_comm, mean_unif_prod]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_unif_update (pinC a (S.tree.2.place (hid X M c))), mean_comm]
  simp only [tops, update_self, update_of_ne ne.symm, mean_const]
theorem tops_blind {c x} (h : x ∈ raw a c) (ω y) : tops a c (update ω (pinC a x.2.2) y) = tops a c ω := by
  have n := ((raw_pair c).2 x h).2
  refine congrArg₂ Prod.mk (update_of_ne (fun e => ?_) ..) (update_of_ne (fun e => ?_) ..)
  exacts [n.1 (pinC_inj (good_one _) (raw_good h).2.1 e ▸ Tr.spot_place ..), n.2 (pinC_inj (good_two _) (raw_good h).2.1 e ▸ Tr.spot_place ..)]
theorem length_opens (c y) : (opens a c y).length = Whole.size (F := S.whole X M) c := by
  rw [opens, List.length_map, opened, List.length_append, Tr.length_open, Tr.length_open]; rfl
theorem shown_law (ev : ∀ i, (unif _).map (a.cut i) = unif _) (c) (φ : List S.Seed → Tapes → ℝ≥0∞) :
    mean (unif (Shw a → S.Seed)) (fun y => φ (opens a c y) (tapes a y)) = mean (opening X M c) fun o => mean (unif _) (φ o) := by
  have tp (ψ : Tapes → ℝ≥0∞) : mean (unif (Spare a → S.Seed)) (fun b => ψ fun i => a.cut i fun n => b (i, n)) = mean (unif _) ψ := by
    have e : (unif (Fin S.G.τ → Fin (a.nb + 2) → S.Seed)).map (fun b i => a.cut i (b i)) = unif Tapes :=
      even_pi a.cut fun k => by convert ev k
    rw [← mean_unif_congr (Equiv.curry _ _ _).symm, ← e, mean_map]; rfl
  have sub : (opened X M c).Sublist (S.tree.1.adrs ++ S.tree.2.adrs) := (Tr.open_sub _ _).append (Tr.open_sub _ _)
  rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ _).symm, mean_unif_prod]
  unfold tapes
  simp only [opens, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr, tp]
  have := congrArg (mean · fun o => mean (unif _) (φ o)) (law_list (M := S.Seed) (l := (opened X M c).map pin)
    ((sub.nodup nodup_adrs).map_on fun x hx y hy => pin_inj (good_of (sub.subset hx)) (good_of (sub.subset hy)))
    (k := Whole.size (F := S.whole X M) c) (by rw [List.length_map, opened, List.length_append, Tr.length_open, Tr.length_open]; rfl))
  simp only [List.map_map, comp_def] at this
  exact (mean_map _ (fun x : Node S ⊕ S.Leaf → S.Seed => (opened X M c).map fun b => x (pin b)) fun o => mean (unif _) (φ o)).symm.trans this
variable {B : Type} [Fintype B] {κ : Count a B}
/-- If the arcs hold, the table holds the hidden entries. -/
theorem held {c σ E g} (hg : Grown a E g) {ω : Places a} (h : ∀ x ∈ raw a c,
      E (ω (.inl (pin x.1)), ()) (κ.blk ((κ.part σ).1, κ.ctr (κ.part σ).2 (pinS a x.2.1))) = ω (pinC a x.2.2)) :
    let u : (S.whole X M).Rest := fun b => ω (.inl b); let y := Whole.hidden (F := S.whole X M) σ c (opens a c fun b => ω (.inr b)) u
    y.1 = tops a c ω ∧ (∀ z v, y.2 z = some v → g z = v) ∧
      ∀ i, g (.leaf σ i (part c i) (u (.inr ⟨i, part c i⟩))) = tapes a (fun b => ω (.inr b)) i := by
  intro u y
  have hu (t : Tr S.P S.Leaf) (s : ∀ p ∈ t.nodes, p ∈ S.tree.1.nodes ++ S.tree.2.nodes) : ∀ b ∈ t.adrs, u.at b = ω (pinC a (.inl b)) := fun b m => by
    rcases b with p | x
    · have := s p (by simpa using (Tr.adrs_perm t).subset m)
      exact (dif_pos this).trans (congrArg (fun b => ω (.inl b)) (show _ = pin (.inl p) by rw [pin, dif_pos this]))
    · rfl
  have a' := Tr.explain_open (hid X M c) (fun b => ω (pinC a b)) u.at S.tree.1 (hu _ fun _ => List.mem_append_left _)
    ((S.tree.2.open' (hid X M c)).map fun b => ω (pinC a (.inr (.inl b))))
  have b := Tr.explain_open (hid X M c) (fun b => ω (pinC a b)) u.at S.tree.2 (hu _ fun _ => List.mem_append_right _) []
  simp only [List.append_nil, ← List.map_append] at a' b
  simp only [raw, List.forall_mem_append, List.forall_mem_map] at h
  have nd {p : S.P} (m : p ∈ S.tree.1.nodes ++ S.tree.2.nodes) (b : Bool) :
      κ.blk ((κ.part σ).1, κ.ctr (κ.part σ).2 (pinS a (.inl (p, b)))) = a.node σ p (if b then 1 else 0) := by
    rw [pinS, dif_pos m]; exact (κ.node σ ⟨p, m⟩ _).symm
  refine ⟨?_, fun z v e => ?_, fun i => (hg.2 ..).trans (congrArg (a.cut i) (funext fun n => ?_))⟩
  · rw [tops, ← a'.1, ← b.1, ← a'.2.1]; rfl
  · cases z with
    | node σ' p s =>
      obtain ⟨v₁, v₂⟩ := v
      obtain ⟨⟨e₁, rfl⟩, e⟩ := Option.ite_none_right_eq_some.1 e
      rw [e₁]
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e
      have m := e ▸ List.mem_append_right l₁ (List.mem_cons_self (a := (p, v₁, v₂)) (l := l₂))
      refine (hg.1 ..).trans ?_
      rcases List.mem_append.1 m with m | m
      · obtain ⟨x, x', h1, h2, rfl, rfl⟩ := a'.2.2 _ _ _ m
        have n := List.mem_append_left S.tree.2.nodes (Tr.mem_arcs _ h1).1
        rw [hu _ (fun _ => List.mem_append_left _) (.inl p) (Tr.mem_arcs _ h1).2.1]
        exact Prod.ext ((congrArg _ (nd n false).symm).trans (h.1.1 _ h1)) ((congrArg _ (nd n true).symm).trans (h.1.1 _ h2))
      · erw [a'.2.1] at m
        obtain ⟨x, x', h1, h2, rfl, rfl⟩ := b.2.2 _ _ _ m
        have n := List.mem_append_right S.tree.1.nodes (Tr.mem_arcs _ h1).1
        rw [hu _ (fun _ => List.mem_append_right _) (.inl p) (Tr.mem_arcs _ h1).2.1]
        exact Prod.ext ((congrArg _ (nd n false).symm).trans (h.1.2 _ h1)) ((congrArg _ (nd n true).symm).trans (h.1.2 _ h2))
    | _ => cases e
  · exact (congrArg _ (κ.leaf σ _ n)).trans (h.2 (i, n) (by simp))
theorem card_leaf : card S.Leaf = (S.tree.1.leaves ++ S.tree.2.leaves).length := by
  rw [← List.toFinset_card_of_nodup S.formed.1, ← Finset.card_univ]
  exact congrArg _ (Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (S.formed.2.1 x)).symm
theorem points_few (g : Pts S X M) (σ c o) : ((points g σ c o).flatMap (pairs a)).length ≤ a.blocks ∧ ∀ z ∈ points g σ c o, z.isTree σ := by
  have few : Tr.Few (fun p s => (.node σ p s : S.Point X M)) (S.tree.1.nodes ++ S.tree.2.nodes) (S.tree.1.nodes.length + S.tree.2.nodes.length)
      (trace g ((O S X M).T.regrow σ c o)) := by
    have a := Tr.few_regrow g (fun p s => (.node σ p s : S.Point X M))
      (fun p s => Vole.at' (S := Sh S X M) (R := (S.whole X M).R) (X := (S.whole X M).X) (.node σ p s)) (fun _ _ => rfl) (hid X M c)
    show Tr.Few _ _ _ (trace g (ite _ _ _))
    split
    · exact .nil ..
    · erw [trace_bind]
      refine (a _ _).append _ ?_
      split
      · erw [trace_bind]
        split <;> exact (List.append_nil _).symm ▸ a _ _
      · exact .nil ..
  refine ⟨?_, fun z m => (List.mem_append.1 m).elim (fun m => by obtain ⟨_, -, _, rfl⟩ := few.2 z m; rfl) fun m => ?_⟩
  · rw [points, List.length_flatMap, List.map_append, List.sum_append, List.map_congr_left (g := fun _ => 2) fun z m => by
      obtain ⟨_, -, _, rfl⟩ := few.2 z m; rfl, List.map_map]
    have := few.1; have u := S.tree.1.nodes_succ; have v := S.tree.2.nodes_succ
    have c := Finset.card_filter_le Finset.univ fun x : S.Leaf => x.2 ≠ part c x.1
    have e := card_leaf (S := S)
    simp only [comp_def, List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul, Aes.blocks, List.length_append, pairs,
      List.length_ofFn, Finset.card_univ] at c e ⊢
    nlinarith
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; rfl
theorem kept {E E' g g' σ c o} (h : Grown a E g) (h' : Grown a E' g')
    (e : ∀ z ∈ (points (grown a E) σ c o).flatMap (pairs a), E' (z.1, ()) z.2 = E (z.1, ()) z.2) :
    seeds g' σ c o = seeds g σ c o ∧ ∀ i j, j ≠ part c i → g' (.leaf σ i j (seeds g σ c o i j)) = g (.leaf σ i j (seeds g σ c o i j)) := by
  have one {g : Pts S X M} (n : ∀ z ∈ points (grown a E) σ c o, g z = grown a E z) : seeds g σ c o = seeds (grown a E) σ c o :=
    congrArg (Option.getD · _) (val_trace _ _ fun z m => n z (List.mem_append_left _ m))
  have u (z) (m : z ∈ points (grown a E) σ c o) : g z = grown a E z := h.same (grown_ok E) ((points_few (a := a) ..).2 z m)
  have v (z) (m : z ∈ points (grown a E) σ c o) : g' z = grown a E z := by
    have t := (points_few (a := a) ..).2 z m
    have e' := fun y (n : y ∈ pairs a z) => e y (List.mem_flatMap.2 ⟨z, m, n⟩)
    cases z with
    | node => exact (h'.1 ..).trans (Prod.ext (e' _ List.mem_cons_self) (e' _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    | leaf => exact (h'.2 ..).trans (congrArg _ (funext fun n => e' _ (List.mem_ofFn.2 ⟨n, rfl⟩)))
    | _ => exact t.elim
  refine ⟨(one v).trans (one u).symm, fun i j n => ?_⟩
  have m := List.mem_append_right (trace (grown a E) ((O S X M).T.regrow σ c o)) (List.mem_map_of_mem
    (f := fun x : S.Leaf => (.leaf σ x.1 x.2 (seeds (grown a E) σ c o x.1 x.2) : S.Point X M))
    (a := ⟨i, j⟩) (l := (Finset.univ.filter fun x : S.Leaf => x.2 ≠ part c x.1).toList) (by simpa using n))
  rw [one u]; exact (v _ m).trans (u _ m).symm
end Vrf.Ring.HideAes
