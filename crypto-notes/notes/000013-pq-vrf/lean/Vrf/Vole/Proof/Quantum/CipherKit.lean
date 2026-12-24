import Vrf.Vole.Proof.Quantum.CipherWorld
import Vrf.Vole.Proof.Quantum.CipherTrace
import Vrf.Vole.Proof.Quantum.Gaps
/-! # One slot: the prover on the planted cipher sends the simulated proof -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Qrom Late Nizk Fintype
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
attribute [local implicit_reducible] hashed hashedFaker
theorem even_pi {ι : Type} [Fintype ι] {A : ι → Type} {B : Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] {j : Fintype ((k : ι) → A k)}
    {_ : Fintype B} [Nonempty B] {j' : Fintype (ι → B)} (f : ∀ k, B → A k) (h : ∀ k, (unif B).map (f k) = unif _) :
    (unif (ι → B)).map (fun b k => f k (b k)) = unif _ := by
  rw [← pi_unifs (A := fun _ => B), ← pi_map _ f]; exact (congrArg pi (funext h)).trans pi_unifs
@[reducible] instance Ciphered.way (F : Ciphered) : F.toCipherTree.Way :=
  ⟨.plain, F.C, F.script, rfl, runsI (S := F.S) (X := F.X), runsJ (S := F.S) (X := F.X) F.script,
    running_ok (S := F.S) (X := F.X) .plain F.script, running_plain (S := F.S) (X := F.X) .plain F.script, fun i _ => .of_ne (S := F.S) i⟩
namespace CipherTree
variable (F : CipherTree) [F.Way]
theorem salt_eq (g s r) : F.kit.salt g s r = F.name (s, r) := by
  unfold Kit.salt Kit.O hashed; simp only [F.direct]; rfl
abbrev Tb := Tab (S := F.S) F.X F.R
def at' (d : F.A × F.B) (E : F.Cip) (g : F.Tb) : F.Tb := F.merge (fun _ => d) E g
/-- The opened seeds, the hidden tapes and the tops that the places of a slot give. -/
def opened (c : F.G.Chal) : List F.Adr := F.tree.1.open' (Whole.hid c) ++ F.tree.2.open' (Whole.hid c)
def conv (w : F.Show) : F.kit.Drawn × F.kit.T.Tops × Kit.Tapes1 F.S :=
  ((w.1, (F.kit.found w.1).map fun y => (y.1, y.2, (F.opened y.2).map fun a => w.2 (.inl a))), (default : F.Seed × F.Seed),
    fun i => F.cut i fun n => w.2 (.inr (i, n)))
def hidden (P : F.Plan) (x : F.Leaf) : Prop := ∃ c ∈ F.chal P, Whole.hid c x
def tops (P : F.Plan) (ω : F.Coord → F.Seed) : F.Seed × F.Seed := (ω (F.tree.1.place (F.hidden P)), ω (F.tree.2.place (F.hidden P)))
variable {F}
theorem chal_eq (P) : F.chal P = (F.kit.found P).map (·.2) := rfl
theorem hidden_eq {P i c} (h : F.kit.found P = some (i, c)) : F.hidden P = Whole.hid c := by
  funext x; simp [hidden, chal_eq, h]
omit [F.Way] in
theorem merge_at {sh E g σ} {z : F.Pts} (h : ∀ σ', z.isTree σ' → σ' = σ) : F.merge sh E g z = F.at' (sh σ) E g z := by
  cases z <;> first | rfl | (obtain rfl := h _ rfl; rfl)
theorem merge_mine {sh E g σ} (z : F.Pts) (h : F.kit.Mine σ z ∨ z.isLast) : F.merge sh E g z = F.at' (sh σ) E g z :=
  merge_at fun σ' t => by
    rcases h with (h | h | h) | h
    · exact Option.some.inj ((Kit.under_of (.inl t)).symm.trans (Kit.under_of (.inl h)))
    · exact Option.some.inj ((Kit.under_of (.inl t)).symm.trans (Kit.under_of (.inr h)))
    · have := F.kit.chain.sub _ _ h
      cases z <;> first | exact this.elim | exact t.elim
    · cases z <;> first | exact h.elim | exact t.elim
omit [F.Way] in
theorem nodup_opened (c) : (F.opened c).Nodup := ((Tr.open_sub _ _).append (Tr.open_sub _ _)).nodup nodup_adrs
variable [Fintype F.P]
theorem conv_law (φ : F.kit.Drawn → Kit.Tapes1 F.S → ℝ≥0∞) : mean (unif F.Show) (fun w => φ (F.conv w).1 (F.conv w).2.2) =
    mean F.kit.drawn fun a => mean (unif _) (φ a) := by
  rw [mean_unif_prod, Kit.mean_drawn]
  refine congrArg _ (funext fun P => ?_)
  have tp (ψ : Kit.Tapes1 F.S → ℝ≥0∞) : mean (unif (Fin F.G.τ × Fin F.nb → F.Seed)) (fun b => ψ fun i => F.cut i fun n => b (i, n)) =
      mean (unif _) ψ := by
    have e : (unif (Fin F.G.τ → Fin F.nb → F.Seed)).map (fun b i => F.cut i (b i)) = unif (Kit.Tapes1 F.S) := by
      exact even_pi F.cut fun k => by convert F.even k
    rw [← mean_unif_congr (Equiv.curry _ _ _).symm, ← e, mean_map]; rfl
  rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ _).symm, mean_unif_prod]
  simp only [conv, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr, tp]
  rcases F.kit.found P with _ | ⟨i, c⟩
  · exact mean_const _ (mean (unif _) (φ (P, none)))
  · have := congrArg (mean · fun y => mean (unif _) (φ (P, some (i, c, y)))) (law_list (M := F.Seed) (nodup_opened c)
      (k := Whole.size (F := F.toWhole) c) (by rw [opened, List.length_append, Tr.length_open, Tr.length_open]; rfl))
    exact (mean_map _ (fun x : F.Adr → F.Seed => (F.opened c).map x) fun y => mean (unif _) (φ (P, some (i, c, y)))).symm.trans this
theorem tops_law (P) (φ : F.Seed × F.Seed → ℝ≥0∞) : mean (unif (F.Coord → F.Seed)) (fun ω => φ (F.tops P ω)) = mean (unif _) φ := by
  have ne : F.tree.1.place (Y := Fin F.G.τ × Fin F.nb) (F.hidden P) ≠ F.tree.2.place (F.hidden P) := fun e =>
    List.disjoint_of_nodup_append (nodup_adrs (F := F)) F.tree.1.addr_mem (by
      have := congrArg Tr.spot e
      rw [Tr.spot_place, Tr.spot_place] at this
      exact Option.some.inj this ▸ F.tree.2.addr_mem)
  rw [mean_unif_update (F.tree.1.place (F.hidden P)), mean_comm, mean_unif_prod]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_unif_update (F.tree.2.place (F.hidden P)), mean_comm]
  simp only [tops, update_self, update_of_ne ne.symm, mean_const]
omit [Fintype F.P] in
/-- If the triples of a slot hold, the table holds the hidden entries. -/
theorem fill_hid {P i c} (hf : F.kit.found P = some (i, c)) {d E g σ} {ω : F.Coord → F.Seed}
    (h : ∀ x ∈ F.arcs' P, F.out E d (ω (.inl x.1)) x.2.1 = ω x.2.2) : let u : F.Rest := fun a => ω (.inl (a.map Subtype.val id))
    let y := (F.opened c).map fun a => ω (.inr (.inl a))
    F.paths.base c y u = F.tops P ω ∧
      Late.fill (F.paths.hid σ c y u fun i => F.cut i fun n => ω (.inr (.inr (i, n)))) (F.at' d E g) = F.at' d E g := by
  intro u y
  have hu (t : Tr F.P F.Leaf) (s : ∀ p ∈ t.nodes, p ∈ F.tree.1.nodes ++ F.tree.2.nodes) : ∀ a ∈ t.adrs, u.at a = ω (.inl a) := fun a m => by
    rcases a with p | x
    · exact dif_pos (s p (by simpa using (Tr.adrs_perm t).subset m))
    · rfl
  have a := Tr.explain_open (Whole.hid c) ω u.at F.tree.1 (hu _ fun _ => List.mem_append_left _)
    ((F.tree.2.open' (Whole.hid c)).map fun a => ω (.inr (.inl a)))
  have b := Tr.explain_open (Whole.hid c) ω u.at F.tree.2 (hu _ fun _ => List.mem_append_right _) []
  simp only [List.append_nil, ← List.map_append] at a b
  simp only [arcs', chal_eq, hf, Option.map_some, Option.elim_some, arcs, List.forall_mem_append, List.forall_mem_map] at h
  refine ⟨?_, funext fun z => ?_⟩
  · rw [tops, hidden_eq hf, ← a.1, ← b.1, ← a.2.1]; rfl
  · cases z with
    | node σ' p s =>
      simp only [Late.fill, Paths.hid, Ov.or, leafOv, Option.or_none]
      rcases e : F.paths.nodes σ c y u (.node σ' p s) with _ | ⟨v₁, v₂⟩
      · rfl
      obtain ⟨⟨-, rfl⟩, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e
      have m := e ▸ List.mem_append_right l₁ (List.mem_cons_self (a := (p, v₁, v₂)) (l := l₂))
      rcases List.mem_append.1 m with m | m
      · obtain ⟨x, x', h1, h2, rfl, rfl⟩ := a.2.2 _ _ _ m
        rw [hu _ (fun _ => List.mem_append_left _) (.inl p) (Tr.mem_arcs _ h1).2.1]
        exact (Prod.ext (h.1.1 _ h1) (h.1.1 _ h2)).symm
      · erw [a.2.1] at m
        obtain ⟨x, x', h1, h2, rfl, rfl⟩ := b.2.2 _ _ _ m
        rw [hu _ (fun _ => List.mem_append_right _) (.inl p) (Tr.mem_arcs _ h1).2.1]
        exact (Prod.ext (h.1.2 _ h1) (h.1.2 _ h2)).symm
    | leaf σ' i j s =>
      show (ite _ _ _ : Option _).getD _ = _
      split
      · next e =>
        obtain ⟨-, rfl, rfl⟩ := e
        exact congrArg (F.cut i) (funext fun n => (h.2 (i, n) (by simp)).symm)
      · rfl
    | _ => rfl
def cost : F.Pts → ℕ | .node .. => 2 | _ => F.nb
/-- The nodes and leaves that the verifier reads. -/
def reads (g : F.Tb) (σ : F.z.Salt) (c : F.G.Chal) (o : List F.Seed) : List F.Pts := trace g (F.trees.regrow σ c o) ++
  (Finset.univ.filter fun x : F.Leaf => x.2 ≠ part c x.1).toList.map fun x => .leaf σ x.1 x.2 (F.kit.seeds g σ c o x.1 x.2)
omit [Fintype F.P] in
theorem explained_congr (hS) {g g' : F.Tb} {σ c o} (h : ∀ z ∈ reads g' σ c o, g z = g' z) (h' : ∀ z, z.isLabel σ ∨ F.kit.J σ z → g z = g' z)
    (s r P i y) : F.kit.explained hS g σ s r P (i, c, o) y = F.kit.explained hS g' σ s r P (i, c, o) y := by
  have a : F.kit.seeds g σ c o = F.kit.seeds g' σ c o :=
    congrArg (Option.getD · _) (val_trace _ _ fun z m => h z (List.mem_append_left _ m))
  have b (x d') : val g (F.kit.O.look x σ c (F.kit.seeds g' σ c o) d') = val g' (F.kit.O.look x σ c (F.kit.seeds g' σ c o) d') :=
    (Kit.look_congr (κ := F.kit) (fun z n => h' z (.inr n))
      (fun i j n => h _ (List.mem_append_right _ (List.mem_map.2 ⟨⟨i, j⟩, by simpa using n, rfl⟩))) fun _ => h' _ (.inl rfl)).1
  have e : F.kit.O.explainEquiv g (s, r.2.2) r.2.1 σ c (F.kit.seeds g' σ c o) hS =
      F.kit.O.explainEquiv g' (s, r.2.2) r.2.1 σ c (F.kit.seeds g' σ c o) hS :=
    Equiv.ext fun y => by rw [Ops.explainEquiv_apply, Ops.explainEquiv_apply, b]
  simp only [Kit.explained, Kit.mk', show ∀ δ, F.paths.opens δ c o = o from fun _ => rfl, a, e, b]
omit [Fintype F.P] in
theorem reads_few (g : F.Tb) (σ c o) : ((reads g σ c o).map cost).sum ≤ F.blocks ∧
    ∀ z ∈ reads g σ c o, (∃ p s, z = .node σ p s) ∨ ∃ i j s, z = .leaf σ i j s := by
  have few : Tr.Few (fun p s => (.node σ p s : F.Pts)) (F.tree.1.nodes ++ F.tree.2.nodes) (F.tree.1.nodes.length + F.tree.2.nodes.length)
      (trace g (F.trees.regrow σ c o)) := by
    have a := Tr.few_regrow g (fun p s => (.node σ p s : F.Pts)) (fun p s => Vole.at' (S := F.S) (R := F.R) (X := F.X) (.node σ p s)) (fun _ _ => rfl) (Whole.hid c)
    show Tr.Few _ _ _ (trace g (ite _ _ _))
    split
    · exact .nil ..
    · erw [trace_bind]
      refine (a _ _).append _ ?_
      split
      · erw [trace_bind]
        split <;> exact (List.append_nil _).symm ▸ a _ _
      · exact .nil ..
  refine ⟨?_, fun z m => (List.mem_append.1 m).imp (fun m => let ⟨p, _, h⟩ := few.2 z m; ⟨p, h⟩) fun m => ?_⟩
  · rw [reads, List.map_append, List.sum_append, List.map_congr_left (g := fun _ => 2) fun z m => by
      obtain ⟨_, -, _, rfl⟩ := few.2 z m; rfl, List.map_map]
    have := few.1; have a := F.tree.1.nodes_succ; have b := F.tree.2.nodes_succ
    have c := (Finset.card_filter_le Finset.univ fun x : F.Leaf => x.2 ≠ part c x.1).trans_eq F.card_leaf
    simp only [comp_def, List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul, blocks, List.length_append, cost] at c ⊢
    nlinarith
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, _, rfl⟩
end CipherTree
end Vrf.Vole
