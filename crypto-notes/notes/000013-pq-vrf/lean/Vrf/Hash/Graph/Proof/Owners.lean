import Vrf.Hash.Graph.Proof.Ties
/-! # Keys side by side -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset HashGraph
variable {V Val ι Q : Type} {R : Q → Type} {G : HashGraph V Val ι R} {n : ℕ} {g : (x : Q) → R x}

theorem copies_leads {u : Fin n} {i r a} (h : G.Leads i r a) : (G.copies n).Leads (u, i) (u, r) (u, a) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (by simpa [copies] using s)
theorem copies_valid (h : G.Valid) : (G.copies n).Valid := fun ⟨u, i⟩ => by
  refine ⟨fun v hv => ?_, disjoint_left.2 fun v a b => ?_, fun v hv => ?_⟩
  · obtain ⟨e, m⟩ := mem_product.1 hv
    refine ⟨((h i).1 _ m).1, fun w hw => ?_⟩
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    simpa [copies, mem_singleton.1 e] using ((h i).1 _ m).2 w hw'
  · exact disjoint_left.1 (h i).2.1 (mem_product.1 a).2 (mem_product.1 b).2
  · obtain ⟨e, m⟩ := mem_product.1 hv
    obtain ⟨p, r, hr, a, l, ha⟩ := (h i).2.2 _ m
    exact ⟨mem_product.2 ⟨e, p⟩, (u, r), by simpa [copies] using hr, _, copies_leads l,
      List.mem_map.2 ⟨_, ha, Prod.ext (mem_singleton.1 e).symm rfl⟩⟩
theorem copies_sized {P k T} (z : G.Sized P k T) : (G.copies n).Sized (n * P) k T := by
  refine ⟨(card_le_card (t := univ ×ˢ G.roots) fun r m => ?_).trans (by simpa using Nat.mul_le_mul_left n z.1),
    fun i => by simpa [copies] using z.2 i.2⟩
  simp only [roots, mem_filter, copies, mem_product, mem_univ, true_and] at m ⊢
  exact ⟨m.1, m.2.elim fun i m => ⟨i.2, m.2⟩⟩
theorem copies_val (s : Fin n × V → Val) (u v) : (G.copies n).val g s (u, v) = G.val g (fun v => s (u, v)) v := by
  induction e : G.rank v using Nat.strong_induction_on generalizing v with
  | _ r ih =>
    rw [Dag.val_eq, Dag.val_eq]
    refine if_congr .rfl (congrArg (G.hashAt g v) ?_) rfl
    exact (List.map_map ..).trans (List.map_congr_left fun w hw => ih _ (e ▸ G.below v w hw) w rfl)
theorem sure_all {α} {p : Prog Q R α} {P : α → Prop} (h : Sure g p P) (n) : Sure g (each n fun _ => p) fun k => ∀ u, P (k u) := by
  induction n with
  | zero => exact .pure nofun
  | succ n ih => exact h.bind fun _ ha => ih.bind fun _ hv => .pure (Fin.cases ha hv)

variable {S : Scheme Q R} {r : S.In → S.In → Prop} {may : ι → ι → Prop}
  (O : Opens G (S.system { n := 1, shows := r, corrupt := false }) may) (x : ι → S.In) (a : S.Aux)
  (key : S.PK → View V Val) (read : ι → Option S.Proof × S.Leak → View V Val) (seeds : S.SK → V → Val)
  (pk : ((x : Q) → R x) → S.SK → S.PK)
  (h0 : ∀ g, Sure g S.keygen fun k => k.1 = pk g k.2 ∧ key k.1 = view (G.val g (seeds k.2)) G.pub)
  (h1 : ∀ g k i, Sure g (S.prove (pk g k) k (x i) a) fun y => y.2 = k ∧ y.1.1.isSome ∧ read i y.1 = view (G.val g (seeds k)) (G.proof i))
  (h2 : ∀ g k i, ∃ y, fixed g (S.eval (pk g k) k (x i)) = .pure (some y) ∧
    fixed g (O.out i (view (G.val g (seeds k)) (G.pub ∪ G.reads i))) = .pure y)
  (h3 : ∀ i j, x j = x i ∨ r (x j) (x i) → may i j)
/-- n owners of a scheme that is the graph G. -/
def ownersPlay : Opens (G.copies n) (S.system { n, shows := r, corrupt := false }) fun a b => a.1 = b.1 ∧ may a.2 b.2 where
  act p := .prove p.1 (x p.2) a
  entry p := (p.1, x p.2)
  readKey k v := key (k v.1) v.2
  read p y v := if v.1 = p.1 then read p.2 y v.2 else none
  out p w := O.out p.2 fun v => w (p.1, v)
  cost := O.cost
  holds g s _ k σ := ∃ t : Fin n → S.SK, s = (fun v => seeds (t v.1) v.2) ∧ ∀ u, k u = pk g (t u) ∧ σ u = (t u, t u)
  calls _ _ := O.calls ..
  start g := (sure_all (h0 g) n).map fun k hk => ⟨_, ⟨fun u => (k u).2, rfl, fun u => ⟨(hk u).1, rfl⟩⟩, funext fun ⟨u, v⟩ => by
    simp only [(hk u).2, view, View.only, copies_val]; simp [copies]⟩
  step := by
    rintro g _ _ k σ ⟨u, i⟩ - ⟨t, rfl, h⟩
    refine Sure.map (P := fun y => y.2 = t u ∧ y.1.1.isSome ∧ read i y.1 = view (G.val g (seeds (t u))) (G.proof i))
      (by simpa only [(h u).1, (h u).2] using h1 g (t u) i) fun y hy =>
        ⟨⟨t, rfl, fun w => ⟨(h w).1, ?_⟩⟩, by simp [hy.2.1], funext fun ⟨w, v⟩ => ?_⟩
    · by_cases e : w = u
      · subst e; simp [(h w).2, hy.1]
      · simp [e, (h w).2]
    · simp only [hy.2.2, view, View.only, copies_val]
      by_cases e : w = u <;> simp [copies, e, eq_comm (a := u)]
  output := by
    rintro g _ _ k σ ⟨u, i⟩ ⟨t, rfl, h⟩
    obtain ⟨y, e1, e2⟩ := h2 g (t u) i
    refine ⟨y, by simpa only [(h u).1, (h u).2] using e1, Eq.trans (congrArg (fun w => fixed g (O.out i w)) (funext fun v => ?_)) e2⟩
    simp only [view, View.only, copies_val]; simp [copies]
  closed l i _ o := by
    rintro (⟨l', s, -⟩ | ⟨y, b, m, e⟩)
    · obtain ⟨_, -, e⟩ := List.mem_map.1 (s.subset (List.mem_cons_self ..)); cases e
    · obtain ⟨j, c, q⟩ := List.mem_map.1 m
      simp only [Prod.mk.injEq, UserAct.prove.injEq] at q
      exact o j c ⟨q.1.1.symm, h3 _ _ (q.1.2.1 ▸ e)⟩

theorem owners : Owners := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ h z => ⟨copies_valid h, copies_sized z⟩, fun X Msg n m => ⟨fun e s => ?_, fun e h => ?_⟩⟩
  · refine ⟨ownersPlay (chainPlays e s m) (fun p => (pos p, m)) () (rootView s.h)
      (fun p r => r.1.elim (fun _ => none) fun π => pathView p.1 p.2 π.1 π.2) (fun k _ => k)
      (fun g => ChainTree.key (M := Id) (g ∘ e) s) (fun g => ?_) (fun g k p => ?_) (fun g k p => ?_) (chain_may s m),
      rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact (Sure.sample _).bind fun _ _ => .of_eq (fixed_seq (ChainTree.sim_key _ (chain_sim e) ..) _)
        ⟨rfl, funext fun v => (congrArg (rootView _ · v) (chain_key ..).symm).trans (rootView_honest (notMem_empty v))⟩
    · exact .of_eq (fixed_map (ChainTree.sim_prove _ (chain_sim e) ..) _) ⟨rfl, rfl, chain_path e s k p⟩
    · exact (chainPlays e s m).output g _ [] (fun _ => _) (fun _ => (k, k)) p ⟨k, rfl, rfl, rfl⟩
  · refine ⟨ownersPlay (tablePlays e h m) (fun p => ((pos p).1, m)) () (tableView h)
      (fun p r => r.1.elim (fun _ => none) fun π => pathView p.1 p.2 (pad π.1) π.2) (fun k _ => k)
      (fun g => Table.key (M := Id) (g ∘ e) h) (fun g => ?_) (fun g k p => ?_) (fun g k p => ?_) (table_may h m),
      rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact (Sure.sample _).bind fun _ _ => .of_eq (fixed_seq (Table.sim_key _ (table_sim e) ..) _) ⟨rfl, table_key ..⟩
    · exact .of_eq (fixed_map (Table.sim_prove _ (table_sim e) ..) _) ⟨rfl, rfl, table_path e h k p⟩
    · exact (tablePlays e h m).output g _ [] (fun _ => _) (fun _ => (k, k)) p ⟨k, rfl, rfl, rfl⟩
end Vrf.Hash.Graph
