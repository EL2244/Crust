import Vrf.Hash.Graph.Proof.Climb
/-! # The chain tree and the Merkle table are these graphs -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset HashGraph
variable {X Msg : Type} {g : X → Node}

theorem rootView_honest {D : Dag Site Node fun _ : X => Node} {f : Site → Node} {h L extra v} (n : v ∉ extra) :
    rootView h (f (level h 0)) v = view f (forest D extra 1 h L).pub v := by
  by_cases e : v = level h 0 <;> simp [rootView, view, View.only, forest, n, e]
theorem view_reads {f : Site → Node} {A B : Finset Site} {v} (e : B = {v}) : view f (A ∪ B) v = some (f v) :=
  has_view _ _ _ (by simp [e])
theorem not_opens {Q R} {S : Scheme Q R} {r c ι} {may : ι → ι → Prop} {x : ι → S.In} (h : ∀ i j, x j = x i ∨ r (x j) (x i) → may i j)
    (a : S.Aux) (l : List ι) (i) (o : ∀ j ∈ l, ¬ may i j) :
    ¬ (S.system { n := 1, shows := r, corrupt := c }).opens (l.map fun j => (.prove 0 (x j) a, true)) (0, x i) := by
  rintro (⟨l', s, -⟩ | ⟨y, b, m, e⟩)
  · obtain ⟨_, -, e⟩ := List.mem_map.1 (s.subset (List.mem_cons_self ..)); cases e
  · obtain ⟨j, n, q⟩ := List.mem_map.1 m
    cases q; exact o j n (h i j e)

section Chains
variable (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (m : Msg) (seed : Node)
theorem chain_sim (x) : (Sim.fixed g).rel (oracle e x) ((g ∘ e) x) := rfl
theorem chain_par (l i a b) : (chains e 1 s.h s.L).hashAt g (.fork l i) [a, b] = ChainTree.par (M := Id) (g ∘ e) l i a b := rfl
theorem chain_inputs (c j) : (chains e 1 s.h s.L).inputs (.link c j) = [if j < s.L then .link c (j + 1) else .seed] := by
  simp only [chains, forest, dag]; split_ifs <;> simp_all
theorem chain_hash (c j a) : (chains e 1 s.h s.L).hashAt g (.link c j) [a] =
    g (e (if j < s.L then .step a else .secret a (ix c))) := rfl
theorem chain_pub : level s.h 0 ∈ (chains e 1 s.h s.L).pub := mem_pub.2 (.inl ⟨0, one_pos, rfl⟩)
theorem chain_link (c j) : (chains e 1 s.h s.L).val g (fun _ => seed) (.link c j) =
    ChainTree.secret (M := Id) (g ∘ e) s seed c j := by
  rw [ChainTree.secret_eq]
  induction d : s.L - j generalizing j with
  | zero =>
    have : ¬ j < s.L := by omega
    rw [Dag.val_eq, if_pos (by simp [chains, forest, dag]), chain_inputs, if_neg this, List.map_singleton, chain_hash,
      if_neg this, Dag.val_eq, if_neg (by simp [chains, forest, dag])]; rfl
  | succ n ih =>
    have : j < s.L := by omega
    rw [Function.iterate_succ_apply', ← ih (j + 1) (by omega), Dag.val_eq, if_pos (by simp [chains, forest, dag]),
      chain_inputs, if_pos this, List.map_singleton, chain_hash, if_pos this]; rfl
theorem chain_key : (chains e 1 s.h s.L).val g (fun _ => seed) (level s.h 0) = ChainTree.key (M := Id) (g ∘ e) s seed :=
  (val_level (chain_par e s) ..).trans (congrArg (nodeI _ · _ _) (funext fun c => chain_link e s seed c 0))
theorem chain_path (p) : let π := ChainTree.prove (M := Id) (g ∘ e) s seed (pos p)
    pathView p.1 p.2 π.1 π.2 = view ((chains e 1 s.h s.L).val g fun _ => seed) ((chains e 1 s.h s.L).proof p) := by
  refine Eq.trans ?_ (pathView_honest (chain_par e s) _ p)
  exact congrArg₂ (pathView _ _) (chain_link e s seed ..).symm
    (congrArg (siblingsI _ · _ _) (funext fun c => (chain_link e s seed c 0).symm))
def chainOut (p : Fin (1 * 2 ^ s.h) × Fin s.L) (w : View Site Node) : Prog X (fun _ => Node) Node :=
  ChainTree.output (oracle e) s ((w (level s.h 0)).getD 0) (pos p) ((w (.link p.1 (p.2 + 1))).getD 0) m
theorem chain_may (i j : Fin (1 * 2 ^ s.h) × Fin s.L)
    (q : (pos j, m) = (pos i, m) ∨ (pos i).1 = (pos j).1 ∧ (pos i).2 ≤ (pos j).2) : chained i j := by
  rcases q with q | q <;> simp only [pos, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast, chained, Fin.le_def] at q ⊢ <;> omega
def chainPlays : Opens (chains e 1 s.h s.L) ((ChainTree.scheme e s).system (ChainTree.users e s 1)) chained where
  act p := .prove 0 (pos p, m) ()
  entry p := (0, pos p, m)
  readKey k := rootView s.h (k 0)
  read p r := r.1.elim (fun _ => none) fun π => pathView p.1 p.2 π.1 π.2
  out := chainOut e s m
  cost := 1
  holds g u _ pk σ := ∃ seed, u = (fun _ => seed) ∧ pk 0 = ChainTree.key (M := Id) (g ∘ e) s seed ∧ σ 0 = (seed, seed)
  calls _ _ := Prog.Calls.call_one _
  start g := (sure_each (P := fun k => k.1 = ChainTree.key (M := Id) (g ∘ e) s k.2) ((Sure.sample _).bind fun _ _ =>
      .of_eq (fixed_seq (ChainTree.sim_key _ (chain_sim e) ..) _) rfl)).map fun k hk =>
    ⟨_, ⟨_, rfl, hk, rfl⟩, funext fun v =>
      (congrArg (rootView _ · v) (hk.trans (chain_key ..).symm)).trans (rootView_honest (notMem_empty v))⟩
  step := by
    rintro g _ _ pk σ p - ⟨seed, rfl, h1, h2⟩
    refine Sure.of_eq (fixed_map (fixed_map (ChainTree.sim_prove _ (chain_sim e) ..) _) _) ⟨⟨seed, rfl, h1, by simp [h2]⟩, rfl, ?_⟩
    simp only [h2]; exact chain_path e s seed p
  output := by
    rintro g _ _ pk σ p ⟨seed, rfl, h1, h2⟩
    refine ⟨_, fixed_map (ChainTree.sim_eval _ (chain_sim e) ..) _, ?_⟩
    rw [chainOut, has_view _ _ _ (mem_union_left _ (chain_pub e s)),
      view_reads (B := (chains e 1 s.h s.L).reads p) rfl, chain_key, chain_link]
    simp only [h1, h2]; rfl
  closed l i _ o := not_opens (S := ChainTree.scheme e s) (x := fun p => (pos p, m)) (chain_may s m) () l i o
theorem chainTreeIs : ChainTreeIs := fun _ _ e s m => by
  refine ⟨chainPlays e s m, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => chain_path e s, fun g pk p π hl => ?_⟩
  have down (d j : ℕ) (q : j + d = p.2 + 1) : filled p (rootView s.h pk) π.1 π.2 (chains e 1 s.h s.L) g (.link p.1 j) =
      some ((fun x => g (e (.step x)))^[d] π.1) := by
    induction d generalizing j with
    | zero =>
      obtain rfl : j = p.2 + 1 := q
      exact (filled_sent (salted := false) (empty_subset _) nofun p _ pk _ _ (fun _ _ => rfl) (mem_proof.2 (.inl rfl))).trans (pathView_link ..)
    | succ d ih =>
      have l : j < s.L := by have := p.2.2; omega
      have m : .link p.1 j ∈ (chains e 1 s.h s.L).redo p := mem_redo.2 (.inl ⟨j, by omega, rfl⟩)
      rw [Function.iterate_succ_apply', filled, Dag.filled_in _ _ _ _ m]
      rw [chain_inputs, if_pos l, List.filterMap_cons_some (ih (j + 1) (by omega)), List.filterMap_nil, chain_hash, if_pos l]
  refine (ChainTree.sim_verify _ (chain_sim e) ..).trans (Eq.trans ?_ (verify_forest (chain_par e s) (empty_subset _) nofun p _ pk
    _ _ hl (fun _ _ => rfl) (chainOut e s m) (down _ 0 (Nat.zero_add _))
    (o := ChainTree.output (M := Id) (g ∘ e) s pk (pos p) π.1 m) fun w a b _ => by rw [chainOut, a, b]; rfl).symm)
  rw [ChainTree.verify_eq]; congr 1
  refine if_congr ((ChainTree.opens_iff ..).trans (and_iff_right hl |>.trans (Eq.congr_left ?_))) rfl rfl
  exact congrArg (climbI _ _ _ · _) (ChainTree.down_eq ..)
end Chains

section Tables
variable (e : Point Table.Key Half Msg ↪ X) (h : ℕ) (m : Msg) (seed : Node)
theorem cut_pad (x : Half) : cut 16 (pad x) = x := funext fun i => Fin.append_left x 0 i
theorem table_sim (x) : (Sim.fixed g).rel (oracle e x) ((g ∘ e) x) := rfl
theorem table_par (l i a b) : (tables e 1 h).hashAt g (.fork l i) [a, b] = Table.par (M := Id) (g ∘ e) l i a b := by
  simp [tables, forest, dag, Dag.hashAt, Table.par]
theorem table_head (c a b) : (tables e 1 h).hashAt g (.link c 0) [a, b] = g (e (.leaf (cut 16 b) (ix c) (cut 16 a))) := by
  simp [tables, forest, dag, Dag.hashAt]
theorem table_seed : (tables e 1 h).val g (fun _ => seed) .seed = seed := by
  rw [Dag.val_eq, if_neg (by simp [tables, forest, dag])]
theorem table_pub : level h 0 ∈ (tables e 1 h).pub ∧ .salt ∈ (tables e 1 h).pub :=
  ⟨mem_pub.2 (.inl ⟨0, one_pos, rfl⟩), mem_pub.2 (.inr (mem_singleton_self _))⟩
theorem table_salt : (tables e 1 h).val g (fun _ => seed) .salt = pad (Table.key (M := Id) (g ∘ e) h seed).salt := by
  rw [Dag.val_eq, if_pos (by simp [tables, forest, dag])]
  show (tables e 1 h).hashAt g _ [_] = _
  rw [table_seed]; simp only [tables, forest, dag, Dag.hashAt, true_or, if_true]
  exact congrArg pad (Table.salt_append ..).symm
theorem table_secret (c) : (tables e 1 h).val g (fun _ => seed) (.link c 1) = pad (Table.secret (M := Id) (g ∘ e) seed c) := by
  rw [Dag.val_eq, if_pos (by simp [tables, forest, dag])]
  show (tables e 1 h).hashAt g _ [(tables e 1 h).val g _ .seed] = _
  rw [table_seed]; simp [tables, forest, dag, Dag.hashAt]; rfl
theorem table_leaf (c) : (tables e 1 h).val g (fun _ => seed) (.link c 0) =
    Table.leaf (M := Id) (g ∘ e) seed (Table.key (M := Id) (g ∘ e) h seed).salt c := by
  rw [Dag.val_eq, if_pos (by simp [tables, forest, dag])]
  refine (table_head e h c _ _).trans ?_
  rw [table_salt, table_secret, cut_pad, cut_pad]; rfl
theorem table_root : (tables e 1 h).val g (fun _ => seed) (level h 0) = (Table.key (M := Id) (g ∘ e) h seed).root :=
  (val_level (table_par e h) ..).trans ((congrArg (nodeI _ · _ _) (funext fun c => table_leaf e h seed c)).trans
    (Table.key_root ..).symm)
theorem table_path (p : Fin (1 * 2 ^ h) × Fin 1) :
    let π := Table.prove (M := Id) (g ∘ e) h seed (Table.key (M := Id) (g ∘ e) h seed) (pos p).1
    pathView p.1 p.2 (pad π.1) π.2 = view ((tables e 1 h).val g fun _ => seed) ((tables e 1 h).proof p) := by
  refine Eq.trans ?_ (pathView_honest (table_par e h) _ p)
  refine congrArg₂ (pathView _ _) ?_ (congrArg (siblingsI _ · _ _) (funext fun c => (table_leaf e h seed c).symm))
  rw [Fin.val_eq_zero p.2]; exact (table_secret e h seed _).symm
def tableOut (p : Fin (1 * 2 ^ h) × Fin 1) (w : View Site Node) : Prog X (fun _ => Node) Node :=
  Table.output (oracle e) h (Fin.append (cut 16 ((w .salt).getD 0) : Half) ((w (level h 0)).getD 0)) (pos p).1
    (cut 16 ((w (.link p.1 (p.2 + 1))).getD 0)) m
theorem key_eta (k : Table.Key) : Fin.append k.salt k.root = k := Fin.append_castAdd_natAdd (m := 16) (n := 32) (f := k)
theorem tableOut_eq {p w} {k : Table.Key} {x} (a : w .salt = some (pad k.salt)) (b : w (level h 0) = some k.root)
    (c : w (.link p.1 (p.2 + 1)) = some (pad x)) :
    fixed g (tableOut e h m p w) = .pure (Table.output (M := Id) (g ∘ e) h k (pos p).1 x m) := by
  rw [tableOut, a, b, c, Option.getD_some, Option.getD_some, Option.getD_some, cut_pad, cut_pad, key_eta]; rfl
theorem table_may (i j : Fin (1 * 2 ^ h) × Fin 1) (q : ((pos j).1, m) = ((pos i).1, m) ∨ (pos i).1 = (pos j).1) :
    chained i j := by
  have := i.2.2; have := j.2.2
  rcases q with q | q <;> simp only [pos, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast, chained, Fin.le_def] at q ⊢ <;> omega
theorem table_key : tableView h (Table.key (M := Id) (g ∘ e) h seed) = view ((tables e 1 h).val g fun _ => seed) (tables e 1 h).pub :=
  funext fun v => by
    unfold tableView; split_ifs with q
    · rw [q, has_view _ _ _ (table_pub e h).2, table_salt]
    · rw [← table_root]; exact rootView_honest (by simpa using q)
def tablePlays : Opens (tables e 1 h) ((Table.scheme e h).system (Table.users e h 1)) chained where
  act p := .prove 0 ((pos p).1, m) ()
  entry p := (0, (pos p).1, m)
  readKey k := tableView h (k 0)
  read p r := r.1.elim (fun _ => none) fun π => pathView p.1 p.2 (pad π.1) π.2
  out := tableOut e h m
  cost := 1
  holds g u _ pk σ := ∃ seed, u = (fun _ => seed) ∧ pk 0 = Table.key (M := Id) (g ∘ e) h seed ∧ σ 0 = (seed, seed)
  calls _ _ := Prog.Calls.call_one _
  start g := (sure_each (P := fun k => k.1 = Table.key (M := Id) (g ∘ e) h k.2) ((Sure.sample _).bind fun _ _ =>
      .of_eq (fixed_seq (Table.sim_key _ (table_sim e) ..) _) rfl)).map fun k hk =>
    ⟨_, ⟨_, rfl, hk, rfl⟩, (congrArg (tableView h) hk).trans (table_key ..)⟩
  step := by
    rintro g _ _ pk σ p - ⟨seed, rfl, h1, h2⟩
    refine Sure.of_eq (fixed_map (fixed_map (Table.sim_prove _ (table_sim e) ..) _) _) ⟨⟨seed, rfl, h1, by simp [h2]⟩, rfl, ?_⟩
    simp only [h1, h2]; exact table_path e h seed p
  output := by
    rintro g _ _ pk σ p ⟨seed, rfl, h1, h2⟩
    refine ⟨_, fixed_map (Table.sim_eval _ (table_sim e) ..) _, ?_⟩
    simp only [h1, h2]
    refine tableOut_eq e h m ?_ ?_ ?_
    · rw [has_view _ _ _ (mem_union_left _ (table_pub e h).2), table_salt]
    · rw [has_view _ _ _ (mem_union_left _ (table_pub e h).1), table_root]
    · rw [view_reads (B := (tables e 1 h).reads p) rfl, Fin.val_eq_zero p.2, table_secret]; rfl
  closed l i _ o := not_opens (S := Table.scheme e h) (x := fun p => ((pos p).1, m)) (table_may h m) () l i o
theorem tableIs : TableIs := fun _ _ e h m => by
  refine ⟨tablePlays e h m, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => table_path e h, fun g pk p π hl => ?_⟩
  have hk : ∀ v, v ≠ .salt → tableView h pk v = rootView h pk.root v := fun _ n => if_neg n
  have z : p.2.1 = 0 := Fin.val_eq_zero _
  have a : filled p (tableView h pk) (pad π.1) π.2 (tables e 1 h) g (.link p.1 (p.2 + 1)) = some (pad π.1) :=
    (filled_sent Subset.rfl (fun _ => mem_singleton_self _) p _ _ _ _ hk (mem_proof.2 (.inl rfl))).trans (pathView_link ..)
  have b : filled p (tableView h pk) (pad π.1) π.2 (tables e 1 h) g .salt = some (pad pk.salt) :=
    (Dag.filled_out _ _ _ _ (by simp [tables, mem_redo])).trans (by simp [View.merge, tableView])
  have head : filled p (tableView h pk) (pad π.1) π.2 (tables e 1 h) g (.link p.1 0) =
      some (g (e (.leaf pk.salt (ix p.1) π.1))) := by
    have m : .link p.1 0 ∈ (tables e 1 h).redo p := mem_redo.2 (.inl ⟨0, Nat.zero_le _, rfl⟩)
    rw [filled, Dag.filled_in _ _ _ _ m]
    show some ((tables e 1 h).hashAt g _ ([.link p.1 1, .salt].filterMap
      (filled p (tableView h pk) (pad π.1) π.2 (tables e 1 h) g))) = _
    rw [z] at a
    rw [List.filterMap_cons_some a, List.filterMap_cons_some b, List.filterMap_nil, table_head, cut_pad, cut_pad]
  refine (Table.sim_verify _ (table_sim e) ..).trans (Eq.trans ?_ (verify_forest (table_par e h) Subset.rfl
    (fun _ => mem_singleton_self _) p _ _ _ _ hl hk (tableOut e h m) head fun w a b c =>
      tableOut_eq e h m ((c _ (mem_singleton_self _)).trans (if_pos rfl)) a b).symm)
  rw [Table.verify_eq]; congr 1
  exact if_congr ((Table.opens_iff ..).trans (and_iff_right hl)) rfl rfl
end Tables
end Vrf.Hash.Graph
