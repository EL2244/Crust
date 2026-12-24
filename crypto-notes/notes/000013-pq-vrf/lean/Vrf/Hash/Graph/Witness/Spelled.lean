import Vrf.Hash.Graph.Main
/-! # Pins: the words of the model, and the theorems of Main with the page's bounds written out -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core Finset HashGraph
/-- The class of graphs, provers, states, key generations, output programs and forks has no further condition. -/
def Class : Prop := ∀ (V Val ι Q : Type) (R : Q → Type) (G : HashGraph V Val ι R),
  (∀ A W, G.Derives A W ↔ ∀ v ∈ W, G.hashed v ∧ ∀ u ∈ G.inputs v, u ∈ A ∪ W) ∧
  (G.Valid ↔ ∀ i, G.Derives (G.pub ∪ G.proof i) (G.redo i) ∧ Disjoint (G.proof i) (G.redo i) ∧ ∀ v ∈ G.reads i, v ∈ G.proof i ∧
    ∃ r ∈ G.pub ∩ G.redo i, ∃ u, Relation.ReflTransGen (fun a b => a ∈ G.redo i ∧ b ∈ G.redo i ∧ b ∉ G.pub ∧ b ∈ G.inputs a) r u ∧
      v ∈ G.inputs u) ∧
  (∀ P k T, G.Sized P k T ↔ (G.pub.filter fun r => ∃ i, r ∈ G.redo i).card ≤ P ∧ ∀ i, (G.proof i).card ≤ k ∧ (G.redo i).card ≤ T) ∧
  (∀ S U, Nonempty (G.Prover S U) ↔ ∃ (store : Finset V) (work : ι → Finset V), store.card ≤ S ∧ G.pub ⊆ store ∧
    ∀ i, G.Derives store (work i) ∧ G.proof i ⊆ store ∪ work i ∧ (work i).card ≤ U) ∧
  (∀ made, G.Generates made ↔ G.pub ⊆ made ∧ ∀ v ∈ made, G.hashed v → ∀ u ∈ G.inputs v, u ∈ made) ∧
  (∀ N U (G : HashGraph V Val (Fin N) R) state work, (∀ t j, t ≤ j → G.Derives (G.pub ∪ state t) (work t j) ∧
    G.proof j ⊆ G.pub ∪ state t ∪ work t j ∧ (work t j).card ≤ U) → ∃ K : G.States U, K.state = state ∧ K.work = work) ∧
  ∀ (In Out : Type) (slot : In → ι) (out : In → View V Val → Prog Q R Out),
    (∀ c, Plain out c ↔ ∀ x w, NoDraw (out x w) ∧ (out x w).Calls (fun _ => true) c) ∧
    ∀ g pk x π π', G.Forked slot out g pk x π π' ↔
      ∃ y y', y ≠ y' ∧ fixed g (G.verify slot out pk x π) = .pure (some y) ∧ fixed g (G.verify slot out pk x π') = .pure (some y')
/-- The graph's scheme and system draw the secrets from μ, show the values of the named nodes, and open what an act exposes. -/
def Wraps : Prop := ∀ (V Val ι Q In Out A : Type) (R : Q → Type) (G : HashGraph V Val ι R) (slot : In → ι)
  (out : In → View V Val → Prog Q R Out) (μ : PMF (V → Val)) key (shown : A → Finset V) exposes,
  let C := G.scheme slot out μ; let S := G.system slot out μ key shown exposes
  (C.keygen = do let s ← sample μ; pure (← G.look s G.pub, s)) ∧ (S.start = do let s ← sample μ; pure (← G.look s key, s)) ∧
  C.verify = G.verify slot out ∧ (∀ l x, S.opens l x ↔ ∃ a, (a, true) ∈ l ∧ exposes a (slot x)) ∧ ∀ pk s x a,
    (C.eval pk s x = do some <$> out x (← G.look s (G.pub ∪ G.reads (slot x)))) ∧ S.output pk x s = C.eval pk s x ∧
    C.prove pk s x () = (fun π => ((some π, ()), s)) <$> G.look s (G.proof (slot x)) ∧ S.act pk a s = (·, s) <$> G.look s (shown a)
/-- A system plays a graph as soon as these five laws hold. -/
def Laws : Prop := ∀ (V Val ι Q A : Type) (R : Q → Type) (G : HashGraph V Val ι R) (S : System Q R) key (shown : A → Finset V) exposes due
  (act : A → S.Act) (entry : ι → S.Entry) (readKey : S.Pub → View V Val) (read : (a : A) → S.Ans (act a) → View V Val)
  (out : ι → View V Val → Prog Q R S.Out) (cost : ℕ) (holds : ((x : Q) → R x) → (V → Val) → List A → S.Pub → S.σ → Prop),
  (∀ i w, (out i w).Calls (fun _ => true) cost) →
  (∀ g, ∀ y ∈ (fixed g S.start).support, ∃ s, holds g s [] y.1 y.2 ∧ readKey y.1 = view (G.val g s) key) →
  (∀ g s h pk σ a, due h a → holds g s h pk σ → ∀ r ∈ (fixed g (S.act pk (act a) σ)).support,
    holds g s (a :: h) pk r.2 ∧ S.done _ r.1 ∧ read a r.1 = view (G.val g s) (shown a)) →
  (∀ g s h pk σ i, holds g s h pk σ → ∃ y, fixed g (S.output pk (entry i) σ) = .pure (some y) ∧
    fixed g (out i (view (G.val g s) (G.pub ∪ G.reads i))) = .pure y) →
  (∀ h i, Timely due h → (∀ a ∈ h, ¬ exposes a i) → ¬ S.opens (h.map (act ·, true)) (entry i)) →
  ∃ O : Plays G S key shown exposes due, O.act = act ∧ O.entry = entry ∧ O.cost = cost
/-- One guess, with certainty, and budgets of q hashes and r requests. -/
def Words : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R),
  (∀ B : Guesser S, Wins B ↔ (∀ g, S.chance (.fixed g) (S.predicts 1) B = 1) ∧
    ((∀ z, Countable (R z)) → ∀ ν, S.chance (.random ν) (S.predicts 1) B = 1)) ∧
  (∀ (B : Guesser S) q r, Costs B q r ↔ ∀ p, (B p).Calls Sum.isLeft q ∧ (B p).Calls Sum.isRight r) ∧
  ∀ E q r, Hides S E q r ↔ ∀ B : Guesser S, Costs B q r → S.chance E (S.predicts 1) B < 1
/-- A chain of one step under a constant hash: a valid graph whose verifier hashes, with two accepted outputs. -/
def Collided : Prop := let G : Sited (Fin 1) := { loose 1 with pub := {.link 0 0}, redo := fun _ => {.link 0 0} }
  G.Valid ∧ G.Binding ∧ G.Forked id (raw (.link · 1)) (fun _ => 0) (rootView 0 0) 0 (fun _ => some 0) (fun _ => some 1)

/-- The lower bounds. The spy loses if no program with k requests and kT hashes beside the output's predicts with certainty, so
the bounds on the prover and on key generation follow from security as the law does. -/
def Lower : Prop := ∀ (V Val ι Q : Type) (R : Q → Type) [Fintype ι] (G : HashGraph V Val ι R) (S : System Q R) (P k T : ℕ),
  G.Valid → G.Sized P k T → let N := Fintype.card ι
  (∀ (may : ι → ι → Prop) [IsPartialOrder ι may] (O : Opens G S may),
    ((∀ z, Countable (R z)) → ∀ ν, Hides S (.random ν) (k * T + O.cost) k → ¬ O.Broken ∧ Law may P k T) ∧
    (¬ O.Broken → Law may P k T ∧ (∀ S U, G.Prover S U → N ≤ S * (U + T)) ∧
      (∀ made, G.Generates made → N ≤ (made.filter (G.hashed ·)).card) ∧
      ∀ W h L, Width may W → Nonempty ι → h < L → T ≤ L + h → IsLeast {n | W + N / L ≤ P * 2 ^ n} h → h ≤ k + 1)) ∧
  (∀ O : Opens G S Eq, ¬ O.Broken → N ≤ P * 2 ^ (k - 1)) ∧
  (∀ [LinearOrder ι] (O : Opens G S (· ≤ ·)), ¬ O.Broken → N ≤ P * T * 2 ^ (k - 1) ∧
    ∀ h L, h < L → 0 < P → T ≤ L + h → P * 2 ^ h * L ≤ N → h < k) ∧
  ∀ [LinearOrder ι] (E : Type) key earlier (seen : E → Finset V) ρ (F : Follows G S key earlier seen ρ) kept,
    (∀ i, (G.reads i).card ≤ ρ) → G.Derives (key ∪ union earlier seen) kept → G.pub ⊆ key ∪ union earlier seen ∪ kept →
    ((∀ i, ¬ Wins (F.spy kept i)) → N ≤ P * T * 2 ^ (k - 1)) ∧
    ∀ i, Costs (F.spy kept i) (kept.card + ρ * T + F.cost) (earlier.length + ρ)
/-- The bound on forward security, with the thief's calls. -/
def Stolen : Prop := ∀ (V Val Q : Type) (R : Q → Type) (N : ℕ) (G : HashGraph V Val (Fin N) R) (S : System Q R) (P k T U w : ℕ)
  (K : G.States U) clock (O : Thefts K S w clock), G.Valid → G.Sized P k T → 0 < w →
  ((∀ i, ¬ Wins (O.thief i)) → N ≤ P * w * 2 ^ (k - 1)) ∧
  ∀ i C, (∀ t, clock t ≤ C) → Costs (O.thief i) (k * (T + U) + O.cost) (k + C + 1)
/-- The table of least proofs has the page's 18 cells. At 2^20 slots a proof has at least the nodes of its cell. -/
def Cells : Prop := least.map (fun r => (r.1, r.2.1)) = ([1, 32, 1024].flatMap fun P => [1, 32, 256, 1024, 4096, 65536].map (·, P)) ∧
  least.map (·.2.2) = [656, 512, 416, 352, 288, 160, 496, 352, 256, 192, 128, 32, 336, 192, 96, 32, 32, 32] ∧
  ∀ r ∈ least, ∀ (V Val ι Q : Type) (R : Q → Type) [Fintype ι] (G : HashGraph V Val ι R) (S : System Q R) (k T : ℕ),
    G.Valid → G.Sized r.2.1 k T → Fintype.card ι = 2 ^ 20 → (r.1 = 1 → ∀ O : Opens G S Eq, ¬ O.Broken → r.2.2 + 16 ≤ 32 * k) ∧
    (T < 2 * r.1 → ∀ [LinearOrder ι] (O : Opens G S (· ≤ ·)), ¬ O.Broken → r.2.2 ≤ 32 * k)
/-- Two outputs of a binding graph give two points with one value, in 2T hashes. For chain trees this is a collision. -/
def Forks : Prop := (∀ (V Val ι Q In Out : Type) (R : Q → Type) (G : HashGraph V Val ι R) (slot : In → ι)
    (out : In → View V Val → Prog Q R Out) P k T pk x π π', G.Valid → G.Sized P k T → G.Binding → (∀ v ∈ G.pub, pk v ≠ none) →
    (G.finder (slot x) pk π π').Calls (fun _ => true) (2 * T) ∧ ∀ g, G.Forked slot out g pk x π π' → ∃ v l l',
      fixed g (G.finder (slot x) pk π π') = .pure (some (v, l, l')) ∧ G.point v l ≠ G.point v l' ∧
      G.read v _ (g (G.point v l)) = G.read v _ (g (G.point v l'))) ∧
  ∀ P h L d, (chains e P h L d).Binding ∧ ∀ v x y, (chains e P h L d).read v x y = y
/-- The constructions at 2^20 slots for each of n owners, with the errors of Theorem 1. -/
def Built : Prop := ∀ n : ℕ,
  (∀ (ι : Type) (may : ι → ι → Prop) (f : ι → page.Pos), Lays may f →
    Unpredictable ((ChainTree.scheme e page).system (laid e page n may f)) (n / 2 ^ 236) ((n * 1050625) ^ 2 / 2 ^ 257)) ∧
  (n ≤ 2 ^ 128 → Unpredictable ((Table.scheme (asBytes 48 16) 20).system (Table.users _ 20 n)) (1 / 2 ^ 128)
    ((n * 3145730) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129)) ∧
  Unpredictable (Secrecy.Forward.system page e n) (n * 1025 / 2 ^ 246) ((n * 1052672) ^ 2 / 2 ^ 257) ∧
  (∀ (ι : Type) [Fintype ι] (may : ι → ι → Prop) [IsPartialOrder ι may] (W : ℕ), WidthLe may W →
    W + Fintype.card ι / 1024 ≤ n * 1024 → (0 < n → ∃ f : ι → Fin (n * 1024) × Fin 1024, Lays may f) ∧
    ∃ f : ι → Fin n × page.Pos, Function.Injective f ∧ Unpredictable (spread e page n may f) (n / 2 ^ 236) ((n * 1050625) ^ 2 / 2 ^ 257)) ∧
  ∀ (h w N : ℕ) (f : Fin N → Fin (n * 2 ^ h) × Fin w), (∀ t, ((f t).1.1, (f t).2.1) = (t / w, t % w)) →
    let G := (chains e n h w).comap f; ∀ i, ∀ v ∈ G.reads i,
      ¬ G.Known {u | u ∈ G.pub ∨ (∃ j < i, u ∈ G.proof j) ∨ ∃ t, i.1 + w ≤ t ∧ u ∈ erased n h w t} v
/-- Each graph's scheme is correct within T hashes. The page's tree and table play their graphs with the same verifiers, alone
and side by side. The rows of the table of requirements have their widths. -/
def Played : Prop := (∀ (V Val ι Q In Out : Type) (R : Q → Type) (G : HashGraph V Val ι R) (slot : In → ι)
    (out : In → View V Val → Prog Q R Out) c μ P k T, G.Valid → G.Sized P k T → Plain out c → ∀ x,
    (∀ g, (G.scheme slot out μ).gapAt (.fixed g) x () = 0) ∧ ∀ pk π, (G.verify slot out pk x π).Calls (fun _ => true) (T + c)) ∧
  (∀ m, ∃ O : Opens (chains e 1 10 1024) ((ChainTree.scheme e page).system (ChainTree.users e page 1)) chained, O.cost = 1 ∧
    ∀ g pk p (π : ChainTree.Proof), π.2.length = 10 → fixed g (ChainTree.verify (oracle e) page pk (pos p) m π) =
      fixed g ((chains e 1 10 1024).verify id O.out (rootView 10 pk) p (pathView p.1 p.2 π.1 π.2))) ∧
  (∀ m, let e := asBytes 48 16; ∃ O : Opens (tables e 1 20) ((Table.scheme e 20).system (Table.users e 20 1)) chained, O.cost = 1 ∧
    ∀ g pk p (π : Table.Proof), π.2.length = 20 → fixed g (Table.verify (oracle e) 20 pk (pos p).1 m π) =
      fixed g ((tables e 1 20).verify id O.out (tableView 20 pk) p (pathView p.1 p.2 (pad π.1) π.2))) ∧
  (∀ n, let may {C L} (a b : Fin n × Fin C × Fin L) := a.1 = b.1 ∧ chained a.2 b.2; let e' := asBytes 48 16
    ((chains e 1 10 1024).copies n).Sized n 11 1034 ∧
    Nonempty (Opens ((chains e 1 10 1024).copies n) ((ChainTree.scheme e page).system (ChainTree.users e page n)) may) ∧
    Nonempty (Opens ((tables e' 1 20).copies n) ((Table.scheme e' 20).system (Table.users e' 20 n)) may)) ∧
  (∀ P h L, Tight (chains e P h L) ∧ Tight (tables (asBytes 48 16) P h)) ∧
  ∀ w, 0 < w → ∀ n, let N := (n + 1) * w; Width (ι := Fin N) Eq N ∧ Width (ι := Fin N) (· ≤ ·) 1 ∧
    Width (ι := Fin N) (window w) w ∧ Width (ι := Fin N) (runs w) (n + 1)

theorem played' : Played := by
  refine ⟨fun V Val ι Q In Out R G slot out c μ P k T v z p x => ?_, fun m => ?_, fun m => ?_, fun n => ⟨?_, ?_, ?_⟩,
    fun P h L => ⟨(trees.1 _ _ P h L).1 e, (trees.1 _ _ P h L).2 _⟩, fun w p n => ?_⟩
  · have := model.1 V Val ι Q In Out R G slot out c μ v p
    exact ⟨(this.1 x).1, fun pk π => (this.2.1 pk x π).mono (add_le_add_left (z.2 _).2 _)⟩
  · obtain ⟨O, a, -, -, -, b⟩ := trees.2.1 _ _ e page m; exact ⟨O, a, b⟩
  · obtain ⟨O, a, -, -, -, b⟩ := trees.2.2.1 _ _ (asBytes 48 16) 20 m; exact ⟨O, a, b⟩
  · have t := (trees.1 _ _ 1 10 1024).1 e
    simpa using (trees.2.2.2.1 _ _ _ _ _ _ n _ _ _ t.1 t.2.1).2
  · exact ((trees.2.2.2.2 _ _ n []).1 e page).nonempty
  · exact ((trees.2.2.2.2 _ _ n []).2 _ 20).nonempty
  · obtain ⟨a, b, c, d⟩ := layouts.2.1 ((n + 1) * w) w 0 0 p
    have l : w ≤ (n + 1) * w := Nat.le_mul_of_pos_left _ n.succ_pos
    have q : ((n + 1) * w + w - 1) / w = n + 1 := by
      rw [Nat.add_sub_assoc p, Nat.mul_comm, Nat.mul_add_div p, Nat.div_eq_of_lt (by omega)]
    rw [min_eq_left (show 1 ≤ (n + 1) * w by omega)] at b; rw [min_eq_left l] at c; rw [q] at d
    exact ⟨a.1, b.1, c.2.1, d.2.1⟩
theorem collided : Collided := by
  unfold Collided; intro G
  have inp : (chains e 1 0 1).inputs (.link 0 0) = [.link 0 1] := rfl
  have run (y : Node) : fixed (fun _ => 0) (G.verify id (raw (.link · 1)) (rootView 0 0) 0 fun _ => some y) = .pure (some y) := by
    rw [HashGraph.verify, fixed_seq (Dag.fixed_compute ..), if_pos ⟨by simp, fun r m => by
      rw [Dag.filled_in _ _ _ _ (mem_inter.1 m).2, mem_singleton.1 (mem_inter.1 m).2]; exact .symm (if_pos rfl)⟩]
    refine fixed_map (a := y) ?_ _
    simp [raw, fixed_pure, View.only, View.merge, G, loose, Dag.filled_out, rootView, level]
  refine ⟨fun i => ⟨fun v m => ?_, by simp [G, loose], fun v m => ⟨m, .link 0 0, by simp [G], _, .refl, ?_⟩⟩, (chainsBind _ _ e 1 0 1 0).1,
    0, 1, fun q => absurd (congrFun q 0) (by decide), run 0, run 1⟩
  · obtain rfl := mem_singleton.1 m
    exact ⟨by simp [G, loose, chains, forest, dag], by simp [inp, G, loose, Fin.eq_zero i]⟩
  · simpa [inp, G, loose, Fin.eq_zero i] using m
theorem lower : Lower := fun V Val ι Q R _ G S P k T v z => by
  have c may (O : Opens G S may) i := law.2.2.2.1 _ _ _ _ _ G S P k T v z may O i
  refine ⟨fun may _ O => ⟨fun f ν s => ⟨fun ⟨i, w⟩ => (s _ ((c may O i).1.mono ?_ (c may O i).2)).ne (w.2 f ν),
      law.2.2.2.2 _ _ _ _ _ G S P k T v z may O f ν s⟩,
    fun n => ⟨(law.1 _ _ _ _ _ G S P k T v z may O).resolve_left n, (work.1 _ _ _ _ _ G S P k T v z may O).resolve_left n,
      (work.2 _ _ _ _ _ G S P k T v z may O).resolve_left n, fun W h L a b d t l => ?_⟩⟩,
    fun O => (law.2.1 _ _ _ _ _ G S P k T v z O).resolve_left, fun O n => ⟨(law.2.2.1 _ _ _ _ _ G S P k T v z O).resolve_left n,
      fun h L a b d t => (tight.1 _ _ _ _ _ G S P k T v z O h L a b d t).resolve_left n⟩, fun E key earlier seen ρ F kept r d p => ?_⟩
  · exact add_le_add_left (Nat.mul_le_mul_right T (c may O i).2) _
  · have := (tight.2.1 _ _ _ _ _ G S P k T v z may O).resolve_left n W h L a b d t l; omega
  · have := state.2 _ _ _ _ _ G S P k T v z E key earlier seen ρ F kept r d p
    exact ⟨fun n => this.1.resolve_left (not_exists.2 n), fun i => (this.2 i).mono (by gcongr; exact r i) (by gcongr; exact r i)⟩
theorem cells : Cells := by
  refine ⟨by decide, by decide, fun r m V Val ι Q R _ G S k T v z c => ?_⟩
  obtain ⟨h, b, -, -, x⟩ := tight.2.2 r m
  have x := x _ _ _ _ _ G S _ k T v z c rfl
  refine ⟨fun o O n => ?_, fun t _ O n => ?_⟩
  · have := (x.1 o O).resolve_left n; rw [b, bytes, if_pos o]; omega
  · have := (x.2 t O).resolve_left n; rw [b, bytes]; split_ifs <;> omega
theorem built : Built := fun n => by
  refine ⟨fun ι may f l => ?_, fun l => ?_, ?_, fun ι _ may _ W w l => ⟨fun _ => layouts.1 ι may W _ _ w (by decide) l, ?_⟩,
    fun h w N f hf => (layouts.2.2.2.2.2 _ _ e n h w N f hf).2⟩
  · convert (layouts.2.2.2.1 _ _ n).1 ι e page may f l using 1 <;> norm_num [page]; ring
  · convert (layouts.2.2.2.1 _ _ n).2 (asBytes 48 16) 20 (by decide) l using 1; norm_num
  · convert (layouts.2.2.2.2.1 _ _ e page).1 n using 1 <;> norm_num [page]; ring
  · obtain ⟨f, i, -, -, -, u⟩ := keys _ _ ι may W n e page w l
    refine ⟨fun a => ((f a).1, pos (f a).2), fun a b q => i ?_, ?_⟩
    · simpa [pos, Prod.ext_iff, Fin.ext_iff] using q
    · convert u using 1 <;> norm_num [page]; ring
theorem spelled : Class ∧ Wraps ∧ Laws ∧ Words ∧ Collided ∧ Lower ∧ Stolen ∧ Cells ∧ Forks ∧ Built ∧ Played := by
  refine ⟨fun _ _ _ _ _ _ => ⟨fun _ _ => .rfl, .rfl, fun _ _ _ => .rfl, fun _ _ => ⟨fun ⟨p⟩ => ⟨_, _, p.few, p.pub, p.makes⟩,
      fun ⟨a, b, c, d, f⟩ => ⟨⟨a, b, c, d, f⟩⟩⟩, fun _ => .rfl, fun _ _ _ a b c => ⟨⟨a, b, c⟩, rfl, rfl⟩,
      fun _ _ _ _ => ⟨fun _ => .rfl, fun _ _ _ _ _ => .rfl⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun _ _ => .rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d f => ⟨⟨_, _, _, _, _, _, _, a, b, c, d, f⟩, rfl, rfl, rfl⟩,
    fun _ _ _ => ⟨fun _ => .rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩,
    collided, lower, fun V Val Q R N G S P k T U w K clock O v z p => ?_, cells,
    ⟨fun V Val ι Q In Out R G slot out P k T pk x π π' v z b p => ?_, binding.2 _ _ e⟩, built, played'⟩
  · have := state.1 V Val Q R N G S P k T U w K clock O v z p
    exact ⟨fun n => this.1.resolve_left (not_exists.2 n), this.2⟩
  · have := binding.1 V Val ι Q In Out R G slot out pk x π π' v p
    exact ⟨this.1.mono (Nat.mul_le_mul_left 2 (z.2 _).2), fun g f => let ⟨u, _, l, l', a, _, c, d⟩ := this.2 g f; ⟨u, l, l', a, d b, c⟩⟩
end Vrf.Hash.Graph.Witness
