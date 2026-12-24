import Vrf.Hash.Graph.Statement.Trees
/-! # Theorem 2 of d-hash: the trade-off for hash graphs

Lower bounds come first, each for every valid graph and every system that is that graph. Then the constructions. -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset

/-- A claim on each valid graph with finitely many slots, of sizes P, k and T. -/
def Each (C : ∀ {V Val ι Q : Type} {R : Q → Type} [Fintype ι], HashGraph V Val ι R → System Q R → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (V Val ι Q : Type) (R : Q → Type) [Fintype ι] (G : HashGraph V Val ι R) (S : System Q R) (P k T : ℕ),
    G.Valid → G.Sized P k T → C G S P k T
/-- The same under a partial order, unless the spy predicts some slot with certainty. -/
def EachOrder (C : ∀ {V Val ι Q : Type} {R : Q → Type} [Fintype ι], HashGraph V Val ι R → (ι → ι → Prop) → ℕ → ℕ → ℕ → Prop) :
    Prop := Each fun {_ _ ι _ _} _ G S P k T => ∀ (may : ι → ι → Prop) [IsPartialOrder ι may] (O : Opens G S may),
  O.Broken ∨ C G may P k T
/-- P·2^(k-1) ≥ max(W, N/T), and a proof has a node. -/
def Law {ι : Type} [Fintype ι] (may : ι → ι → Prop) (P k T : ℕ) : Prop :=
  WidthLe may (P * 2 ^ (k - 1)) ∧ Fintype.card ι ≤ P * T * 2 ^ (k - 1) ∧ (Nonempty ι → 0 < k)

/-- **Theorem 2, any partial order.** -/
def TradeOff : Prop := EachOrder fun _ may P k T => Law may P k T
def AnyOrder : Prop := Each fun {_ _ ι _ _} _ G S P k _ => ∀ O : Opens G S Eq, O.Broken ∨ Fintype.card ι ≤ P * 2 ^ (k - 1)
def InOrder : Prop := Each fun {_ _ ι _ _} _ G S P k T => ∀ [LinearOrder ι] (O : Opens G S (· ≤ ·)),
  O.Broken ∨ Fintype.card ι ≤ P * T * 2 ^ (k - 1)
/-- If the output of slot i reads ρ nodes, the spy asks for ρ proofs and makes ρT hashes beside the output's. ρ ≤ k. -/
def SpyCost : Prop := Each fun {_ _ _ _ _} _ G S _ k T => ∀ may (O : Opens G S may) i,
  Costs (O.spy i) ((G.reads i).card * T + O.cost) (G.reads i).card ∧ (G.reads i).card ≤ k
/-- The law from security in a random oracle model. -/
def FromSecurity : Prop := Each fun {_ _ ι _ R} _ G S P k T => ∀ (may : ι → ι → Prop) [IsPartialOrder ι may] (O : Opens G S may),
  (∀ z, Countable (R z)) → ∀ ν, Hides S (.random ν) (k * T + O.cost) k → Law may P k T
/-- **The prover:** N ≤ S(U + T). -/
def ProverBound : Prop := EachOrder fun {_ _ ι _ _} _ G _ _ _ T => ∀ S U, G.Prover S U → Fintype.card ι ≤ S * (U + T)
/-- **Key generation** hashes at least N nodes. -/
def KeyGeneration : Prop := EachOrder fun {_ _ ι _ _} _ G _ _ _ _ => ∀ made, G.Generates made →
  Fintype.card ι ≤ (made.filter (G.hashed ·)).card
/-- **A verifier with state.** It got its state by hashing the nodes of kept from the key and the earlier proofs. An output
reads at most ρ nodes. -/
def Follower : Prop := Each fun {V _ ι _ _} _ G S P k T => ∀ [LinearOrder ι] (E : Type) key earlier (seen : E → Finset V) ρ
  (F : Follows G S key earlier seen ρ) kept, (∀ i, (G.reads i).card ≤ ρ) →
  G.Derives (key ∪ union earlier seen) kept → G.pub ⊆ key ∪ union earlier seen ∪ kept →
  ((∃ i, Wins (F.spy kept i)) ∨ Fintype.card ι ≤ P * T * 2 ^ (k - 1)) ∧
  ∀ i, Costs (F.spy kept i) (kept.card + (G.reads i).card * T + F.cost) (earlier.length + (G.reads i).card)
/-- **Forward security:** N ≤ P·w·2^(k-1). The thief's requests are k proofs, the ticks and one theft. -/
def Forward : Prop := ∀ (V Val Q : Type) (R : Q → Type) (N : ℕ) (G : HashGraph V Val (Fin N) R) (S : System Q R) (P k T U w : ℕ)
  (K : G.States U) clock (O : Thefts K S w clock), G.Valid → G.Sized P k T → 0 < w →
  ((∃ i, Wins (O.thief i)) ∨ N ≤ P * w * 2 ^ (k - 1)) ∧
  ∀ i C, (∀ t, clock t ≤ C) → Costs (O.thief i) (k * (T + U) + O.cost) (k + C + 1)

/-! ## Every graph is a scheme -/
/-- An output program draws nothing and makes at most c calls. -/
def Plain {V Val Q In Out : Type} {R : Q → Type} (out : In → View V Val → Prog Q R Out) (c : ℕ) : Prop :=
  ∀ x w, NoDraw (out x w) ∧ (out x w).Calls (fun _ => true) c
/-- One owner, whose proof for x shows the inputs of the slots that may be exposed. -/
abbrev owner {Q ι : Type} {R : Q → Type} (S : Scheme Q R) (slot : S.In → ι) (may : ι → ι → Prop) : S.Users :=
  { n := 1, shows := fun x y => may (slot y) (slot x), corrupt := false }
/-- The graph's scheme is the graph in Core's game, for any choice of one input a slot, and so is its system under any acts.
Honest runs verify, and the verifier makes one call for each node of redo beside the output's. -/
def Schemes : Prop := ∀ (V Val ι Q In Out : Type) (R : Q → Type) (G : HashGraph V Val ι R) (slot : In → ι)
  (out : In → View V Val → Prog Q R Out) (c : ℕ) (μ : PMF (V → Val)), G.Valid → Plain out c →
  (∀ x, Threshold.Witness.FixedAndRandom fun E => (G.scheme slot out μ).gapAt E x () = 0) ∧
  (∀ pk x π, (G.verify slot out pk x π).Calls (fun _ => true) ((G.redo (slot x)).card + c)) ∧
  ∀ pick : ι → In, (∀ i, slot (pick i) = i) →
    (∀ may : ι → ι → Prop, (∀ i, may i i) → ∃ O : Opens G ((G.scheme slot out μ).system (owner _ slot may)) may,
      O.cost = c ∧ ∀ i, O.act i = .prove 0 (pick i) () ∧ O.entry i = (0, pick i)) ∧
    ∀ (A : Type) key shown (exposes : A → ι → Prop) due,
      ∃ O : Plays G (G.system slot out μ key shown exposes) key shown exposes due,
      O.cost = c ∧ O.act = id ∧ O.entry = pick
/-- Hashing W from the nodes of A gives the owner's values, in |W| calls. This is how a prover, a thief, a follower and key
generation work. -/
def Computes : Prop := ∀ (V Val Q : Type) (R : Q → Type) (D : Dag V Val R) (A W : Finset V),
  (∀ w, (D.compute W w).Calls (fun _ => true) W.card) ∧
  (D.Derives A W → ∀ g s, fixed g (D.compute W (view (D.val g s) A)) = .pure (view (D.val g s) (A ∪ W)))

/-! ## Tightness -/
/-- The graph is valid, has sizes P, h + 1 and L + h, and the last position of a chain attains them. Even with no bound on
hashing along the graph, the proofs that may not expose a position do not lead to the node that its output reads. This clause
is about nodes. Serves speaks of values. -/
def Tight {X : Type} {P h L : ℕ} (G : HashGraph Site Node (Fin (P * 2 ^ h) × Fin L) fun _ : X => Node) : Prop :=
  G.Valid ∧ G.Sized P (h + 1) (L + h) ∧ (∀ p, (G.proof p).card = h + 1 ∧ (G.redo p).card = p.2 + 1 + h) ∧
  ∀ p, ∀ v ∈ G.reads p, ¬ G.Known {u | u ∈ G.pub ∨ ∃ p', ¬ chained p p' ∧ u ∈ G.proof p'} v
def Forests : Prop := ∀ (X Msg : Type) (P h L : ℕ),
  (∀ e : Point Node Node Msg ↪ X, Tight (chains e P h L)) ∧ ∀ e : Point Table.Key Half Msg ↪ X, Tight (tables e P h)
/-- The chain tree of the page is this graph: keys, proofs and outputs are the values of its nodes, and the verifiers agree. -/
def ChainTreeIs : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (m : Msg),
  ∃ O : Opens (chains e 1 s.h s.L) ((ChainTree.scheme e s).system (ChainTree.users e s 1)) chained,
    O.cost = 1 ∧ (∀ p, O.act p = .prove 0 (pos p, m) () ∧ O.entry p = (0, pos p, m)) ∧ (∀ k, O.readKey k = rootView s.h (k 0)) ∧
    (∀ g seed p, let π := ChainTree.prove (M := Id) (g ∘ e) s seed (pos p)
      pathView p.1 p.2 π.1 π.2 = view ((chains e 1 s.h s.L).val g fun _ => seed) ((chains e 1 s.h s.L).proof p)) ∧
    ∀ g pk p (π : ChainTree.Proof), π.2.length = s.h → fixed g (ChainTree.verify (oracle e) s pk (pos p) m π) =
      fixed g ((chains e 1 s.h s.L).verify id O.out (rootView s.h pk) p (pathView p.1 p.2 π.1 π.2))
def TableIs : Prop := ∀ (X Msg : Type) (e : Point Table.Key Half Msg ↪ X) (h : ℕ) (m : Msg),
  ∃ O : Opens (tables e 1 h) ((Table.scheme e h).system (Table.users e h 1)) chained,
    O.cost = 1 ∧ (∀ p, O.act p = .prove 0 ((pos p).1, m) () ∧ O.entry p = (0, (pos p).1, m)) ∧
    (∀ k, O.readKey k = tableView h (k 0)) ∧
    (∀ g seed p, let π := Table.prove (M := Id) (g ∘ e) h seed (Table.key (M := Id) (g ∘ e) h seed) (pos p).1
      pathView p.1 p.2 (pad π.1) π.2 = view ((tables e 1 h).val g fun _ => seed) ((tables e 1 h).proof p)) ∧
    ∀ g pk p (π : Table.Proof), π.2.length = h → fixed g (Table.verify (oracle e) h pk (pos p).1 m π) =
      fixed g ((tables e 1 h).verify id O.out (tableView h pk) p (pathView p.1 p.2 (pad π.1) π.2))
/-- If L > h, no graph serves the chain tree's P·2^h·L slots in order, with its P and T, by fewer than h + 1 nodes. -/
def Fewest : Prop := Each fun {_ _ ι _ _} _ G S P k T => ∀ [LinearOrder ι] (O : Opens G S (· ≤ ·)) h L,
  h < L → 0 < P → T ≤ L + h → P * 2 ^ h * L ≤ Fintype.card ι → O.Broken ∨ h + 1 ≤ k
/-- Let h be the least height at which W + N/L chains fit under P roots. If L > h, the chain tree's h + 1 nodes are within two
of those of any graph with its P and T. -/
def WithinTwo : Prop := EachOrder fun {_ _ ι _ _} _ _ may P k T => ∀ W h L, Width may W → Nonempty ι → h < L → T ≤ L + h →
  IsLeast {n | W + Fintype.card ι / L ≤ P * 2 ^ n} h → h + 1 ≤ k + 2

/-! ## Layouts -/
/-- Any order of width at most W lies on W + N/L chains of length L, and so on any greater number of chains. -/
def EveryOrder : Prop := ∀ (ι : Type) [Fintype ι] (may : ι → ι → Prop) [IsPartialOrder ι may] (W C L : ℕ), WidthLe may W →
  0 < L → W + Fintype.card ι / L ≤ C → ∃ f : ι → Fin C × Fin L, Lays may f
/-- The rows of the table of requirements: the order, its width and its layout. -/
def Rows : Prop := ∀ N w C L : ℕ, 0 < w →
  (Width (ι := Fin N) Eq N ∧ Lays Eq fun t : Fin N => (t, (0 : Fin 1))) ∧
  (Width (ι := Fin N) (· ≤ ·) (min 1 N) ∧ (N ≤ C * L →
    ∃ f : Fin N → Fin C × Fin L, (∀ t, ((f t).1.1, (f t).2.1) = (t / L, t % L)) ∧ Lays (· ≤ ·) f)) ∧
  (IsPartialOrder (Fin N) (window w) ∧ Width (ι := Fin N) (window w) (min w N) ∧
    (w ≤ C → N ≤ w * L → ∃ f : Fin N → Fin C × Fin L, (∀ t, ((f t).1.1, (f t).2.1) = (t % w, t / w)) ∧ Lays (window w) f)) ∧
  (IsPartialOrder (Fin N) (runs w) ∧ Width (ι := Fin N) (runs w) ((N + w - 1) / w) ∧
    (N ≤ C * w → ∃ f : Fin N → Fin C × Fin w, (∀ t, ((f t).1.1, (f t).2.1) = (t / w, t % w)) ∧ Lays (runs w) f))
/-- A laid-out graph keeps its sizes. Prediction in the game of the order is no easier than in the chain tree's own game. -/
def LaidOut : Prop :=
  (∀ (V Val ι κ Q : Type) (R : Q → Type) (G : HashGraph V Val ι R) (f : κ → ι) P k T,
    G.Valid → G.Sized P k T → (G.comap f).Valid ∧ (G.comap f).Sized P k T) ∧
  ∀ (X Msg ι : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) (may : ι → ι → Prop) (f : ι → s.Pos),
    Lays may f → ∀ E a B, ((ChainTree.scheme e s).system (laid e s n may f)).chance E (System.predicts _ a) B ≤
      ((ChainTree.scheme e s).system (ChainTree.users e s n)).chance E (System.predicts _ a) B
/-- A key of n roots: n keys of Theorem 1 side by side are a graph with n times the roots and slots, and the same k and T. -/
def Owners : Prop :=
  (∀ (V Val ι Q : Type) (R : Q → Type) (G : HashGraph V Val ι R) n P k T,
    G.Valid → G.Sized P k T → (G.copies n).Valid ∧ (G.copies n).Sized (n * P) k T) ∧
  ∀ (X Msg : Type) (n : ℕ) (m : Msg),
    (∀ (e : Point Node Node Msg ↪ X) s, ∃ O : Opens ((chains e 1 s.h s.L).copies n)
      ((ChainTree.scheme e s).system (ChainTree.users e s n)) fun a b => a.1 = b.1 ∧ chained a.2 b.2,
      O.cost = 1 ∧ ∀ p, O.act p = .prove p.1 (pos p.2, m) () ∧ O.entry p = (p.1, pos p.2, m)) ∧
    ∀ (e : Point Table.Key Half Msg ↪ X) h, ∃ O : Opens ((tables e 1 h).copies n)
      ((Table.scheme e h).system (Table.users e h n)) fun a b => a.1 = b.1 ∧ chained a.2 b.2,
      O.cost = 1 ∧ ∀ p, O.act p = .prove p.1 ((pos p.2).1, m) () ∧ O.entry p = (p.1, (pos p.2).1, m)
/-- a guesses at 256-bit outputs, with c classical hashes, or with q quantum ones in d layers beside them. -/
def Unpredictable {X : Type} (S : System X fun _ => Node) (δ ε : ℝ) : Prop := ∀ a : ℕ,
  (∀ (B : Guesser S) (c : ℕ), (∀ k, Common.Law.Calls Sum.isLeft (B k) c) →
    S.chance (rom X) (S.predicts a) B ≤ 2 * ((c + a) * δ + ε) + a / 2 ^ 256) ∧
  ∀ (B : Quantum.Attacker S.Pub _ (Two (fun _ => Node) S.Reply) _) (q d c : ℕ), B.Caps Sum.isLeft 1 q d c →
    S.chance (rom X) (S.predicts a) B.shadow ≤ 2 * (2 * √(q * d * δ) + c * δ + ε) + a / 2 ^ 256
/-- **One construction serves every order,** by Theorem 1, for n owners. The table serves any order. -/
def Serves : Prop := ∀ (X Msg : Type) (n : ℕ),
  (∀ (ι : Type) (e : Point Node Node Msg ↪ X) s (may : ι → ι → Prop) (f : ι → s.Pos), Lays may f →
    Unpredictable ((ChainTree.scheme e s).system (laid e s n may f)) (n * 2 ^ s.h * s.L / 2 ^ 256)
      ((n * (2 ^ s.h * (s.L + 2) + 1)) ^ 2 / 2 ^ 257)) ∧
  ∀ (e : Point Table.Key Half Msg ↪ X) h, h ≤ 32 → n ≤ 2 ^ 128 → Unpredictable ((Table.scheme e h).system (Table.users e h n))
    (1 / 2 ^ 128) ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129)
/-- **The last row.** The forward-secure chain tree of Theorem 1, with L consecutive slots on each chain and a tick every L
slots, plays the game of thefts at delay L: a theft at slot i + L or later leaves output i fresh. Fresh outputs are
unpredictable, for n owners. -/
def Survives : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape),
  (∀ n, Unpredictable (Secrecy.Forward.system s e n) (n * 2 ^ s.h * (s.L + 1) / 2 ^ 256)
    ((n * (2 ^ s.h * (s.L + 4))) ^ 2 / 2 ^ 257)) ∧
  ∀ (m : Msg) (N : ℕ) (f : Fin N → Fin (1 * 2 ^ s.h) × Fin s.L) (clock : Fin N →o ℕ),
    (∀ t, ((f t).1.1, (f t).2.1) = (t / s.L, t % s.L) ∧ clock t = t / s.L) → let G := (chains e 1 s.h s.L s.h).comap f
    G.Valid ∧ G.Sized 1 (s.h + 1) (s.L + s.h) ∧
    ∃ (K : G.States (s.h + s.L)) (O : Thefts K (Secrecy.Forward.system s e 1) s.L clock), O.cost = 1 ∧
      (∀ t, K.state t = kept s (t / s.L) ∧ O.entry t = (0, pos (f t), m) ∧ O.act (.prove t) = .prove 0 (pos (f t)) ∧
        O.act (.steal t) = .steal 0) ∧ ∀ n, O.act (.tick n) = .tick 0
/-- The same row under P roots, on nodes alone. With w consecutive slots on each chain, the states erased make each later proof
in at most w hashes. The key, all proofs before slot i and all states from slot i + w on do not give the node that output i reads. -/
def Erasing : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (P h w N : ℕ) (f : Fin N → Fin (P * 2 ^ h) × Fin w),
  (∀ t, ((f t).1.1, (f t).2.1) = (t / w, t % w)) → let G := (chains e P h w).comap f
  (∃ K : G.States w, ∀ t, K.state t = erased P h w t) ∧ ∀ i, ∀ v ∈ G.reads i,
    ¬ G.Known {u | u ∈ G.pub ∨ (∃ j < i, u ∈ G.proof j) ∨ ∃ t, i.1 + w ≤ t ∧ u ∈ erased P h w t} v

/-! ## The least proofs at 2^20 slots -/
/-- Chain length, nodes in the key, and bytes of the proof. -/
def least : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 656), (32, 1, 512), (256, 1, 416), (1024, 1, 352), (4096, 1, 288), (65536, 1, 160),
   (1, 32, 496), (32, 32, 352), (256, 32, 256), (1024, 32, 192), (4096, 32, 128), (65536, 32, 32),
   (1, 1024, 336), (32, 1024, 192), (256, 1024, 96), (1024, 1024, 32), (4096, 1024, 32), (65536, 1024, 32)]
/-- Nodes have 32 bytes, and the table's secret has 16. -/
def bytes (L h : ℕ) : ℕ := if L = 1 then 16 + 32 * h else 32 + 32 * h
/-- Each entry is the proof of a forest of height h with at most P roots and 2^20 slots, of tables if L = 1. No graph with P
public nodes and 2^20 slots has fewer than h + 1 nodes: in any order if L = 1, and in order with fewer than 2L hashes, so with
L + h, otherwise. -/
def LeastProofs : Prop := ∀ r ∈ least, ∃ h, r.2.2 = bytes r.1 h ∧ (∃ P ≤ r.2.1, Fintype.card (Fin (P * 2 ^ h) × Fin r.1) = 2 ^ 20 ∧
    ∀ X Msg : Type, (∀ e : Point Node Node Msg ↪ X, Tight (chains e P h r.1)) ∧ ∀ e : Point Table.Key Half Msg ↪ X, Tight (tables e P h)) ∧
  (r.1 ≠ 1 → r.1 + h < 2 * r.1) ∧
  Each fun {_ _ ι _ _} _ G S P k T => Fintype.card ι = 2 ^ 20 → P = r.2.1 →
    (r.1 = 1 → ∀ O : Opens G S Eq, O.Broken ∨ h + 1 ≤ k) ∧
    (T < 2 * r.1 → ∀ [LinearOrder ι] (O : Opens G S (· ≤ ·)), O.Broken ∨ h + 1 ≤ k)
end Vrf.Hash.Graph
