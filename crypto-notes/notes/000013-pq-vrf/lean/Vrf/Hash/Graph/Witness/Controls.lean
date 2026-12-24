import Vrf.Hash.ChainTree.Proof.Bytes
import Vrf.Hash.Graph.Proof.Owners
import Vrf.Hash.Graph.Proof.Serves
import Vrf.Hash.Graph.Statement.Spread
/-! # Witnesses, broken graphs and pins -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core Finset HashGraph
/-- The points as inputs of SHA-256. -/
def asBytes (a b : ℕ) : Point (Str a) (Str b) Bytes ↪ Bytes := ⟨Point.bytes, fun x y => (separated a b x y).1⟩
abbrev e := asBytes 32 32
abbrev Answers : Bytes → Type := fun _ => Node
abbrev Sited (ι : Type) := HashGraph Site Node ι Answers
def page : ChainTree.Shape := ⟨10, 1024, by decide, by decide⟩
def pair : ChainTree.Shape := ⟨0, 2, by decide, by decide⟩
/-- The output is the node that it reads, with no hash. -/
def raw {ι : Type} (v : ι → Site) (i : ι) (w : View Site Node) : Prog Bytes Answers Node := pure ((w (v i)).getD 0)
abbrev played {ι A : Type} (G : Sited ι) (v : ι → Site) (key : Finset Site) (shown : A → Finset Site) (exposes : A → ι → Prop) :=
  G.system id (raw v) ((unif Node).map fun s _ => s) key shown exposes
/-- The system S, which keeps its history and refuses each act that is not ok after it. -/
@[reducible] def strict {Q : Type} {R : Q → Type} (S : System Q R) (ok : List (S.Act × Bool) → S.Act → Prop) : System Q R :=
  { S with
    σ := S.σ × List (S.Act × Bool), Ans := fun a => Option (S.Ans a), start := (fun y => (y.1, y.2, [])) <$> S.start,
    output := fun k x σ => S.output k x σ.1, done := fun a r => r.elim false (S.done a), peek := fun k p σ => S.peek k p σ.1,
    act := fun k a σ => if ok σ.2 a then (fun r => (some r.1, r.2, (a, true) :: σ.2)) <$> S.act k a σ.1 else pure (none, σ) }

/-- 2^20 slots in order on the chain tree of 352 B, and in any order on the table of 656 B: the graphs are valid, the schemes
of the page play them, and no program within the spy's budget predicts with certainty. -/
def Secure : Prop :=
  (∃ f : Fin (2 ^ 20) → Fin (1 * 2 ^ 10) × Fin 1024, let G := (chains e 1 10 1024).comap f
    let S := (ChainTree.scheme e page).system (laid e page 1 (· ≤ ·) fun t => pos (f t))
    G.Valid ∧ G.Sized 1 11 1034 ∧ ∃ O : Opens G S (· ≤ ·), Hides S (rom Bytes) (11 * 1034 + O.cost) 11 ∧ ¬ O.Broken) ∧
  let S := (Table.scheme (asBytes 48 16) 20).system (Table.users _ 20 1)
  ∃ O : Opens (tables (asBytes 48 16) 1 20) S Eq, Hides S (rom Bytes) (21 * 21 + O.cost) 21 ∧ ¬ O.Broken
/-- Every graph has a finite key generation. Erasing chains have a prover and attain N = P·w·2^(k-1), and the thief loses. -/
def Provers : Prop :=
  (∀ (V Val ι Q : Type) (R : Q → Type) (G : HashGraph V Val ι R), ∃ made, G.Generates made) ∧
  ∀ (P h w : ℕ) (f : Fin (P * w * 2 ^ (h + 1 - 1)) → Fin (P * 2 ^ h) × Fin w), (∀ t, ((f t).1.1, (f t).2.1) = (t / w, t % w)) →
    let G := (chains e P h w).comap f
    G.Valid ∧ G.Sized P (h + 1) (w + h) ∧ Nonempty (G.Prover ((h + 1) * (P * 2 ^ h) + P) w) ∧ ∃ K : G.States w, ∀ clock,
      ∃ O : Thefts K (played G (fun t => .link (f t).1 ((f t).2 + 1)) G.pub (Move.shown K) (Move.exposes w)) w clock,
        ∀ i, ¬ Wins (O.thief i)
/-- The forward-secure tree at 2^20 slots and delay 1,024 attains N = P·w·2^(k-1). No program within the thief's budget
predicts with certainty. An owner who proves a slot only in its own period plays too. -/
def Thieves : Prop := ∃ (f : Fin (1 * 1024 * 2 ^ (11 - 1)) → Fin (1 * 2 ^ 10) × Fin 1024) (clock : _ →o ℕ),
  let G := (chains e 1 10 1024 10).comap f; let S := Secrecy.Forward.system page e 1
  G.Valid ∧ G.Sized 1 11 1034 ∧ (∀ t, clock t ≤ 1023) ∧ ∃ (K : G.States 1034) (O : Thefts K S 1024 clock),
    Hides S (rom Bytes) (11 * (1034 + 1034) + O.cost) (11 + 1023 + 1) ∧ (∀ i, ¬ Wins (O.thief i)) ∧
    Nonempty (Thefts K (strict S fun h a => ∀ u p, a = .prove u p → Secrecy.Forward.time u h = p.1) 1024 clock)
/-- The verifier that has seen slot t of a chain of length t + n, with the next n slots. -/
def follows (t n : ℕ) : Sited (Fin n) := { (chains e 1 0 (t + n)).toDag with
  pub := {.link 0 0, .link 0 t}, proof := fun j => {.link 0 (t + j + 1)}, redo := fun j => (Icc t (t + j)).image (.link 0),
  reads := fun j => {.link 0 (t + j + 1)} }
/-- The verifier that holds the node r at level m of a table of height h, with the 2^m slots under that node. -/
def branch (h m r : ℕ) : Sited (Fin (2 ^ m)) :=
  { (tables (asBytes 48 16) (r + 1) m).comap fun a : Fin (2 ^ m) => (⟨r * 2 ^ m + a, by rw [add_mul]; omega⟩, 0) with
    pub := {level m r, level h 0, .salt} }
/-- The follower hashes kept for its state. S plays the graph with ρ openings, no program within the spy's budget predicts
with certainty, and an owner who opens just ρ times plays too. -/
def Followed {ι E : Type} [LinearOrder ι] (G : Sited ι) (S : System Bytes Answers) (key : Finset Site) (earlier : List E)
    (seen : E → Finset Site) (k T : ℕ) (act : E ⊕ ι → S.Act) (entry : ι → S.Entry) (kept : Finset Site := ∅) (ρ := 1) : Prop :=
  G.Valid ∧ G.Sized 1 k T ∧ (∀ i, (G.reads i).card ≤ ρ) ∧ G.Derives (key ∪ union earlier seen) kept ∧
  G.pub ⊆ key ∪ union earlier seen ∪ kept ∧
  (∃ F : Follows G S key earlier seen ρ, F.act = act ∧ F.entry = entry ∧
    Hides S (rom Bytes) (kept.card + ρ * T + F.cost) (earlier.length + ρ) ∧ ∀ i, ¬ Wins (F.spy kept i)) ∧
  Nonempty (Follows G (strict S fun h _ => h.length < earlier.length + ρ) key earlier seen ρ)
/-- The page's chain after t proofs attains n = P·T·2^(k-1). The page's table of height m + d, after the proof of a slot c beside
the branch, gets by with m + 1 nodes. -/
def Followers : Prop :=
  (∀ t n hL, let s : ChainTree.Shape := ⟨0, t + n, by decide, hL⟩
    Followed (follows t n) ((ChainTree.scheme e s).system (ChainTree.users e s 1)) {.link 0 0} (List.finRange t)
      (fun a => {.link 0 (a + 1)}) 1 n (fun a => .prove 0 ((⟨0, one_pos⟩, a.elim (Fin.castAdd n) (Fin.natAdd t)), []) ())
      fun j => (0, (⟨0, one_pos⟩, j.natAdd t), [])) ∧
  ∀ (m d : ℕ) (c : Fin (1 * 2 ^ (m + d))) (f : Fin (2 ^ m) → Fin (2 ^ (m + d))), 0 < d → m + d ≤ 32 →
    (∀ a, (f a).1 = ((c / 2 ^ m) ^^^ 1) * 2 ^ m + a) → let G := tables (asBytes 48 16) 1 (m + d)
    Followed (branch (m + d) m ((c / 2 ^ m) ^^^ 1)) ((Table.scheme (asBytes 48 16) (m + d)).system (Table.users _ (m + d) 1)) G.pub
      [()] (fun _ => G.proof (c, 0)) (m + 1) (1 + m) (fun a => .prove 0 (a.elim (fun _ => c.cast (one_mul _)) f, []) ())
      fun a => (0, f a, [])
/-- The same table after the proof of a slot c under the branch, with the other slots of the branch and up to 2^32 openings. The
node that the verifier holds was not sent: it is among the hashes that checked the proof. -/
def Keeper : Prop := ∀ (m d ρ : ℕ) (c : Fin (1 * 2 ^ (m + d))) (f : {a : Fin (2 ^ m) // a.1 ≠ c % 2 ^ m} → Fin (2 ^ (m + d))),
  0 < d → m + d ≤ 32 → 0 < ρ → ρ ≤ 2 ^ 32 → (∀ a, (f a).1 = c / 2 ^ m * 2 ^ m + a.1) → let G := tables (asBytes 48 16) 1 (m + d)
  level m (c / 2 ^ m) ∉ G.pub ∪ G.proof (c, 0) ∧
  Followed ((branch (m + d) m (c / 2 ^ m)).comap Subtype.val) ((Table.scheme (asBytes 48 16) (m + d)).system (Table.users _ (m + d) 1))
    G.pub [()] (fun _ => G.proof (c, 0)) (m + 1) (1 + m) (fun a => .prove 0 (a.elim (fun _ => c.cast (one_mul _)) f, []) ())
    (fun a => (0, f a, [])) (G.redo (c, 0)) ρ
/-- What a history opens in the games of an order: messages play no part, a proof opens by the order, and under one root it
opens entries of its owner alone. -/
def Orders : Prop := ∀ (X Msg ι : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) n (may : ι → ι → Prop)
  (l : List (UserAct (s.Pos × Msg) Unit n × Bool)) (y : Fin n × s.Pos × Msg),
  (∀ f, System.Opened (S := (ChainTree.scheme e s).system (laid e s n may f)) l y ↔ (.corrupt y.1, true) ∈ l ∨
    ∃ p m, (.prove y.1 (p, m) (), true) ∈ l ∧ ((p, m) = y.2 ∨ ∀ a b, f a = y.2.1 → f b = p → may a b)) ∧
  ∀ f, System.Opened (S := spread e s n may f) l y ↔ (∃ u, (.corrupt u, true) ∈ l) ∨
    ∃ u p m, (.prove u (p, m) (), true) ∈ l ∧ ∀ a b, f a = (y.1, y.2.1) → f b = (u, p) → may a b
/-- A chain of two slots loses the game of any order, and loses to a thief one slot later, in a system that exists. The
forward-secure tree does not play the game of thefts at a delay within the first period. -/
def Broken : Prop :=
  (let S := (ChainTree.scheme e pair).system { n := 1, shows := fun x y => y.1 = x.1, corrupt := false }
    ∃ O : Opens (chains e 1 0 2) S Eq, O.Broken ∧ ¬ Hides S (rom Bytes) (1 * 2 + O.cost) 1) ∧
  (∀ (f : Fin 2 → Fin (1 * 2 ^ 0) × Fin 2) (K : ((chains e 1 0 2).comap f).States 2) clock,
    (∀ S (O : Thefts K S 1 clock), ∃ i, Wins (O.thief i)) ∧ ∀ v, Nonempty (Thefts K (played ((chains e 1 0 2).comap f) v
      ((chains e 1 0 2).comap f).pub (Move.shown K) (Move.exposes 1)) 1 clock)) ∧
  (∃ f : Fin 2 → Fin (1 * 2 ^ 0) × Fin 2, Nonempty (((chains e 1 0 2).comap f).States 2)) ∧
  ∀ s N U (G : Sited (Fin N)) (K : G.States U) w clock (O : Thefts K (Secrecy.Forward.system s e 1) w clock) (i t : Fin N),
    i.1 + w ≤ t → clock t = 0 → O.act (.steal t) ≠ .steal 0
/-- n secrets, each sent and read, and no comparison. -/
def loose (n : ℕ) : Sited (Fin n) := { (chains e 1 0 1).toDag with
  pub := ∅, proof := fun j => {.link j 1}, redo := fun _ => ∅, reads := fun j => {.link j 1} }
/-- An act that exposes the slot voids the guess. Requests and hashes count. The sizes of a tree are least. Without the rule
that outputs read checked nodes, the law fails while the spy loses. -/
def Pins : Prop :=
  (∀ (ι A : Type) (G : Sited ι) v key shown (exposes : A → ι → Prop) (O : Plays G (played G v key shown exposes) key shown exposes)
    a W i, O.act = id → O.entry = id → exposes a i →
      (played G v key shown exposes).chance (rom Bytes) (System.predicts _ 1) (O.predictor [a] W i) = 0 ∧
      (∀ q, ¬ Costs (O.predictor [a] W i) q 0) ∧ ∀ u r, ¬ Costs (O.predictor [] {u} i) 0 r) ∧
  (¬ (chains e 1 10 1024).Sized 1 10 1034 ∧ ¬ (chains e 1 10 1024).Sized 1 11 1033 ∧ ¬ (chains e 1 10 1024).Sized 0 11 1034) ∧
  ¬ (loose 2).Valid ∧ (loose 2).Sized 0 1 0 ∧ ¬ Law (ι := Fin 2) Eq 0 1 0 ∧
    ∃ O : Opens (loose 2) (played (loose 2) (.link · 1) ∅ (loose 2).proof fun j i => i = j) Eq, ¬ O.Broken
end Vrf.Hash.Graph.Witness
