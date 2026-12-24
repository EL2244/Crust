import Vrf.Hash.Graph.Statement.Binding
import Vrf.Hash.Graph.Witness.Controls
/-! # Witnesses of other shapes, and pins for the model, the prover and key generation -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core Finset HashGraph

/-- The root 0 has the three inputs 1, 2 and 3. Node 1 hashes 4 and 5, and node 2 hashes 5 and 6. -/
def wideDag : Dag ℕ Bool fun _ : ℕ × List Bool => Bool where
  hashed v := v < 3
  inputs | 0 => [1, 2, 3] | 1 => [4, 5] | 2 => [5, 6] | _ => []
  point v l := (v, l)
  read _ _ y := y
  rank | 0 => 2 | 1 | 2 => 1 | _ => 0
  below := by rintro (_ | _ | _ | v) u hu <;> simp at hu <;> rcases hu with rfl | rfl | rfl <;> simp
/-- Each output reads two nodes. Slots 0 and 1 share node 5, and slot 2 reads one node of each. -/
def wide (n : ℕ) : HashGraph ℕ Bool (Fin n) fun _ : ℕ × List Bool => Bool where
  toDag := wideDag
  pub := {0}
  proof i := if i.1 = 0 then {2, 3, 4, 5} else if i.1 = 1 then {1, 3, 5, 6} else {3, 4, 5, 6}
  redo i := if i.1 = 0 then {0, 1} else if i.1 = 1 then {0, 2} else {0, 1, 2}
  reads i := if i.1 = 0 then {4, 5} else if i.1 = 1 then {5, 6} else {4, 6}
/-- Its system, in which an output is all that it reads. -/
abbrev wideSystem (n : ℕ) (may : Fin n → Fin n → Prop) :=
  (wide n).system id (fun _ w => pure w) (unif (Fin 7 → Bool) |>.map fun s v => s (Fin.ofNat 7 v)) {0} (wide n).proof fun j i => may i j
/-- The opening of slot 2 may expose all slots, and the others expose their own. -/
def top (i j : Fin 3) : Prop := i = j ∨ j = 2
/-- Two slots are served in any order, and the spy loses. The third is predicted from the other two proofs, with two requests and
six hashes, and the spy needs both requests. -/
def Wide : Prop := (∀ n, (wide n).Valid ∧ (wide n).Sized 1 4 3 ∧ (wide n).Binding) ∧
  (∃ O : Opens (wide 2) (wideSystem 2 Eq) Eq, ¬ O.Broken) ∧ IsPartialOrder (Fin 3) top ∧
  ∃ O : Opens (wide 3) (wideSystem 3 top) top, Wins (O.spy 2) ∧ Costs (O.spy 2) 6 2 ∧ ∀ q, ¬ Costs (O.spy 2) q 1

/-- The same graph, in which node 3 hashes node 7. The verifier saw node 7 and holds node 3. -/
def held : HashGraph ℕ Bool (Fin 3) fun _ : ℕ × List Bool => Bool where
  hashed v := v < 4
  inputs | 0 => [1, 2, 3] | 1 => [4, 5] | 2 => [5, 6] | 3 => [7] | _ => []
  point v l := (v, l)
  read _ _ y := y
  rank | 0 => 2 | 1 | 2 | 3 => 1 | _ => 0
  below := by rintro (_ | _ | _ | _ | v) u hu <;> simp at hu <;> rcases hu with rfl | rfl | rfl <;> simp
  pub := {0, 3}
  proof i := if i.1 = 0 then {2, 4, 5} else if i.1 = 1 then {1, 5, 6} else {4, 5, 6}
  redo := (wide 3).redo
  reads := (wide 3).reads
/-- The premises of Follower hold with two openings. The spy predicts slot 2 and no other. It needs the hash that gave the state,
and one opening is not enough. An owner who opens just twice plays too. -/
def Held : Prop := let seen (_ : Unit) : Finset ℕ := {7}
  let S := held.system id (fun _ w => pure w) (unif (Fin 8 → Bool) |>.map fun s v => s (Fin.ofNat 8 v)) {0} (Sum.elim seen held.proof)
    (Sum.elim (fun _ _ => False) fun j i => i ≤ j)
  held.Valid ∧ held.Sized 1 3 3 ∧ (∀ i, (held.reads i).card ≤ 2) ∧ held.Derives ({0} ∪ union [()] seen) {3} ∧
  held.pub ⊆ {0} ∪ union [()] seen ∪ {3} ∧
  (∃ F : Follows held S {0} [()] seen 2, (∀ i, Wins (F.spy {3} i) ↔ i = 2) ∧ Costs (F.spy {3} 2) 7 3 ∧ ¬ Wins (F.spy ∅ 2) ∧
    ∀ j < 2, ¬ Wins (F.predictor [.inl (), .inr j] ({3} ∪ held.redo j) 2)) ∧
  Nonempty (Follows held (strict S fun h _ => h.length < 3) {0} [()] seen 2)

/-- P roots over chains of length L from one seed, where the spy loses. The prover stores the key and the seed, so
S(U + T) = 2(P + 1)L for N = PL slots. Key generation hashes N + P nodes. -/
def Near : Prop := ∀ P L, let G := chains e P 0 L
  Fintype.card (Fin (P * 2 ^ 0) × Fin L) = P * L ∧ G.Valid ∧ G.Sized P 1 L ∧ Nonempty (G.Prover (P + 1) L) ∧
  (∃ made, G.Generates made ∧ (made.filter (G.hashed ·)).card = P * L + P) ∧
  ∃ O : Opens G (played G (fun p => .link p.1 (p.2 + 1)) G.pub G.proof fun j i => chained i j) chained, ¬ O.Broken
/-- At L = 1 the seed alone makes each proof in one hash. So N ≤ S(U + T) fails if the public nodes do not count as stored. -/
def SeedOnly : Prop := ∀ P p, let G := chains e P 0 1
  G.Derives {.seed} {.link p.1 1} ∧ G.proof p ⊆ {.seed} ∪ {.link p.1 1} ∧ (G.redo p).card = 1
/-- A forest whose hashes ignore their inputs. -/
def deaf (P : ℕ) : HashGraph Site Node (Fin (P * 2 ^ 0) × Fin 1) fun _ : Option (List Node × ℕ) => Node :=
  forest (dag 1 false (fun v l => match v with | .link c 1 => some (l, c) | _ => none) fun _ => id) ∅ P 0 1
/-- It is valid and not binding, and one call gives all its public nodes. So KeyGeneration counts nodes, not calls. -/
def Deaf : Prop := ∀ P, (deaf P).Valid ∧ ¬ (deaf P).Binding ∧ ∀ g s, ∀ v ∈ (deaf P).pub, (deaf P).val g s v = g none
/-- An output that reads an unchecked node has two accepted values under every hash, and the finder names nothing. -/
def Unchecked : Prop := ∃ π π', ∀ g, (loose 1).Forked id (raw (.link · 1)) g (fun _ => none) 0 π π' ∧
  fixed g ((loose 1).finder 0 (fun _ => none) π π') = .pure none
/-- A valid graph whose one public node is also sent. A key without a value for it has two accepted outputs, and no collision. -/
def Unkeyed : Prop := let G : Sited (Fin 1) := { loose 1 with pub := {.link 0 1}, reads := fun _ => ∅ }
  G.Valid ∧ ∃ π π', ∀ g, G.Forked id (raw (.link · 1)) g (fun _ => none) 0 π π' ∧
    fixed g (G.finder 0 (fun _ => none) π π') = .pure none
/-- All that can be hashed from A is known from A. So x(c, 0) is known from x(c, 1), but not conversely. -/
def Knows : Prop :=
  (∀ (V Val Q : Type) (R : Q → Type) (D : Dag V Val R) (A W : Finset V), D.Derives A W → ∀ v ∈ A ∪ W, D.Known A v) ∧
  ∀ P h L c, 0 < L → (chains e P h L).Known {.link c 1} (.link c 0) ∧ ¬ (chains e P h L).Known {.link c 0} (.link c 1)
end Vrf.Hash.Graph.Witness
