import Vrf.Transparency.Quantum.Statement.Blank
import Vrf.Transparency.Quantum.Statement.Join
import Vrf.Transparency.Statement.Running
import Vrf.Transparency.Statement.AesSystem
/-! # The directory's proofs on hashed trees, against quantum queries

Two forms: digests with a hash for each round, and a running transcript. In both, the hash of a label covers the commitments. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists

section List
variable {F : Whole} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z} (U : L.Use Wit)
/-- The pad of an element of a message is shifted by that element, at the challenges before it. -/
def blank : Blank (S := (wrap F L).S) L.rel Wit where
  str s w := Sum.elim 0 (U.fill s w)
  say s w := L.say s (Sum.elim 0 (U.fill s w))
  blank _ := L.blank
  read _ := U.read
  shift s w l p := (L.say s (Sum.elim 0 (U.fill s w))).2 0 (l.drop (l.length - (z.steps.idxOf p.1 + 1))) (Fin.ofNat 2 p.2)
/-- The simulators of `Use.system` and `Use.running`. A query to the hash of a label is a guess at the whole witness. -/
def tester := (blank U).tester (hashedTells (wrap F L).faker ⟨fun _ _ => none, fun _ _ _ => none⟩) False
def testerRunning (e : Writes F L) := (blank U).tester (hashedTells
  (wholeFaker F.G (wrap F L).z F.tree F.cap (Vole.running (S := (wrap F L).S) L.rel _ e) e rfl (wrap F L).sa (wrap F L).co)
  ⟨fun _ _ => none, fun _ _ _ => none⟩) False
end List

section Directory
variable (F : Whole) {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} (e : C.Exact (F.dm + 1)) {rel : S → Key × Key → Prop}
abbrev use (j : Job C rel) := (j.live F).use ((j.live F).faithful e) j.π
/-- With digests the system is `directory`. -/
def digestTester (J : I → Job C rel) := joinedTester (fun i => (J i).piece F e) fun i => tester (use F e (J i))
/-- The same job on a running transcript. -/
def runningPiece (j : Job C rel) (w : Writes F ((j.live F).lists C)) : Piece rel :=
  ⟨_, _, _, _, Pt.law, _, (use F e j).running w, (j.claim ·.1), (j.turn ·.1), (j.iff ·.1)⟩
variable (J : I → Job C rel) (w : (i : I) → Writes F (((J i).live F).lists C))
def running := joined fun i => runningPiece F e (J i) (w i)
def runningLaw := joinedLaw fun i => runningPiece F e (J i) (w i)
def runningTester := joinedTester (fun i => runningPiece F e (J i) (w i)) fun i => testerRunning (use F e (J i)) (w i)
end Directory

/-- The page's sizes, labels whose hash covers the commitments, finitely many addresses of nodes and at most `2^15` leaves. -/
structure Covered (F : Whole) : Prop extends Sized F where
  (covers : F.z.covers) (nodes : Finite F.P) (leaves : ∑ i, 2 ^ (F.G.n i + 1) ≤ 2 ^ 15)
/-- Hiding at the work `W` for `n` proofs: hidden seeds, lists of commitments, two proofs with one salt, and giving up. -/
def hideErr (stuck W n : ℝ) : ℝ := √(W / 2 ^ 128) + 8 * √W / 2 ^ 128 + n ^ 2 / 2 ^ 127 + 2 * n * stuck + 1 / 2 ^ 230
/-- **Digests.** With at most `r` rounds, each error counts once for each shape. -/
def Digests : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y) (e : C.Exact (F.dm + 1))
    (rel : S → Key × Key → Prop) (J : I → Job C rel) (r : ℕ), Covered F → (∀ i, Finite (J i).A.St ∧ (J i).z.steps.length ≤ r) →
  let Γ := directory F e J; let T := digestTester F e J; let E₀ := Env.random (directoryLaw F e J)
  Sound Γ E₀ (fun q d h => let W := Core.work q d (h + 2 * calls F r)
    card I * (W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4))) ∧
  (∀ keep, Hides Γ T E₀ keep fun q d h n => let W := Core.work q d h
    card I * (hideErr F.faker.stuck W n + chained (r + 3) (2 ^ 256) W n)) ∧
  Lawful Γ T (calls F r + 2 * F.z.counters) (calls F r) (calls F r)
/-- **A running transcript.** No term grows with the rounds. -/
def Running : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y) (e : C.Exact (F.dm + 1))
    (rel : S → Key × Key → Prop) (J : I → Job C rel) w (r : ℕ), Covered F → (∀ i, Finite (J i).A.St ∧ (J i).z.steps.length ≤ r) →
  let Γ := running F e J w; let T := runningTester F e J w; let E₀ := Env.random (runningLaw F e J w)
  Sound Γ E₀ (fun q d h => card I * (3 * Core.work q d (h + 2 * calls F r) / 2 ^ 128)) ∧
  (∀ keep, Hides Γ T E₀ keep fun q d h n => card I * hideErr F.faker.stuck (Core.work q d h) n) ∧
  Lawful Γ T (calls F r + 2 * F.z.counters) (calls F r) (calls F r)

/-! ## ref.py's parameters -/
def Tr.relabel {P P' ι : Type} (f : P → P') : Tr P ι → Tr P' ι
  | .leaf x => .leaf x | .node p l r => .node (f p) (Tr.relabel f l) (Tr.relabel f r)
theorem Tr.relabel_spec {P P' ι : Type} (f : P → P') (t : Tr P ι) : (Tr.relabel f t).leaves = t.leaves ∧ (Tr.relabel f t).nodes = t.nodes.map f := by
  induction t <;> simp_all [Tr.relabel, Tr.leaves, Tr.nodes]
/-- The same tree, with its nodes numbered, labels whose hash covers the commitments, and `b` bits for a digest or a transcript. -/
@[reducible] def covering (F : Whole) (b : ℕ) : Whole :=
  let l := F.tree.1.nodes ++ F.tree.2.nodes
  let f (p : F.P) : Fin (l.length + 1) := ⟨l.idxOf p, Nat.lt_succ_of_le List.idxOf_le_length⟩
  { F with
    z := { F.z with covers := true, D := Bits (Fin b), finD := inferInstance, neD := inferInstance }
    P := Fin (l.length + 1)
    tree := (Tr.relabel f F.tree.1, Tr.relabel f F.tree.2)
    formed := by
      simp only [Tr.Formed, Tr.relabel_spec, ← List.map_append]
      exact ⟨F.formed.1, F.formed.2.1, F.formed.2.2.map_on fun _ a _ _ e => (List.idxOf_inj a).1 (congrArg Fin.val e)⟩ }
/-- Both sets are covered, with the counts and the chance of giving up of `padded`. -/
def CoveredAt : Prop := ∀ c t b, 256 ≤ b → Covered (covering (padded 8 9 106 c t) b) ∧ Covered (covering (padded 14 10 109 c t) b) ∧
  ∀ dm g cap r, calls (covering (padded dm g cap c t) b) r = 90752 + 2 * r ∧
    (covering (padded dm g cap c t) b).faker.stuck = (padded dm g cap c t).faker.stuck
end Vrf.Transparency.Post
