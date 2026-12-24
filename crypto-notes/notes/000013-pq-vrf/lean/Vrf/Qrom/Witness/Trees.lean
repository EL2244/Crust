import Vrf.Qrom.Proof.Normal.TreesAsk
import Vrf.Vole.Gadget.Main
import Vrf.Vole.Proof.CompleteAlg
/-! # The premises on proofs in superposition hold together -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees.Witness
open Classical Vrf.Core Function Fintype
open Common hiding right
open Vole (Shape Rel Bits F2 Whole Pt Space Tr Idx)

abbrev Byte := Bits (Fin 8)
/-- The key is two bytes: the value on B, and the value of the one input outside B. -/
@[reducible] def values : System Empty Nothing :=
  { Pub := Unit, σ := Byte × Byte, Entry := Unit, Out := Byte, Act := Empty, Ans := Nothing, Peek := Unit, Seen := fun _ => Byte,
    start := ((), ·) <$> sample (unif _), output := fun _ _ s => pure (some s.1), peek := fun _ _ s => pure s.2,
    act := fun _ a => a.elim, done := fun _ _ => true, opens := fun _ _ => False }
/-- The simulator keeps a byte of its own for the peek. -/
def sim : values.Sim :=
  { τ := Unit, Z := Unit, V := fun _ => Byte, ν := fun _ => unif _, start := pure ((), ()), oracle := fun x => x.elim,
    defined := fun _ _ => pure true, agrees := fun a => a.elim, act := fun a => a.elim, keeps := fun a => a.elim,
    peek := fun _ _ => left (right (call (R := fun _ => Byte) ())) }
abbrev G := Vole.Crt.even 9 112
/-- The witness of the statement v is a one followed by v. -/
def word (v : Byte) : Bits (Option (Fin 8)) := fun i => i.elim 1 v
abbrev rel : Rel G.K (Empty ⊕ Option (Fin 8)) Empty :=
  Vole.plain (St := Byte) (NH := Empty) (fun v i x => x (.inr i) + algebraMap F2 G.K (word v i)) fun _ => nofun
abbrev Leaf := Σ i, Idx (G.n i)
abbrev Long := Bits (Fin 256)
abbrev shape := G.whole (Option (Fin 8)) Empty (Bits (Fin 128)) Long 0 4
abbrev Script := Vole.Script (S := shape) rel Byte
instance : Finite Script :=
  have : Finite shape.First := @Finite.instProd _ _ Pi.finite inferInstance
  have : Finite (Byte × Byte × shape.First × Unit) := inferInstance
  inferInstanceAs (Finite ((Byte × Byte × shape.First × Unit) ×
  Option ((Fin 4 → G.K) × (Fin 4 → G.K) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 0 → G.K) × G.K)))
instance : Fintype Script := .ofFinite _
instance : Nonempty Script := ⟨(((0 : Byte), 0, (fun _ _ => 0, 0, 0), ()), none, fun _ => none, none)⟩
/-- Seeds of 128 bits, keys and commitments of 256 bits, and residue masks at nine groups. -/
@[reducible] def form (tree : Tr Leaf Leaf × Tr Leaf Leaf) (formed : Tr.Formed tree) : Whole :=
  { G, Tail := Option (Fin 8), Pad := Empty, Com := Long, dm := 0, ln := 4, t := 1, Seed := Bits (Fin 128), P := Leaf, R := rel,
    z := { Salt := Byte, Sent := Unit, D := Script, Key := Long, counters := 2 ^ 32, num := 1, den := 2 ^ 16, covers := true, binds := true },
    co := .keyed () 0, sa := .direct (Equiv.prodUnique _ _).toEmbedding, tree, cap := 2 ^ 20, formed }
/-- The value comes from one peek, and the test evaluates the relation. -/
def subject : Subject (Sh := shape) values rel :=
  { C := Unit, Val := Byte, look := fun _ _ => call (R := Two Nothing fun _ => Byte) (.inr ()), st := fun _ _ v => v,
    say := fun _ => ((), fun _ _ => ()), wit := fun _ _ v => Sum.elim nofun (word v),
    test := fun _ _ v δ => pure (if word v = δ then some (Sum.elim nofun (word v)) else none) }
/-- All premises of Page hold, with labels, with a transcript that is written one to one, and with no flaw. -/
def Claim : Prop := ∃ tree formed, Form (form tree formed) ∧ Nonempty (Script ↪ (form tree formed).z.D) ∧ Nonempty shape.E ∧
  subject.Fair 1 ∧ Env.closed.Pr subject.flawed = 0 ∧ sim.Still (fun _ => unif Byte) 1 ∧ (∀ c t, NoDraw (sim.defined c t)) ∧
  (∀ l c, ¬ values.opens l c) ∧ Spread (unif Byte) (1 / 256)

/-- A comb whose nodes are named by leaves. -/
def comb {ι : Type} (x : ι) : List ι → Tr ι ι | [] => .leaf x | y :: l => .node x (.leaf x) (comb y l)
theorem comb_leaves {ι : Type} (x : ι) (l) : (comb x l).leaves = x :: l := by
  induction l generalizing x <;> simp [comb, Tr.leaves, *]
theorem comb_nodes {ι : Type} (x : ι) (l) : (comb x l).nodes = (x :: l).dropLast := by
  induction l generalizing x <;> simp [comb, Tr.nodes, *]
theorem exists_formed (ι : Type) [Fintype ι] (h : 2 ≤ card ι) : ∃ t : Tr ι ι × Tr ι ι, Tr.Formed t := by
  have n := (Finset.univ : Finset ι).nodup_toList
  have m : ∀ x, x ∈ (Finset.univ : Finset ι).toList := by simp
  have k := (Finset.univ : Finset ι).length_toList
  rcases e : (Finset.univ : Finset ι).toList with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rw [e] at n m k
  · simp at k; omega
  · simp at k; omega
  · exact ⟨(.leaf x, comb y l), by simpa [Tr.leaves, comb_leaves] using n, by simpa [Tr.leaves, comb_leaves] using m,
      by rw [comb_nodes]; exact n.of_cons.sublist (List.dropLast_sublist _)⟩
theorem finite_pt {S : Shape} (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) [Finite R.St] [Finite R.M0] [Finite R.Msg] [Finite X.N]
    [Finite X.Tag] : Finite (Pt R X) := by
  have f {α} [Finite α] (g : α → Pt R X) := Set.finite_range g
  refine .of_finite_univ (((((((((((((((f fun a : _ × _ => .salt a.1 a.2).union (f fun a : _ × _ × _ => .coins a.1 a.2.1 a.2.2)).union
    (f fun a : _ × _ => .keyed a.1 a.2)).union (f fun a : _ × _ × _ => .node a.1 a.2.1 a.2.2)).union
    (f fun a : _ × (Σ i, Idx (S.n i)) × _ => .leaf a.1 a.2.1.1 a.2.1.2 a.2.2)).union
    (f fun a : _ × _ × _ × _ => .label a.1 a.2.1 a.2.2.1 a.2.2.2)).union (f fun a : _ × _ × _ × _ => .first a.1 a.2.1 a.2.2.1 a.2.2.2)).union
    (f fun a : _ × _ × _ × _ => .second a.1 a.2.1 a.2.2.1 a.2.2.2)).union (f fun a : _ × _ × _ => .next a.1 a.2.1 a.2.2)).union
    (f fun a : _ × _ × _ => .third a.1 a.2.1 a.2.2)).union (f .one)).union (f fun a : _ × _ => .ask a.1 a.2)).union (f .chi)).union
    (f fun a : _ × _ => .grind a.1 a.2)).union (f fun a : _ × _ => .delta a.1 a.2) |>.subset fun z _ => ?_)
  cases z <;> simp only [Set.mem_union, Set.mem_range, Prod.exists, Sigma.exists, reduceCtorEq, exists_false, or_false, false_or]
  all_goals repeat constructor
theorem claim : Claim := by
  obtain ⟨tree, formed⟩ := exists_formed Leaf (by rw [Vole.card_leaves]; decide)
  have fair : subject.Fair 1 := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩, fun _ _ _ _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ a => a.elim⟩
  refine ⟨tree, formed, ⟨⟨Vole.Crt.exact_9_112, ⟨fun v _ i w u => ?_, fun _ _ _ => nofun⟩, @finite_pt _ _ _ (inferInstanceAs (Finite Byte)) (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Leaf)) (inferInstanceAs (Finite (Option _))), trivial, rfl⟩, rfl, rfl⟩,
    ⟨.refl _⟩, ?_, fair, ?_, ?_, fun _ _ => trivial, fun _ _ => id, fun a => by simp [ZMod.card]⟩
  · exact ⟨.C (w (.inl (.inr i))) + .X * .C (u (.inl (.inr i))) + .C (algebraMap F2 G.K (word v i)), by compute_degree!,
      fun t => by simp [rel, Vole.plain]; ring⟩
  · exact (Nat.card_pos_iff.1 (by rw [(Vole.Crt.exact_sets (9, 112) (by decide)).2.1]; decide)).1
  · have ok (y) : Sound subject (fun _ => ()) y := fun c => ⟨fun _ => ⟨fun i => Vole.add_self2 _, fun _ _ => nofun⟩,
      fun _ => ⟨fun e => one_ne_zero (congrFun e none), fun _ => rfl⟩⟩
    rw [Env.Pr, Env.closed, Env.law_fixed, fixed_flawed _ fair, ← mean_ind_true, mean_map, (mean_ind_eq_zero ..).2 fun y _ n => n (ok y)]
    rfl
  · rintro (x | e | a | p) s m <;> first | exact x.elim | cases m | skip
    exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
end Vrf.Qrom.Normal.Trees.Witness
