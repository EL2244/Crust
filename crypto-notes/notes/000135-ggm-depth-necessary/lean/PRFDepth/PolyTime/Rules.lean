import PRFDepth.Machines
import Shared.Complexity.Classes.Oracle
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Efficient
import Shared.Cryptography.Sampling
import Shared.LinearAlgebra.Growth
/-!
# Rules for polynomial time

We use the calculus of the shared library. `PTime e F` says that `F a` is computed in polynomial time from the code `e a`,
and `ext e X` is the code with one more variable. `OTime e F O` allows calls to the oracle `O a`. The code does not show the
oracle, so one machine has to serve all oracles.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared

variable {α : Type} {e : α → Tree} {n : α → ℕ} {P m : ℕ → ℕ}

/-! ## Polynomial bounds -/

theorem pbound_comp (hP : PolyBounded P) (hn : PBound e n) : PBound e fun a => P (n a) :=
  let ⟨c, le⟩ := hP
  ((hn.pow c).add (.const c)).of_le fun a => le (n a)

theorem exists_polyBounded {b : α → ℕ} (h : PBound (fun a => enc (n a)) b) : ∃ P, PolyBounded P ∧ ∀ a, b a ≤ P (n a) :=
  let ⟨c, le⟩ := h
  ⟨fun n => (2 * n + 1 + 1) ^ c, by fun_prop, by simpa only [size_enc_nat] using le⟩

theorem polyBounded_of_polyTime (h : PolyTime P) : PolyBounded P := polyBounded_of_pbound h.ptime.pbound

/-- A string of polynomial length has a short code, even if its length cannot be computed. -/
theorem psize_point {p : α → Point} (h : PBound e fun a => (p a).1) : PSize e p :=
  let ⟨_, hb, le⟩ := Bounded.uniform (e := e) (β := fun _ k => Str k) (by ptime) h
  (h.size_enc_nat.add (hb.of_le fun a => le a _ le_rfl (p a).2)).add (.const 1)

/-! ## Numbering a small type -/

/-- The elements of a finite type, numbered in the order of their codes. -/
def numbering {D : Type} [Coded D] [Finite D] [DecidableEq D] {d : ℕ} (card : Nat.card D = d) : D ≃ Fin d :=
  (nodup_allOf.getEquivOfForallMemList _ mem_allOf).symm.trans (finCongr (length_allOf.trans card))

section
variable {D : α → Type} [∀ a, Coded (D a)] [∀ a, Finite (D a)] [∀ a, DecidableEq (D a)] {card : ∀ a, Nat.card (D a) = n a}

@[ptime] theorem ptime_numbering {x : ∀ a, D a} (hD : Listed e D) (hx : PTime e x) :
    PTime e fun a => numbering (card a) (x a) := (PTime.idxOf hx (.allOf hD) :)

@[ptime] theorem ptime_numbering_symm {i : ∀ a, Fin (n a)} (hD : Listed e D) (hi : PTime e i) :
    PTime e fun a => (numbering (card a)).symm (i a) := (PTime.allOf hD).getElem hi.finVal

end

/-! ## Programs with an oracle -/

section
variable {Q A : Type} [Coded Q] [Coded A] {O : α → Q → A} {X S : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (S a)]

/-- First compute `x`, and then the `rest`. -/
theorem otime_let {F : ∀ a, S a} (X : α → Type) [∀ a, Coded (X a)] (x : ∀ a, X a) (rest : ∀ a, X a → S a) (hx : OTime e x O)
    (hrest : OTime (ext e X) (fun p => rest p.1 p.2) fun p => O p.1)
    (same : ∀ a, F a = rest a (x a) := by exact fun _ => rfl) : OTime e F O := (hx.bind rest hrest).congr same

/-- A loop along a list, whose states stay small. -/
theorem otime_foldl {step : ∀ a, S a → X a → S a} {start : ∀ a, S a} {l : ∀ a, List (X a)} {I : ∀ a, S a → Prop}
    (small : SmallIf e I) (invariant : ∀ a i, I a (((l a).take i).foldl (step a) (start a)))
    (hl : PTime e l) (hstart : PTime e start)
    (hstep : OTime (ext (ext e S) fun p => X p.1) (fun p => step p.1.1 p.1.2 p.2) fun p => O p.1.1) :
    OTime e (fun a => (l a).foldl (step a) (start a)) O := by
  obtain ⟨b, hb, le⟩ := small
  let state (a : α) (i : ℕ) := ((l a).take i).foldl (step a) (start a)
  refine (OTime.trajectory (σ := state) hl.length hstart hb (fun a i _ => le a _ (invariant a i)) ?_).congr
    fun a => by simp [state]
  let code (p : Σ a, Fin (l a).length) : Tree := enc ((e p.1, p.2.val), state p.1 p.2)
  have index : PTime code fun p => p.2.val := PTree.self.fst.snd
  have item : PTime code fun p => (l p.1)[p.2.val] := (hl.pull (e' := code) Sigma.fst PTree.self.fst.fst).getElem index
  refine (hstep.pull (e' := code) (fun p => ⟨⟨p.1, state p.1 p.2⟩, (l p.1)[p.2.val]⟩)
    ((PTree.self.fst.fst.node PTree.self.snd).node item)).congr fun p => ?_
  simp only [state, List.take_succ_eq_append_getElem p.2.2, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A table of strings, entry by entry. -/
theorem otime_table {M : α → ℕ} {F : ∀ a, Fin (n a) → Str (M a)} (hn : PTime e n) (hM : PTime e M)
    (hF : OTime (ext e fun a => Fin (n a)) (fun p => F p.1 p.2) fun p => O p.1) : OTime e F O :=
  ((OTime.map hn.finRange hF).apply fun a l (i : Fin (n a)) => l.getD i fun _ => 0).congr fun a => by simp

end

/-! ## Calls to the generator and to the adversary -/

/-- An oracle together with an adversary. -/
structure Game.World (G : Game m) where
  oracle : Oracle m
  adversary : G.Adversary

variable {G : Game m}

/-- The generator at the length `k`. -/
def Oracle.at (f : Oracle m) (k : ℕ) (z : Str k) : Str (m k) := f ⟨k, z⟩

/-- All that a reduction sees of the world. -/
def Game.World.both (w : G.World) := G.both w.oracle w.adversary

variable [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] {w : α → G.World}

theorem otime_answer {p : α → Point} (hp : PTime e p) (short : PBound e fun a => m (p a).1) :
    OTime e (fun a => (w a).oracle.answer (p a)) fun a => (w a).both :=
  OTree.comp (OTime.ask_of_short (O := fun a => (w a).both) (q := fun a => .inl (p a)) hp.inl
    (((PBound.const 1).add (psize_point (p := fun a => (w a).oracle.answer (p a)) short)).add (.const 1)))
    PTree.self.snd.oTree

@[ptime] theorem otime_generator {z : ∀ a, Str (n a)} (hz : PTime e z) (hm : PTime e fun a => m (n a)) :
    OTime e (fun a => (w a).oracle.at (n a) (z a)) fun a => (w a).both :=
  OTree.comp (otime_answer (p := fun a => ⟨n a, z a⟩) (PTree.node (PTime.of_listed_fin hz.listed) hz) hm.pbound)
    PTree.self.snd.oTree

theorem otime_adversary {x : ∀ a, G.Input (n a)} (hn : PTime e n) (hx : PTime e x)
    (short : Bounded e fun a => G.Output (n a) := by dsimp only; ptime) :
    OTime e (fun a => (w a).adversary (n a) (x a)) fun a => (w a).both :=
  OTree.comp (OTime.ask_of_short (O := fun a => (w a).both) (q := fun a => .inr ⟨n a, x a⟩) (.inr (PTree.node hn hx))
    (((PBound.const 3).add (hn.size.pair (short.psize fun a => (w a).adversary (n a) (x a)))).add (.const 1)))
    PTree.self.snd.snd.oTree

/-! ## Constructions, round by round -/

/-- A construction runs in polynomial time if it keeps a short state, from which it works out the calls of the next round. -/
theorem Construction.runsInPolyTime_of_states {F : Construction m} [∀ n, Coded (F.Domain n)] {r : ℕ → ℕ}
    (S : (Σ n, Str (F.keyLength n) × F.Domain n) → Type) [∀ x, Coded (S x)] (start : ∀ x, S x)
    (calls : ∀ x, S x → List Point) (next : ∀ x, S x → List Point × ℕ → S x) (output : ∀ x, S x → Point)
    (correct : ∀ x (f : Oracle m), output x ((List.range (r x.1)).foldl
      (fun s i => next x s ((calls x s).map f.answer, i)) (start x)) = ⟨_, F.eval x.1 f x.2.1 x.2.2⟩)
    (hr : PolyTime r) (hS : Bounded enc S) (hstart : PTime enc start)
    (hcalls : PTime (ext enc S) fun p => calls p.1 p.2)
    (hnext : PTime (ext (ext enc S) fun _ => List Point × ℕ) fun p => next p.1.1 p.1.2 p.2)
    (houtput : PTime (ext enc S) fun p => output p.1 p.2) : F.RunsInPolyTime r := by
  let state (x) (answers : List (List Point)) : S x := answers.zipIdx.foldl (next x) (start x)
  have input : PTree (enc : (Σ n, Str (F.keyLength n) × F.Domain n) × List (List Point) → Tree) fun p => enc p.1 :=
    PTree.self.fst
  have hstate : PTime (enc : (Σ n, Str (F.keyLength n) × F.Domain n) × List (List Point) → Tree) fun p => state p.1 p.2 :=
    PTime.foldl (f := fun p : _ × List (List Point) => next p.1) (hS.pull _ input) (PTime.self.snd.zipIdx (.const 0))
      (hstart.pull _ input) (hnext.pull _ ((input.ext_map S).ext_map fun _ => List Point × ℕ))
  let M : OracleAlgorithm (Σ n, Str (F.keyLength n) × F.Domain n) (List Point) (List Point) Point :=
    ⟨fun x => r x.1, fun x l => calls x (state x l), fun x l => output x (state x l)⟩
  have states (f : Oracle m) (x) (j : ℕ) : state x (M.answers (List.map f.answer) x j) =
      (List.range j).foldl (fun s i => next x s ((calls x s).map f.answer, i)) (start x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, ← ih]
      simp [state, OracleAlgorithm.answers, List.zipIdx_append, M]
  obtain ⟨b, ⟨c, hb⟩, le⟩ := PBound.exists_forall_le hcalls.size hS
  refine ⟨M, ⟨(hr.call PTime.self.sigmaFst).polyTime, (hcalls.substAlong (f := calls) _ input hstate).polyTime,
    (houtput.substAlong (f := output) _ input hstate).polyTime, c, fun x l _ => ?_⟩, fun n key x => ⟨le_rfl, fun f => ?_⟩⟩
  · simpa only [codeLength_eq] using (le ⟨x, state x l⟩).trans (hb x)
  · exact (congrArg (output _) (states f ..)).trans (correct ⟨n, key, x⟩ f)

end PRFDepth
