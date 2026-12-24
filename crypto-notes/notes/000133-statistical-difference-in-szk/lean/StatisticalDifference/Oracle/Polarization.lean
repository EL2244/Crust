import StatisticalDifference.Oracle.EntropySums
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.ZeroKnowledge.Polarization

/-!
# Hashing is black-box

The hashing of Section 2.5 uses the random inputs of the two samplers, but it only ever evaluates them. So an entropy gap can be
polarized when the samplers have an oracle. The library analyses the hashing for circuits of any size, so we may regard the
samplers as circuits, which are never written down.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {ι Q A : Type} [Coded Q] [Coded A] {e : ι → Tree} {O : ι → Q → A}

/-- The number `d a` is the statistical distance between two distributions of strings that can be sampled in polynomial time from
the code `e a`, with the oracle `O a`. -/
def ODistance (e : ι → Tree) (d : ι → ℝ) (O : ι → Q → A) : Prop :=
  ∃ (m : ι → ℕ) (D : ∀ a, F2 → Law (Str (m a))), PTime e m ∧
    (OSample (ext e fun _ => F2) (fun p => D p.1 p.2) fun p => O p.1) ∧ ∀ a, statDist (D a 0) (D a 1) = d a

/-- Any two functions are computed by circuits, which look the values up in a table. -/
theorem exists_circuits {n m : ℕ} (F : F2 → Str n → Str m) :
    ∃ circuit : F2 → Netlist (Fin n) (Fin m), (fun b => (circuit b).run) = F :=
  have table : PTime enc fun _ : Unit => F := .const F
  let ⟨circuit, _, run⟩ := PTime.exists_netlist (f := fun p : Σ _ : Unit, F2 => F p.2) table.unlam.unlam
  ⟨fun b => circuit ⟨(), b⟩, funext fun _ => run _⟩

/-- Both sides of the hashing experiment can be sampled, given a way to evaluate the two circuits. -/
theorem odistance_hashBias {C : ι → CircuitPair} {k : ι → ℕ} (hn : PTime e fun a => (C a).inputs)
    (hm : PTime e fun a => (C a).outputs) (hk : PTime e k)
    (hC : OTime (ext e fun a => Str (C a).inputs) (fun p b => ((C p.1).circuit b).run p.2) fun p => O p.1) :
    ODistance e (fun a => (C a).hashBias (k a)) O := by
  have graph : OSample e (fun a => law fun r => (r, fun b => ((C a).circuit b).run r)) O :=
    (OSample.of_psample (.unif (.cube hn))).map_otime _ (PTime.var.oTime.pair hC)
  let reveal (a : ι) (w : Str (C a).inputs × Str (C a).outputs) := (w, ((C a).circuit 0).run w.1)
  have one : OSample e (fun a => (C a).source.map (reveal a)) O := (graph.prod graph).map fun _ p => ((p.1.1, p.2.2 1), p.1.2 0)
  have many : OSample e (fun a => ((C a).source.iid (Fin (k a))).map fun w i => reveal a (w i)) O :=
    (OSample.pi (f := fun a (_ : Fin (k a)) => (C a).source.map (reveal a)) (.fin hk)
      (one.pull Sigma.fst ptree_ext)).congr fun a => (Law.pi_map (fun _ => (C a).source) fun _ => reveal a).symm
  have key : OSample e (fun a =>
      unif (Matrix (Fin (k a * (C a).inputs)) (Fin (k a) × (Fin (C a).inputs ⊕ Fin (C a).outputs)) F2)) O :=
    .of_psample (.unif (.matrix (by ptime) (by ptime)))
  have hashed := (key.prod many).map (fun _ p => (p.1, (fun i => (p.2 i).2), hashPairs p.1 fun i => (p.2 i).1))
    (by unfold hashPairs; ptime)
  have uniform := key.prod ((many.map fun _ w i => (w i).2).prod (.of_psample (.unif (.cube (hk.mulNat hn)))))
  obtain ⟨l, D, hl, hD, same⟩ := hashed.exists_strings uniform
  exact ⟨l, D, hl, hD, fun a => (same a).1⟩

/-- An entropy gap of either sign becomes a distance within `2⁻ᵘ` of 1 or of 0. -/
theorem OEntropy.polarize {q : ι → ℝ} {u : ι → ℕ} (h : OEntropy e q O) (hu : PTime e u) :
    ∃ d : ι → ℝ, ODistance e d O ∧ ∀ a, (1 ≤ q a → 1 - 1 / 2 ^ u a ≤ d a) ∧ (q a ≤ -1 → d a ≤ 1 / 2 ^ u a) := by
  obtain ⟨X, Y, hX, hY, gap⟩ := h
  obtain ⟨m, D, hm, hD, same⟩ := hX.exists_strings hY
  obtain ⟨n, F, hn, hF, draws⟩ := hD.common (f := D) (.const F2)
  choose circuit run using fun a => exists_circuits (F a)
  obtain rfl : (fun a b => (circuit a b).run) = F := funext run
  let C (a : ι) : CircuitPair := ⟨n a, m a, circuit a⟩
  refine ⟨_, odistance_hashBias (C := C) (k := fun a => (C a).copies (u a)) hn hm
    (by dsimp only [C, CircuitPair.copies, EntropyHashing.slack]; ptime) hF, fun a => ?_⟩
  rw [gap, ← (same a).2, draws, draws]
  exact (C a).hashBias_polarized rfl

end StatisticalDifference
