import Homomorphic.Efficiency.Strings
import Homomorphic.Gate.Gate
import Homomorphic.Voting.Scheme
import Shared.Complexity.PolyTime.Circuit.Netlist

/-! # The four algorithms take polynomial time

`PTime e f` says that `f a` is computed in polynomial time from the code `e a` of the parameters, and `ext e X` adds an input of the
type `X a` to this code. -/

set_option synthInstance.maxSize 1024

noncomputable section
namespace Homomorphic
open Complexity Cryptography

variable {α : Type} {e : α → Tree}

@[ptime] theorem ptime_walk {ι X : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (X a)]
    {s j : α → ℕ} {C : ∀ a, Gates (ι a) Unit (s a)} {op : ∀ a, Fin (s a) → X a → X a → X a} {input : ∀ a, ι a → X a}
    {const : ∀ a, F2 → X a} {le : ∀ a, j a ≤ s a} (short : Bounded e X) (hC : UGates e C)
    (hop : PTime (ext (ext (ext e fun a => Fin (s a)) fun p => X p.1) fun p => X p.1.1) fun p => op p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hinput : PTime e input) (hconst : PTime e const) (hj : PTime e j) :
    PTime e fun a => walk (C a) (op a) (input a) (const a) (j a) (le a) := by
  obtain ⟨_, _, _, _, _⟩ := hC
  have := hinput.listed
  unfold walk initial
  ptime

@[ptime] theorem ptime_layer {X : α → Type} [∀ a, Coded (X a)] {m s : α → ℕ} {C : ∀ a, Gates (Fin (m a)) Unit (s a)}
    {apply : ∀ a, (F2 → F2 → F2) → X a → X a → X a} {old : ∀ a, Wire (Fin (m a)) (s a) → X a} (hC : UGates e C)
    (happly : PTime (ext e fun a => (F2 → F2 → F2) × X a × X a) fun p => apply p.1 p.2.1 p.2.2.1 p.2.2.2) (hold : PTime e old) :
    PTime e fun a => layer (C a) (apply a) (old a) := by
  obtain ⟨_, _, _, _, -⟩ := hC
  have := hold.listed
  have : PTime (ext e fun a => Fin (s a) × Wire (Fin (m a)) (s a)) fun p => source p.2.1 p.2.2 := by unfold source; ptime
  unfold layer
  dsimp only
  ptime

/-- The gates of a circuit can be read off its description. -/
theorem uGates_of_ptime {m : α → ℕ} {C : ∀ a, Program (m a)} (h : PTime e C) : UGates e fun a => (C a).2 :=
  PTime.uGates (PTree.snd h)

section
variable {K Copy Public Secret Tables : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (Copy a)] [∀ a, Coded (Public a)]
  [∀ a, Coded (Secret a)] [∀ a, Coded (Tables a)] [∀ a, Zero (K a)]

/-- Keys and copies are short, and all operations take polynomial time. -/
structure Unreliable.IsEfficient (e : α → Tree) (U : ∀ a, Unreliable (K a) (Copy a) (Public a) (Secret a) (Tables a)) : Prop where
  keys : PUniform e K
  secrets : PUniform e Secret
  shortKeys : Bounded e K
  shortCopies : Bounded e Copy
  zero : PTime e fun a => (0 : K a)
  value : PTime (ext e fun a => K a × Copy a) fun p => (U p.1).value p.2.1 p.2.2
  const : PTime (ext e fun _ => F2) fun p => (U p.1).const p.2
  publish : PApprox (ext e K) fun p => (U p.1).publish p.2
  encrypt : PSample (ext e fun a => Public a × F2) fun p => (U p.1).encrypt p.2.1 p.2.2
  outKey : PTime (ext e Secret) fun p => (U p.1).outKey p.2
  tables : PApprox (ext e fun a => K a × K a × Secret a) fun p => (U p.1).tables p.2.1 p.2.2.1 p.2.2.2
  gate : PTime (ext e fun a => Tables a × (F2 → F2 → F2) × Copy a × Copy a) fun p => (U p.1).gate p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

namespace Unreliable.IsEfficient
variable {U : ∀ a, Unreliable (K a) (Copy a) (Public a) (Secret a) (Tables a)} {R w d j m : α → ℕ}
  {W : ∀ a, Gates (Ballot (R a)) Unit (w a)} {s : ∀ a, Fin (R a) → K a}

theorem pull {α' : Type} {e' : α' → Tree} (h : IsEfficient e U) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    IsEfficient e' fun a => U (φ a) where
  keys := h.keys.pull φ hφ
  secrets := h.secrets.pull φ hφ
  shortKeys := h.shortKeys.pull φ hφ
  shortCopies := h.shortCopies.pull φ hφ
  zero := h.zero.pull φ hφ
  value := h.value.pull _ (hφ.ext_map fun a => K a × Copy a)
  const := h.const.pull _ (hφ.ext_map fun _ => F2)
  publish := h.publish.pull _ (hφ.ext_map K)
  encrypt := h.encrypt.pull _ (hφ.ext_map fun a => Public a × F2)
  outKey := h.outKey.pull _ (hφ.ext_map Secret)
  tables := h.tables.pull _ (hφ.ext_map fun a => K a × K a × Secret a)
  gate := h.gate.pull _ (hφ.ext_map fun a => Tables a × (F2 → F2 → F2) × Copy a × Copy a)

@[ptime] theorem ptime_applyGate {T : ∀ a, Fin (R a) → Fin (w a) → Tables a} {g : α → F2 → F2 → F2} {c' c'' : ∀ a, Fin (R a) → Copy a}
    (time : IsEfficient e U) (hW : UGates e W) (hT : PTime e T) (hg : PTime e g) (h' : PTime e c') (h'' : PTime e c'') :
    PTime e fun a => (U a).applyGate (W a) (T a) (g a) (c' a) (c'' a) := by
  have := time.shortCopies; have := time.const; have := time.gate; have := hW.size; have := hW.op; have := hW.out; have := hT.listed
  unfold applyGate evalCircuit ballot
  ptime

@[ptime] theorem ptime_evaluate {T : ∀ a, Fin (d a) → Fin (R a) → Fin (w a) → Tables a} {C : ∀ a, Gates (Fin (m a)) Unit (j a)}
    {c : ∀ a, Fin (m a) → Fin (R a) → Copy a} (time : IsEfficient e U) (hR : PTime e R) (hW : UGates e W) (hT : PTime e T)
    (hC : UGates e C) (hc : PTime e c) : PTime e fun a => (U a).evaluate (W a) (T a) (C a) (c a) := by
  have := time.shortCopies; have := time.const; have := hC.size; have := hC.out
  have := hc.listed; have := PTime.of_listed_fin hT.listed
  unfold evaluate initial
  ptime

@[ptime] theorem ptime_levelKeys {σ : ∀ a, Fin (d a) → Fin (R a) → Fin (w a) → Secret a} {le : ∀ a, j a ≤ d a} (time : IsEfficient e U)
    (hW : UGates e W) (hs : PTime e s) (hσ : PTime e σ) (hj : PTime e j) :
    PTime e fun a => (U a).levelKeys (W a) (s a) (σ a) (j a) (le a) := by
  have := time.shortKeys; have := time.zero; have := time.outKey; have := hW.size; have := hW.out; have := hs.listed
  unfold levelKeys nextKeys circuitKey wireKeys ballot
  ptime

@[ptime] theorem papprox_levelTables {σ : ∀ a, Fin (R a) → Fin (w a) → Secret a} (time : IsEfficient e U) (hW : UGates e W)
    (hs : PTime e s) (hσ : PTime e σ) : PApprox e fun a => (U a).levelTables (W a) (s a) (σ a) := by
  have := time.shortKeys; have := time.zero; have := time.outKey; have := time.tables
  have := hW.size; have := hW.left; have := hW.right; have := hs.listed
  unfold levelTables circuitTables wireKeys ballot
  ptime

/-- If the gate is efficient, then so is the scheme. -/
theorem leveled [∀ a, Finite (K a)] [∀ a, Finite (Secret a)] [∀ a, Nonempty (Secret a)] (time : IsEfficient e U) (hR : PTime e R)
    (hW : UGates e W) (hd : PTime e d) : Scheme.AlmostEfficient e fun a => (U a).leveled (W a) (d a) := by
  constructor <;> dsimp only [Unreliable.leveled]
  · have := time.keys; have := time.secrets; have := time.publish; have := hW.size
    ptime
  · have := time.encrypt
    ptime
  · exact (PTime.const 1).pair ((time.pull _ ptree_ext).ptime_evaluate hR.weaken (hW.pull _ ptree_ext) PTime.var.fst.snd
      (uGates_of_ptime (by ptime)) (by ptime))
  · have := time.value
    unfold plaintext
    ptime

end Unreliable.IsEfficient
end

variable {D : α → ℕ → Shape} {I : α → ℕ}

@[ptime] theorem ptime_tensor {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {v' v'' : ∀ a, ι a → F2} {y' y'' : α → F2}
    (hv' : PTime e v') (hy' : PTime e y') (hv'' : PTime e v'') (hy'' : PTime e y'') :
    PTime e fun a => tensor (v' a) (y' a) (v'' a) (y'' a) := by
  have := hv'.listed
  unfold tensor
  ptime

@[ptime] theorem ptime_expand {D : α → Shape} {g : α → F2 → F2 → F2} {c' c'' : ∀ a, Light (D a)} (hD : PTime e D) (hg : PTime e g)
    (h' : PTime e c') (h'' : PTime e c'') : PTime e fun a => expand (g a) (c' a) (c'' a) := by
  unfold expand
  ptime

@[ptime] theorem ptime_stageKey {σ : ∀ a, GateSecret (D a) (I a)} {j : α → ℕ} {le : ∀ a, j a ≤ I a}
    (hD : PTime (ext e fun _ => ℕ) fun p => D p.1 p.2) (hσ : PTime e σ) (hj : PTime e j) :
    PTime e fun a => stageKey (σ a) (j a) (le a) :=
  ptime_scan (X := fun a j => Key (D a j)) (step := fun a i _ => (σ a).2 i) (by ptime) (by ptime) hσ.fst hj

@[ptime] theorem ptime_gate {T : ∀ a, GateTables (D a) (I a)} {g : α → F2 → F2 → F2} {c' c'' : ∀ a, Light (D a (I a))}
    (hD : PTime (ext e fun _ => ℕ) fun p => D p.1 p.2) (hI : PTime e I) (hT : PTime e T) (hg : PTime e g) (h' : PTime e c')
    (h'' : PTime e c'') : PTime e fun a => gate (T a) (g a) (c' a) (c'' a) :=
  ptime_scan (X := fun a j => Light (D a j)) (step := fun a i c => combine ((T a).2 i) (vector c) c.2)
    (start := fun a => combine (T a).1 (expand (g a) (c' a) (c'' a)) 0) (by ptime) (by ptime) (by ptime) hI

theorem legible_key {D : α → Shape} (hD : PTime e D) : Legible e fun a => Key (D a) := by ptime

theorem legible_light {D : α → Shape} (hD : PTime e D) : Legible e fun a => Light (D a) := by ptime

theorem legible_table {D : α → Shape} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] (hD : PTime e D) (hι : Listed e ι) :
    Legible e fun a => Table (D a) (ι a) := by ptime

theorem legible_gateTables (hD : PTime (ext e fun _ => ℕ) fun p => D p.1 p.2) (hI : PTime e I) :
    Legible e fun a => GateTables (D a) (I a) :=
  (legible_table (D := fun a => D a 0) (ι := fun a => Monomial (D a (I a))) (by ptime) (by ptime)).prod <|
    .pi (Z := fun a (i : Fin (I a)) => Table (D a (i + 1)) (Variable (D a i))) (.fin hI) <|
      legible_table (D := fun p : Σ a, Fin (I a) => D p.1 (p.2 + 1)) (ι := fun p => Variable (D p.1 p.2)) (by ptime) (by ptime)

theorem sparseGate_isEfficient (hD : PTime (ext e fun _ => ℕ) fun p => D p.1 p.2) (hI : PTime e I) :
    Unreliable.IsEfficient e fun a => sparseGate (D a) (I a) := by
  have keys : PApprox e fun a => (unif (Key (D a 0))).prod (Law.pi fun i : Fin (I a) => unif (Key (D a (i + 1)))) := by ptime
  have : PUniform e fun a => GateSecret (D a) (I a) :=
    ⟨inferInstance, inferInstance, keys.congr fun a => by rw [← unif_pi, unif_prod_unif]⟩
  constructor <;> (try dsimp only [sparseGate, gateTables, encrypt]) <;> ptime

end Homomorphic
