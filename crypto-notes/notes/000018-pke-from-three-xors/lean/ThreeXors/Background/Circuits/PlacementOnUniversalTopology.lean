import ThreeXors.Background.Circuits.UniversalTopology
import Foundations.Circuit.Gates

/-! # Writing a circuit, with some inputs fixed, as a description

Lemma 12.11(b). A circuit has N hidden inputs, which are to be fixed, and l ≥ 1 public ones. Each hidden input, each
gate and each output gets a chain of its own in the universal topology. Every bit of the resulting description is a
constant or a hidden input, so the description is a projection of the fixed bits (`placementStatement`). -/

open scoped Classical

noncomputable section

namespace Pke

open Kdm

section Placement
variable {N l m t n i : ℕ}

/-- Gates of a chain computing `φ` of two sources, where a source is either a constant or a wire. -/
def opSources (φ : F2 → F2 → F2) (u v : F2 ⊕ ℕ) : ℕ → F2 → F2 → F2 :=
  opGates (fun a b => φ (u.elim id fun _ => a) (v.elim id fun _ => b)) (u.getRight?.getD 0) (v.getRight?.getD 0)

/-- A chain with these gates computes φ of its two sources. -/
theorem chain_opSources {gate : ℕ → ℕ → F2 → F2 → F2} {y : Fin n → F2} {φ : F2 → F2 → F2} {u v : F2 ⊕ ℕ} (hi : n ≤ i)
    (hu : u.getRight?.getD 0 < i) (hv : v.getRight?.getD 0 < i) (h : gate i = opSources φ u v) :
    chain 0 gate y i = φ (u.elim id (chain 0 gate y)) (v.elim id (chain 0 gate y)) := by
  rw [chain_opGates hi hu hv h]
  cases u <;> cases v <;> rfl

/-- Where the description keeps a wire of the circuit, when that wire is read after the first k gates: it is a constant
or has the number of a chain. The public inputs come first, then the hidden inputs, then the gates. -/
def source (k : ℕ) : (Fin N ⊕ Fin l) ⊕ F2 ⊕ Fin t → F2 ⊕ ℕ :=
  Sum.elim (Sum.elim (fun r => .inr (l + r)) fun i => .inr i)
    (Sum.elim .inl fun g => if g < k then .inr (l + N + g) else .inl 0)

/-- A source comes before the chain that reads it. -/
theorem source_lt {k : ℕ} (hl : 1 ≤ l) (hi : l + N + k ≤ i) (v : (Fin N ⊕ Fin l) ⊕ F2 ⊕ Fin t) :
    (source k v).getRight?.getD 0 < i := by
  rcases v with (r | j) | c | g <;> simp only [source, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> simp <;>
    omega

variable (C : Gates (Fin N ⊕ Fin l) (Fin m) t) (s : ℕ)

/-- The entry (a, b) of the truth table of the gate (i, j) in the description, as a constant or the index of a hidden
input. On the chain of a hidden input all entries are that input. The next chains apply the gates of the circuit, and
the last ones copy its outputs. -/
def Gates.entry (i j : ℕ) (a b : F2) : F2 ⊕ Fin N :=
  if h : i - l < N then .inr ⟨_, h⟩
  else if h : i - (l + N) < t then
    .inl (opSources (C.op ⟨_, h⟩) (source (i - (l + N)) (C.left ⟨_, h⟩)) (source (i - (l + N)) (C.right ⟨_, h⟩)) j a b)
  else if h : i - (l + s) < m then .inl (opSources (fun a _ => a) (source t (C.out ⟨_, h⟩)) (.inl 0) j a b)
  else .inl 0

variable {s} (x : Fin N → F2) (y : Fin l → F2) (hl : 1 ≤ l)
include hl

local notation "wire" => chain 0 (fun i j a b => Sum.elim id x (C.entry s i j a b)) y

/-- If the chains of the first `k` gates hold the values of these gates, then a source holds the value
of its wire. -/
theorem Gates.wire_source {k : ℕ} (h : ∀ g : Fin t, g < k → wire (l + N + g) = C.value (Sum.elim x y) g)
    (v : (Fin N ⊕ Fin l) ⊕ F2 ⊕ Fin t) : (source k v).elim id wire =
      v.elim (Sum.elim x y) (Sum.elim id fun g : Fin t => if g < k then C.value (Sum.elim x y) g else 0) := by
  rcases v with (r | j) | c | g
  · exact chain_const (Nat.le_add_right ..) (by omega) (by simp [entry])
  · exact chain_of_lt _ _ _ j.2
  · rfl
  · by_cases hg : g < k <;> simp [source, hg, h g]

/-- The chain of each gate holds the value of that gate. -/
theorem Gates.wire_gate (g : Fin t) : wire (l + N + g) = C.value (Sum.elim x y) g := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    have later : ¬l + N + g - l < N := by omega
    rw [chain_opSources (φ := C.op g) (by omega) (source_lt hl le_rfl (C.left g)) (source_lt hl le_rfl (C.right g))
      (by simp [entry, later]), C.wire_source x y hl ih, C.wire_source x y hl ih, value]
    rfl

/-- The last chains hold the outputs of the circuit, followed by zeros. -/
theorem Gates.wire_out (hs : N + t ≤ s) {m' : ℕ} (o : Fin m') :
    wire (l + s + o) = resize m m' (C.run (Sum.elim x y)) o := by
  have h₁ : ¬l + s + o - l < N := by omega
  have h₂ : ¬l + s + o - (l + N) < t := by omega
  rw [resize_apply]
  split_ifs with ho
  · rw [chain_opSources (φ := fun a _ => a) (v := .inl 0) (by omega) (source_lt (k := t) hl (by omega) (C.out ⟨o, ho⟩))
      (by simp; omega) (by simp [entry, h₁, h₂, ho]), C.wire_source x y hl fun g _ => C.wire_gate x y hl g]
    simp [run]
  · exact chain_const (by omega) (by omega) (by simp [entry, h₁, h₂, ho])

end Placement

namespace Kdm

/-- Lemma 12.11(b). The proof numbers the bits of the fixed argument and takes the truth tables from `Gates.entry`. -/
theorem placementStatement : CircuitsHaveDescriptions := by
  intro C _ n s m T f hf hs hn
  let e : Idx C ≃ Fin (len C) := Finite.equivFin _
  obtain ⟨G, run⟩ := hasCirc_iff_gates.1 hf
  let G' : Gates (Fin (len C) ⊕ Fin n) (Fin m) T := G.rename (Sum.map e Sigma.fst) fun o => ⟨o, ()⟩
  refine ⟨fun c q => let r := (rowEquiv _).symm q; (G'.entry s r.1 r.2.1 r.2.2.1 r.2.2.2).elim id fun j =>
    bit (e.symm j) c, .pi fun q => ?_, fun c x => funext fun o => (run_tables (fun i j a b =>
      (G'.entry s i j a b).elim id _) x o).trans ((G'.wire_out _ x hn (by omega) o).trans ?_)⟩
  · dsimp only
    generalize G'.entry s _ _ _ _ = v
    cases v
    exacts [.const _, IsProj.id.bit _]
  · rw [resize_self, Gates.run_rename]
    refine (congrArg (G.run · _) (funext fun i => ?_)).trans (congrFun (run (c, x)) ⟨o, ()⟩)
    cases i
    exacts [congrArg (bit · c) (e.symm_apply_apply _), rfl]

end Kdm

end Pke
