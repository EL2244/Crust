import OwnKey.MixedCipher.KnownPairs
import Shared.Complexity.Circuit.Gates

/-! # Running a circuit on labels

The garbler computes the mask of every wire from the masks of the inputs and a public string. The evaluator knows the
input bits and their labels. From known plaintexts it makes a uniform public string together with the label of the
output.

The paper first rewrites the circuit with XOR and AND gates. Here each gate is written as a polynomial in its two
inputs, which takes one AND. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {n s T : ℕ} {J : Type}

/-! ## Circuits, gate by gate -/

/-- A circuit with the inputs J, with s gates and with one output. Its first gate becomes a further input, `none`, of
the rest. -/
inductive GateList : Type → ℕ → Type 1
  | output {J : Type} (a : J) : GateList J 0
  | gate {J : Type} {s : ℕ} (op : F2 → F2 → F2) (a b : J) (rest : GateList (Option J) s) : GateList J (s + 1)

/-- The bit on the output wire. -/
def GateList.eval : {J : Type} → {s : ℕ} → GateList J s → (J → F2) → F2
  | _, _, output a, x => x a
  | _, _, gate op a b rest, x => rest.eval fun j => j.elim (op (x a) (x b)) x

/-- A function of size s has such a circuit, on any inputs that include the bits of its argument and the two
constants. -/
theorem exists_gateList {α : Type} [Bits α] {g : α → F2} (size : HasCirc g s) (x : α → J → F2)
    (covers : ∀ w ∈ inputs α, ∃ j, w = (x · j)) : ∃ C : GateList J s, ∀ a, C.eval (x a) = g a := by
  -- Put the gates that make the wires W in front of a circuit that reads them.
  have prepend {r W} (gates : AddGates (inputs α) r W) : ∃ (J' : Type) (y : α → J' → F2), (∀ w ∈ W, ∃ j, w = (y · j)) ∧
      ∀ t (rest : GateList J' t), t + r = s → ∃ C : GateList J s, ∀ a, C.eval (x a) = rest.eval (y a) := by
    induction gates with
    | start => exact ⟨J, x, covers, by rintro t rest rfl; exact ⟨rest, fun _ => rfl⟩⟩
    | gate op _ left right ih =>
      obtain ⟨J', y, covers, before⟩ := ih
      obtain ⟨i, rfl⟩ := covers _ left
      obtain ⟨j, rfl⟩ := covers _ right
      refine ⟨Option J', fun a w => w.elim (op (y a i) (y a j)) (y a), ?_, fun t rest total =>
        before _ (.gate op i j rest) (by omega)⟩
      rintro w (rfl | old)
      exacts [⟨none, rfl⟩, let ⟨j, same⟩ := covers w old; ⟨some j, same⟩]
  obtain ⟨r, few, W, gates, output⟩ := hasCirc_F2.1 size
  obtain ⟨W', gates, more⟩ := gates.pad ⟨_, const_mem_inputs 0⟩ few
  obtain ⟨J', y, covers, before⟩ := prepend gates
  obtain ⟨j, rfl⟩ := covers g (more output)
  exact before 0 (.output j) (zero_add s)

/-! ## The garbler -/

/-- Every gate is a linear combination of 1, a, b and ab. This is the same combination of four blocks. -/
def combine (op : F2 → F2 → F2) (one a b ab : Str n) : Str n :=
  op 0 0 • one + (op 0 0 + op 1 0) • a + (op 0 0 + op 0 1) • b + (op 0 0 + op 1 0 + op 0 1 + op 1 1) • ab

/-- The mask of the output of a gate, if the constant 1 has the mask K₀ and the inputs have the masks K₁ and K₂. -/
def gateMask (P : Equiv.Perm (Str n)) (op : F2 → F2 → F2) (K₀ K₁ K₂ : Str n) (ρ : Fin 4 → Str n) : Str n :=
  combine op K₀ K₁ K₂ (andMask P K₁ K₂ ρ)

/-- The mask of the output wire. Each gate has its own four blocks of the public string ρ. -/
def GateList.mask (P : Equiv.Perm (Str n)) (K₀ : Str n) :
    {J : Type} → {s : ℕ} → GateList J s → (J → Str n) → (Fin s → Fin 4 → Str n) → Str n
  | _, _, output a, K, _ => K a
  | _, _, gate op a b rest, K, ρ => rest.mask P K₀ (fun j => j.elim (gateMask P op K₀ (K a) (K b) (ρ 0)) K) (Fin.tail ρ)

variable {P : Equiv.Perm (Str n)}

theorem hasCirc_combine {α : Type} [Bits α] (op : F2 → F2 → F2) {one a b ab : α → Str n} (h₀ : IsProj one)
    (h₁ : IsProj a) (h₂ : IsProj b) (h₃ : HasCirc ab s) :
    HasCirc (fun x => combine op (one x) (a x) (b x) (ab x)) (s + 7 * n) := by
  have times (c : F2) {f : α → Str n} (t : ℕ) (h : HasCirc f t) := (IsProj.const c).wiring.smul h
  exact ((((times _ 0 h₀.hasCirc).add (times _ 0 h₁.hasCirc)).add (times _ 0 h₂.hasCirc)).add (times _ s h₃)).mono
    (by simp; omega)

theorem GateList.hasCirc_mask (size : HasSize P T) [finite : Finite J] (C : GateList J s) :
    HasCirc (fun p : Str n × (J → Str n) × (Fin s → Fin 4 → Str n) => C.mask P p.1 p.2.1 p.2.2) (s * (32 * T)) := by
  induction C generalizing finite with
  | output a => exact ((IsProj.apply a).comp IsProj.id.snd.fst).hasCirc
  | @gate J s op a b rest ih =>
    have input := IsProj.id (α := Str n × (J → Str n) × (Fin (s + 1) → Fin 4 → Str n))
    have K (j : J) := (IsProj.apply j).comp input.snd.fst
    have first := hasCirc_combine op input.fst (K a) (K b)
      ((hasCirc_andMask size).comp_proj (((K a).prodMk (K b)).prodMk ((IsProj.apply 0).comp input.snd.snd)))
    have rewire : IsProj fun q : (Str n × (J → Str n) × (Fin (s + 1) → Fin 4 → Str n)) × Str n =>
        (q.1.1, fun j : Option J => j.elim q.2 q.1.2.1, Fin.tail q.1.2.2) := by fun_prop
    exact ((first.share (ih.comp_proj rewire)).congr fun _ => rfl).mono (by linarith [size.length_le])

/-! ## The evaluator -/

/-- An XOR of labels is a label. The constant 1 has the mask k, and so it has the label 0. -/
theorem combine_labels (op : F2 → F2 → F2) (b₁ b₂ : F2) (k L₁ L₂ M : Str n) :
    combine op k (L₁ + b₁ • k) (L₂ + b₂ • k) M = combine op 0 L₁ L₂ (M + (b₁ * b₂) • k) + op b₁ b₂ • k := by
  funext j
  simp only [combine, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  rcases F2.eq_zero_or_one b₁ with rfl | rfl <;> rcases F2.eq_zero_or_one b₂ with rfl | rfl <;> grind

/-- So with one AND gate, any gate can be run on labels. -/
theorem canSample_gate (size : HasSize P T) (op : F2 → F2 → F2) (b₁ b₂ : F2) :
    CanSample P (fun k (L : Str n × Str n) =>
      law fun ρ => (ρ, gateMask P op k (L.1 + b₁ • k) (L.2 + b₂ • k) ρ + op b₁ b₂ • k)) (167 * T) := by
  have input := IsProj.id (α := (Str n × Str n) × (Fin 4 → Str n) × Str n)
  have label := hasCirc_combine op (.const 0) input.fst.fst input.fst.snd input.snd.snd.wiring
  have sampler := (canSample_and size b₁ b₂).map (input.snd.fst.wiring.prodMk label)
  refine (sampler.congr fun k L => ?_).mono (by linarith [size.length_le])
  simp only [law_map, gateMask, combine_labels, LinearBits.add_add_cancel_right]

/-- **A circuit can be run on labels.** Given the labels L of known inputs x, whose masks are therefore L ⊕ xk, one can
sample a uniform public string and the label of the output. -/
theorem GateList.canSample_label (size : HasSize P T) [finite : Finite J] (C : GateList J s) (x : J → F2) :
    CanSample P (fun k (L : J → Str n) => law fun ρ => (ρ, C.mask P k (fun j => L j + x j • k) ρ + C.eval x • k))
      (s * (167 * T)) := by
  induction C generalizing finite with
  | output a =>
    refine (CanSample.of_circuit ((IsProj.const 0).prodMk (IsProj.apply a)).hasCirc).congr fun k L => ?_
    rw [← law_const (Ω := Fin 0 → Fin 4 → Str n)]
    exact law_congr fun ρ => Prod.ext (Subsingleton.elim ..) (LinearBits.add_add_cancel_right ..)
  | @gate J s op a b rest ih =>
    -- The first gate gives four public blocks and a new label.
    have first := (canSample_gate size op (x a) (x b)).comp_proj (f := fun L : J → Str n => (L a, L b)) (by fun_prop)
    -- Run the rest on the old labels and the new one, and put the four blocks in front of its public string.
    let State := (J → Str n) × (Fin 4 → Str n) × Str n
    have labels : IsProj fun (p : State) (j : Option J) => j.elim p.2.2 p.1 := by unfold State; fun_prop
    have join : IsProj fun q : State × (Fin s → Fin 4 → Str n) × Str n =>
        ((Fin.cons q.1.2.1 q.2.1 : Fin (s + 1) → Fin 4 → Str n), q.2.2) := by unfold State; fun_prop
    have others := ((ih fun j => j.elim (op (x a) (x b)) x).comp_proj labels).map join.wiring
    refine ((first.bind others).congr fun k L => ?_).mono (by linarith)
    rw [law_finCons]
    refine Law.bind_congr (unif _) fun ρ₀ => law_congr fun ρ => ?_
    simp only [mask, eval, Fin.cons_zero, Fin.tail_cons]
    congr 3
    funext j
    cases j
    exacts [(LinearBits.add_add_cancel_right ..).symm, rfl]

end OwnKey
