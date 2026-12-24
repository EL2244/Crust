import ApproximateObfuscation.Extraction.Lists
import ApproximateObfuscation.Construction.Efficiency

/-! # The extractor (Section 4.1), and its running time -/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- The `i`-th input starts with the `i`-th bit of the hidden string. It does not matter what the other wires start with. -/
def Wire.position {n s : ℕ} (w : Wire n s) : Position n := w.elim bits fun _ _ => 0

namespace Services

section
variable {n : ℕ} {K : Type} [AddCommGroup K]

/-- Present `n` ciphertexts to `Key` and `Mask`, and add the two answers. -/
def unmask (C : Services n K) (σ : Str n) (c : Fin n → Ciphertext n) : K :=
  C.key (fun i => (c i).1, σ) + C.mask (fun i => (c i).1, fun i => (c i).2)

/-- **The extractor.** It is given the services `C` and a circuit `D` for `C.perm`. It picks a hidden string at random, runs
`D` on its encryption, waits `n` more rounds, and presents one ciphertext from each output. -/
def extract (C : Services n K) (J : Type) [Fintype J] [Nonempty J] {s : ℕ} (D : Gates (Fin n) (Fin n) s) : Law K :=
  (unif (Str n)).bind fun σ =>
    (C.compute J (.ofGates D) (fun w => loadInstruction (σ, w.position)) (s + 1 + n)).bind fun B =>
      (Law.pi fun i => C.draw (B (D.out i))).map (C.unmask σ)

end

variable {α β : Type} {e : α → Tree} {e' : β → Tree} {n : α → ℕ} {K W J : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (W a)]
  [∀ a, Fintype (W a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Nonempty (J a)] {C : ∀ a, Services (n a) (K a)}

/-- The services can be called in polynomial time, given the code `e a`. -/
structure Computed (e : α → Tree) (C : ∀ a, Services (n a) (K a)) : Prop where
  length : PTime e n
  lab₁ : PTime (ext e fun a => Instruction (n a) × Str (n a)) fun p => (C p.1).lab₁ p.2
  lab₂ : PTime (ext e fun a => Instruction (n a) × Str (n a)) fun p => (C p.1).lab₂ p.2
  add : PTime (ext e fun a => Str (n a) × Str (n a)) fun p => (C p.1).add p.2
  hom : PTime (ext e fun a => Instruction (n a) × Str (n a)) fun p => (C p.1).hom p.2
  mask : PTime (ext e fun a => Point (n a)) fun p => (C p.1).mask p.2
  key : PTime (ext e fun a => Point (n a)) fun p => (C p.1).key p.2

namespace Computed

theorem pull (h : Computed e C) (φ : β → α) (hφ : PTree e' fun b => e (φ b)) : Computed e' fun b => C (φ b) :=
  have instruction := hφ.ext_map fun a => Instruction (n a) × Str (n a)
  have point := hφ.ext_map fun a => Point (n a)
  ⟨h.length.pull φ hφ, h.lab₁.pull _ instruction, h.lab₂.pull _ instruction,
    h.add.pull _ (hφ.ext_map fun a => Str (n a) × Str (n a)), h.hom.pull _ instruction, h.mask.pull _ point, h.key.pull _ point⟩

@[ptime] theorem eval {q : ∀ a, Instruction (n a)} (h : Computed e C) (hq : PTime e q) :
    PSample e fun a => (C a).eval (q a) := by
  obtain ⟨hn, lab₁, lab₂, add, hom, -, -⟩ := h
  have shares : PSpace e fun a => Instruction (n a) × Str (n a) := by ptime
  have := shares.pAdd
  unfold Services.eval nonce
  ptime

@[ptime] theorem draw {list : ∀ a, J a → Instruction (n a)} (h : Computed e C) (pick : PSample e fun a => unif (J a))
    (hlist : PTime e list) : PSample e fun a => (C a).draw (list a) := by
  unfold Services.draw
  ptime

@[ptime] theorem round {N : ∀ a, Network (W a)} {B : ∀ a, Lists (n a) (W a) (J a)} (h : Computed e C) (hJ : Listed e J)
    (pick : PSample e fun a => unif (J a)) (hN : PTime e N) (hB : PTime e B) : PSample e fun a => (C a).round (N a) (B a) := by
  have hn := h.length
  have hW := hN.listed
  unfold Services.round fill gateInstruction
  ptime

@[ptime] theorem compute {N : ∀ a, Network (W a)} {start : ∀ a, W a → Law (Instruction (n a))} {T : α → ℕ} (h : Computed e C)
    (hJ : Listed e J) (pick : PSample e fun a => unif (J a)) (hN : PTime e N)
    (hstart : PSample (ext e W) fun p => start p.1 p.2) (hT : PTime e T) :
    PSample e fun a => (C a).compute (J a) (N a) (start a) (T a) := by
  have hn := h.length
  have hW := hN.listed
  refine PSample.congr (ν := fun a => (fill (J a) (start a)).bind fun B =>
    randomSteps (fun _ : Fin (T a) => (C a).round (N a)) B (T a)) (by unfold fill; ptime) fun a => ?_
  suffices ∀ t ≤ T a, (C a).compute (J a) (N a) (start a) t =
    (fill (J a) (start a)).bind fun B => randomSteps (fun _ : Fin (T a) => (C a).round (N a)) B t from this _ le_rfl
  intro t le
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Services.compute, Function.iterate_succ_apply', ← Services.compute, ih (Nat.le_of_lt le)]
    simp only [randomSteps, dite_eq_left (Nat.lt_of_succ_le le), Law.bind_bind]

/-- The extractor runs in probabilistic polynomial time. -/
@[ptime] theorem extract [∀ a, AddCommGroup (K a)] {s : α → ℕ} {D : ∀ a, Gates (Fin (n a)) (Fin (n a)) (s a)}
    (h : Computed e C) (hK : PAdd e K) (hJ : Listed e J) (pick : PSample e fun a => unif (J a)) (hD : PTime e D) :
    PSample e fun a => (C a).extract (J a) (D a) := by
  have ⟨hn, _, _, _, _, mask, key⟩ := h
  have hs := hD.uGates.size
  have digits := (pspace_fin hn).read
  unfold Services.extract unmask loadInstruction Wire.position
  ptime

end Computed

end Services

end ApproximateObfuscation
