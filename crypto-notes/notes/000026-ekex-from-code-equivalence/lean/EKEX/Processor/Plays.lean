import EKEX.Processor.Banks
import EKEX.Memory.Access
import EKEX.Quantum.Models

/-! # Writing a quantum machine from the back to the front

`Plays f r` says that the rest of a machine can be written: if its basis state number `s` holds `f p s`, then from the superposition `ψ` it outputs
1 with probability `r H keys p ψ`. Each rule puts some operations in front. The machine makes no measurement of its own. It leaves the outcome
on *junk* wires instead, so the branches lie side by side and never interfere. The classical parameter `p` may differ between them. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
open scoped Kronecker
variable {G : EKEX.GateSet} {n k a q g w a' q' g' w' : ℕ} {addressing : Addressing} {α β P P' S S' S'' O W ι κ : Type} [Bits α] [Bits β]
  [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype W] [DecidableEq W]

/-! ## Vectors -/

theorem push_push [DecidableEq S''] (F : S' → S'') (f : S → S') (ψ : Ket S) : basisMap F *ᵥ basisMap f *ᵥ ψ = basisMap (fun s => F (f s)) *ᵥ ψ := by
  rw [mulVec_mulVec, basisMap_mul_basisMap]; rfl

/-- It is enough to compare two products on the basis states. -/
theorem on_basis {T : Type} [Fintype S''] {A : Matrix T S' ℂ} {B : Matrix S' S ℂ} {C : Matrix T S'' ℂ} {D : Matrix S'' S ℂ}
    (h : ∀ s, A *ᵥ B *ᵥ ket s = C *ᵥ D *ᵥ ket s) (ψ : Ket S) : A *ᵥ B *ᵥ ψ = C *ᵥ D *ᵥ ψ := by
  rw [← sum_smul_ket ψ]
  simp only [mulVec_sum, mulVec_smul, h]

theorem proj_push (E : S' → Prop) (f : S → S') (ψ : Ket S) : proj E *ᵥ basisMap f *ᵥ ψ = basisMap f *ᵥ proj (fun s => E (f s)) *ᵥ ψ := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  ext y s
  by_cases e : y = f s <;> simp [proj, basisMap_apply, e]

theorem first_ket (U : Op S) (z : S) (x : S') : (U ⊗ₖ (1 : Op S')) *ᵥ ket (z, x) = basisMap (·, x) *ᵥ U *ᵥ ket z := by
  rw [← tensor_ket, kronecker_mulVec_tensor, one_mulVec, RAM.basisMap_mulVec_eq]
  ext ⟨y, x'⟩
  by_cases e : x' = x <;> simp [Finset.sum_apply, ket_apply, e]

theorem onRegisters_eq (U : Op (W → Bool)) (ψ : Ket ((W → Bool) × Memory k)) : onRegisters U ψ = (U ⊗ₖ 1) *ᵥ ψ :=
  funext fun s => (kronecker_one_mulVec U ψ s).symm

theorem onWires_ket [Fintype ι] [DecidableEq ι] (e : W ↪ ι) (U : Op (W → Bool)) (y : ι → Bool) :
    onWires e U *ᵥ ket y = basisMap (overwrite e · y) *ᵥ U *ᵥ ket (y ∘ e) := by
  ext x
  rw [RAM.basisMap_mulVec_eq, Finset.sum_apply, Finset.sum_eq_single_of_mem (x ∘ e) (Finset.mem_univ _) fun v _ ne => by
    rw [Pi.smul_apply, ket_of_ne fun same => ne ((eq_overwrite_iff ..).1 same).2.symm, smul_zero]]
  simp only [mulVec_ket, Pi.smul_apply, ket_apply, eq_overwrite_iff, and_true]
  split_ifs with h
  exacts [(onWires_of_agree e U h).trans (mul_one _).symm, (onWires_of_not_agree e U h).trans (mul_zero _).symm]

/-! ## Where the data lie -/

/-- The junk and the data on the wires `u`, and zeros on the others. -/
def lay (u : κ ⊕ Idx α ↪ ι) (junk : κ → Bool) (x : α) : ι → Bool := Shared.Quantum.pad u (Sum.elim junk (qubits x))

/-- The wires of the first component of the data. -/
def front (u : κ ⊕ Idx ((W → Bool) × β) ↪ ι) : W ↪ ι := ⟨fun j => u (.inr (.inl ⟨j, ()⟩)), fun _ _ e => by cases u.injective e; rfl⟩

theorem lay_front (u : κ ⊕ Idx ((W → Bool) × β) ↪ ι) (junk : κ → Bool) (z : W → Bool) (x : β) (j : W) : lay u junk (z, x) (front u j) = z j :=
  (pad_apply u _ _).trans (F2.toBool_ofBool _)

theorem overwrite_lay {μ : Type} (e : μ ↪ W) (u : κ ⊕ Idx ((W → Bool) × β) ↪ ι) (junk : κ → Bool) (z : W → Bool) (x : β) (v : μ → Bool) :
    overwrite (e.trans (front u)) v (lay u junk (z, x)) = lay u junk (overwrite e v z, x) := by
  rw [eq_comm, eq_overwrite_iff]
  refine ⟨fun i outside => ?_, funext fun j => (lay_front u junk _ x (e j)).trans (overwrite_apply e v z j)⟩
  by_cases used : i ∈ Set.range u
  · obtain ⟨j | ⟨j, ⟨⟩⟩ | j, rfl⟩ := used
    · exact (pad_apply u _ _).trans (pad_apply u (Sum.elim junk (qubits (z, x))) (.inl j)).symm
    · exact (lay_front u junk _ x j).trans ((overwrite_of_notMem e v z fun ⟨i, h⟩ => outside ⟨i, congrArg (front u) h⟩).trans
        (lay_front u junk z x j).symm)
    · exact (pad_apply u _ _).trans (pad_apply u (Sum.elim junk (qubits (z, x))) (.inr (.inr j))).symm
  · exact (pad_of_notMem u _ used).trans (pad_of_notMem u _ used).symm

/-! ## Lists of operations -/

/-- At most `a` accesses, `q` queries, and `g` operations in all. A request for a key counts as 2²⁶ more. -/
def Within (ops : List (QuantumOperation G n k ι)) (a q g : ℕ) : Prop :=
  (ops.countP fun | .access _ => true | _ => false) ≤ a ∧ (ops.countP fun | .step (.hash _) => true | _ => false) ≤ q ∧
    ops.length + 2 ^ 26 * (ops.countP fun | .step (.key ..) => true | _ => false) ≤ g

theorem Within.append {ops ops' : List (QuantumOperation G n k ι)} (h : Within ops a q g) (h' : Within ops' a' q' g') :
    Within (ops ++ ops') (a' + a) (q' + q) (g' + g) := by
  simp only [Within, List.countP_append, List.length_append] at *; omega

variable (G n k) in
/-- `g` operations, of which `q` are queries, apply `U H` to any given wires. -/
def Applies (q g : ℕ) (U : Hash → Op (W → Bool)) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : W ↪ ι), ∃ ops : List (QuantumOperation G n k ι), Within ops 0 q g ∧ ∀ addressing H out rest keys ψ,
    QuantumOperation.run addressing H out (ops ++ rest) keys ψ = QuantumOperation.run addressing H out rest keys (onRegisters (onWires e (U H)) ψ)

theorem applies_circuit (C : QCircuit G.gates W) : Applies G n k 0 C.length fun _ => C.op := by
  intro ι _ _ e
  induction C with
  | nil => exact ⟨[], by simp [Within], fun _ _ _ _ _ ψ => by simp [QCircuit.op, onRegisters_eq]⟩
  | cons gate C ih =>
    obtain ⟨ops, within, effect⟩ := ih
    refine ⟨[.step (.gate ⟨gate.gate, gate.mem, gate.wires.trans e⟩)] ++ ops, Within.append (a := 0) (q := 0) (g := 1) (by simp [Within]) within,
      fun _ _ _ _ _ ψ => (effect ..).trans ?_⟩
    simp only [onRegisters_eq, mulVec_mulVec, ← mul_kronecker_mul, QCircuit.op, onWires_mul, PlacedGate.op, onWires_onWires, Matrix.mul_one]

theorem applies_query (wires : Fin 1088 ⊕ Fin 1088 ↪ W) : Applies G n k 1 1 fun H => onWires wires (xorOracle H) :=
  fun _ _ _ e => ⟨[.step (.hash (wires.trans e))], by simp [Within], fun _ _ _ _ _ _ => by
    rw [onWires_onWires, List.singleton_append, QuantumOperation.run]⟩

/-! ## The rules -/

variable (G addressing) in
/-- The rest of a machine, with `a` accesses, `q` queries and `g` operations. It needs `w` wires, and two more for each wire of junk. -/
def Plays (a q g w : ℕ) (f : P → S → α × Memory k) (r : Hash → Keys n → P → Ket S → ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (u : κ ⊕ Idx α ↪ ι), 2 * Fintype.card κ + w ≤ Fintype.card ι →
    ∃ (ops : List (QuantumOperation G n k ι)) (out : ι), Within ops a q g ∧
      ∀ H keys (B : Type) [Fintype B] (junk : B → κ → Bool) (p : B → P) (ψ : B → Ket S), Injective junk →
        QuantumOperation.run addressing H out ops keys (∑ b, basisMap (fun s => (lay u (junk b) (f (p b) s).1, (f (p b) s).2)) *ᵥ ψ b) =
          ∑ b, r H keys (p b) (ψ b)

namespace Plays
variable {f : P → S → α × Memory k} {r : Hash → Keys n → P → Ket S → ℝ}

theorem mono (h : Plays G addressing a q g w f r) (le : a ≤ a' ∧ q ≤ q' ∧ g ≤ g' ∧ w ≤ w') : Plays G addressing a' q' g' w' f r :=
  fun ι κ _ _ _ _ u room => let ⟨ops, out, within, same⟩ := h ι κ u (by omega); ⟨ops, out, by unfold Within at *; omega, same⟩

/-- Other names for the parameters and the basis states. -/
theorem comap (h : Plays G addressing a q g w f r) {f' : P' → S' → α × Memory k} (next : P' → P) (move : P' → S' → S)
    (same : ∀ p s, f' p s = f (next p) (move p s)) : Plays G addressing a q g w f' fun H keys p ψ => r H keys (next p) (basisMap (move p) *ᵥ ψ) :=
  fun ι κ _ _ _ _ u room => let ⟨ops, out, within, runs⟩ := h ι κ u room
    ⟨ops, out, within, fun H keys B _ junk p ψ apart => by rw [← runs H keys B junk _ _ apart]; simp only [push_push, same]⟩

theorem zero (h : Plays G addressing a q g w f r) (H : Hash) (keys : Keys n) (p : P) : r H keys p 0 = 0 := by
  classical
  obtain ⟨ops, out, -, runs⟩ := h ((Empty ⊕ Idx α) ⊕ Fin w) Empty .inl (by simp)
  have one := runs H keys Unit (fun _ => Empty.elim) (fun _ => p) (fun _ => 0) fun _ _ _ => rfl
  have none := runs H keys Empty Empty.elim Empty.elim (fun _ => 0) (·.elim)
  simp only [mulVec_zero, Finset.sum_const_zero] at one none
  simpa using one.symm.trans none

theorem output {z : P → S → W → Bool} {x : P → S → β} {m : P → S → Memory k} (out : W)
    (faithful : ∀ p, Injective fun s => (qubits (z p s, x p s), m p s)) :
    Plays (n := n) G addressing 0 0 0 0 (fun p s => ((z p s, x p s), m p s)) fun _ _ p ψ => outcomeProb ψ (z p · out) := by
  refine fun ι κ _ _ _ _ u _ => ⟨[], front u out, by simp [Within], fun H keys B _ junk p ψ apart => ?_⟩
  have := RAM.outcomeProb_renamed (fun y : B × S => (lay u (junk y.1) (z (p y.1) y.2, x (p y.1) y.2), m (p y.1) y.2)) (fun y => ψ y.1 y.2)
    (fun ⟨b, s⟩ ⟨b', s'⟩ _ _ e => by
      have wires := pad_injective u (congrArg Prod.fst e)
      obtain rfl : b = b' := apart (funext fun j => congrFun wires (.inl j))
      exact congrArg _ (faithful (p b) (Prod.ext (funext fun j => congrFun wires (.inr j)) (Prod.ext_iff.1 e).2))) fun y => y.1 (front u out)
  rw [Fintype.sum_prod_type, outcomeProb_eq_sum_fst (ι := B)] at this
  simpa only [QuantumOperation.run, RAM.basisMap_mulVec_eq, lay_front] using this

/-- A reversible classical computation. -/
theorem rewrite {x : P → S → α} {y : P → S → β} {m : P → S → Memory k} {c : ℕ} (h : Plays G addressing a q g w (fun p s => (y p s, m p s)) r)
    (rewrites : letI := shortModel G; Rewrites c (fun i : P × S => x i.1 i.2) fun i => y i.1 i.2) (fits : 4 * c + len α + len β ≤ w) :
    Plays G addressing a q (g + c) w (fun p s => (x p s, m p s)) r := by
  intro ι κ _ _ _ _ u room
  letI := shortModel G
  have beside : Rewrites c (fun i : (κ → Bool) × P × S => (i.1, x i.2.1 i.2.2)) fun i => (i.1, y i.2.1 i.2.2) :=
    (rewrites.comp Prod.snd).within (fun i : (κ → Bool) × P × S => i.1) fun _ => by simp only [tally_pair]; omega
  obtain ⟨v, C, length, does⟩ := RAM.exists_gates beside u (by exact_mod_cast (by omega : 4 * c + 2 * Fintype.card κ + len α + len β ≤ Fintype.card ι))
  obtain ⟨ops, out, within, runs⟩ := h ι κ v room
  obtain ⟨first, few, effect⟩ := applies_circuit (G := G) (n := n) (k := k) C ι (.refl ι)
  refine ⟨first ++ ops, out, Within.append ⟨few.1, few.2.1, few.2.2.trans (Nat.cast_le.1 length)⟩ within, fun H keys B _ junk p ψ apart => ?_⟩
  rw [effect, ← runs H keys B junk p ψ apart, onRegisters_eq, onWires_refl]
  have does (b s) : QCircuit.op (G := G.gates) C *ᵥ ket (lay u (junk b) (x (p b) s)) = ket (lay v (junk b) (y (p b) s)) := does (junk b, p b, s)
  simp only [RAM.basisMap_mulVec_eq _ (ψ _), mulVec_sum, mulVec_smul, first_ket, does, basisMap_mulVec_ket]

/-- Data that are never used again are as good as measured. -/
theorem discard [Fintype O] {f' : P' → S → (α × β) × Memory k} (h : Plays G addressing a q g w f r) (outcome : P' → S → O) (next : P' → O → P)
    (move : P' → S → S) (waste : P' → O → β) (distinct : ∀ p, Injective fun o => qubits (waste p o))
    (same : ∀ p s, f' p s = (((f (next p (outcome p s)) (move p s)).1, waste p (outcome p s)), (f (next p (outcome p s)) (move p s)).2)) :
    Plays G addressing a q g (w + 2 * len β) f' fun H keys p ψ => measureThen (outcome p) (move p) ψ fun o => r H keys (next p o) := by
  classical
  intro ι κ _ _ _ _ u room
  let e : (κ ⊕ Idx β) ⊕ Idx α ≃ κ ⊕ Idx (α × β) := (Equiv.sumAssoc _ _ _).trans (.sumCongr (.refl κ) (.sumComm _ _))
  have moved (junk : κ → Bool) (x : α) (y : β) : lay (e.toEmbedding.trans u) (Sum.elim junk (qubits y)) x = lay u junk (x, y) :=
    (pad_trans ..).trans (congrArg _ (pad_eq (by rintro ((_ | _) | _) <;> rfl) fun i no => (no (e.surjective i)).elim))
  obtain ⟨ops, out, within, runs⟩ := h ι (κ ⊕ Idx β) (e.toEmbedding.trans u) (by rw [Fintype.card_sum, card_idx]; omega)
  refine ⟨ops, out, within, fun H keys B _ junk p ψ apart => ?_⟩
  have branches := runs H keys (B × O) (fun b => Sum.elim (junk b.1) (qubits (waste (p b.1) b.2))) (fun b => next (p b.1) b.2)
    (fun b => basisMap (move (p b.1)) *ᵥ proj (outcome (p b.1) · = b.2) *ᵥ ψ b.1) fun ⟨b, o⟩ ⟨b', o'⟩ e => by
      obtain rfl : b = b' := apart (funext fun j => congrFun e (.inl j))
      exact congrArg _ (distinct (p b) (funext fun j => congrFun e (.inr j)))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at branches
  refine (congrArg _ (Finset.sum_congr rfl fun b _ => ?_)).trans branches
  simp only [push_push, moved, same]
  simp only [RAM.basisMap_mulVec_eq]
  rw [Finset.sum_comm]
  simp only [proj_mulVec, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A unitary on the first component. -/
theorem unitary {x : P → S → β} {m : P → S → Memory k} {r : Hash → Keys n → P → Ket ((W → Bool) × S) → ℝ} {U : Hash → Op (W → Bool)}
    (h : Plays G addressing a q g w (fun p s => ((s.1, x p s.2), m p s.2)) r) (applies : Applies G n k q' g' U) :
    Plays G addressing a (q + q') (g + g') w (fun p s => ((s.1, x p s.2), m p s.2)) fun H keys p ψ => r H keys p ((U H ⊗ₖ 1) *ᵥ ψ) := by
  intro ι κ _ _ _ _ u room
  obtain ⟨ops, out, within, runs⟩ := h ι κ u room
  obtain ⟨first, few, effect⟩ := applies ι (front u)
  refine ⟨first ++ ops, out, few.append within, fun H keys B _ junk p ψ apart => ?_⟩
  rw [effect, ← runs H keys B junk p _ apart, onRegisters_eq, mulVec_sum]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => on_basis (fun ⟨z, s⟩ => ?_) _)
  have whole (v : W → Bool) : overwrite (front u) v (lay u (junk b) (z, x (p b) s)) = lay u (junk b) (v, x (p b) s) :=
    (overwrite_lay (.refl W) ..).trans (by rw [show overwrite (.refl W) v z = v from overwrite_comp (.refl W) v z])
  simp only [basisMap_mulVec_ket, first_ket, onWires_ket, push_push, whole, comp_def, lay_front]

/-- An access through the first component. -/
theorem access {z : P → S → Port k → Bool} {x : P → S → β} {m : P → S → Memory k}
    (h : Plays G addressing a q g w (fun p s => (((accessAt (.refl _) (z p s, m p s)).1, x p s), (accessAt (.refl _) (z p s, m p s)).2)) r) :
    Plays G addressing (a + 1) q (g + 1) w (fun p s => ((z p s, x p s), m p s)) fun H keys p ψ =>
      ∑ seen, r H keys p (proj (fun s => (addressing.outcome fun i => z p s (.inl i)) = seen) *ᵥ ψ) := by
  intro ι κ _ _ _ _ u room
  obtain ⟨ops, out, within, runs⟩ := h ι κ u room
  refine ⟨[.access (front u)] ++ ops, out, Within.append (q := 0) (by simp [Within]) within, fun H keys B _ junk p ψ apart => ?_⟩
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun seen _ => Eq.trans ?_ (runs H keys B junk p _ apart)
  have effect (junk : κ → Bool) (z : Port k → Bool) (x : β) (m) : accessAt (front u) (lay u junk (z, x), m) =
      (lay u junk ((accessAt (.refl _) (z, m)).1, x), (accessAt (.refl _) (z, m)).2) := by
    simp only [accessAt, comp_def, lay_front]
    exact Prod.ext (overwrite_lay (dataWires (.refl _)) u junk z x _) rfl
  simp only [mulVec_sum, proj_push, push_push, effect, lay_front]; rfl

/-- A Test of session `j`, through the wires `e` of the first component. -/
theorem key {z : P → W → Bool} {x : P → S → β} {m : P → S → Memory k} (h : Plays G addressing a q g w (fun p s => ((z p, x p s), m p s)) r) (j : Fin n)
    (e : Fin 2 ⊕ Option (Fin 512) ↪ W) (next : (Option (Fin 512) → Bool) → P → P) (asks : ∀ p i, z p (e (.inl i)) = true)
    (same : ∀ y p, z (next y p) = overwrite e (Sum.elim (fun _ => true) fun i => z p (e (.inr i)) ^^ y i) (z p) ∧
      x (next y p) = x p ∧ m (next y p) = m p) :
    Plays G addressing a q (g + 2 ^ 27) w (fun p s => ((z p, x p s), m p s)) fun H keys p =>
      r H (keys.after j fun _ => true) (next (keys.answer j fun _ => true) p) := by
  intro ι κ _ _ _ _ u room
  obtain ⟨ops, out, within, runs⟩ := h ι κ u room
  refine ⟨[.step (.key j (e.trans (front u)))] ++ ops, out, Within.append (a := 0) (q := 0) (by simp [Within]) within,
    fun H keys B _ junk p ψ apart => ?_⟩
  rw [List.singleton_append, QuantumOperation.run, ← runs H _ B junk _ ψ apart]
  have test (E : (ι → Bool) → Prop) (φ : Ket ((ι → Bool) × Memory k)) (F : (ι → Bool) → ι → Bool) :
      onRegisters (basisMap F * proj E) φ = basisMap (Prod.map F id) *ᵥ proj (E ·.1) *ᵥ φ := by
    rw [onRegisters_eq, mulVec_mulVec]; congr 1; ext y s
    by_cases h : E s.1 <;> by_cases h' : y.2 = s.2 <;> simp [proj, basisMap_apply, Prod.ext_iff, Matrix.one_apply, h, h']
  simp only [xorOracle, onWires_basisMap, test, mulVec_sum, proj_push, push_push, Prod.map, id, comp_def, Embedding.trans_apply, lay_front, asks,
    overwrite_lay, same]
  refine (Finset.sum_eq_single_of_mem (fun _ => true) (Finset.mem_univ _) fun request _ other => ?_).trans (by simp [proj])
  have never : ¬∀ i, true = request i := fun all => other (funext all).symm
  simp only [never]
  simpa [proj] using runs H (keys.after j request) Empty Empty.elim Empty.elim Empty.elim (·.elim)

end Plays
end EKEX.Unrolling
