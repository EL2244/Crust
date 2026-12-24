import EKEX.Sessions.Classical.HashCirc
import EKEX.Quantum.Eve
import Shared.Quantum.Circuits.Oracles

/-! # A Boolean circuit as a quantum circuit with the same number of gates

Every gate and every query writes its result to fresh qubits. A query needs its 1088 inputs on distinct qubits. If two of
them are the same wire, one gate makes two fresh copies of it, so 544 gates are enough. -/

noncomputable section
namespace EKEX.Garbage
open Complexity Function Matrix Shared.Quantum
variable {G : EKEX.GateSet} {I W A B : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {g : ℕ}

/-- A circuit of `g` gates ends in the basis state `z (H, x)` on the input `x`. -/
def Holds (G : EKEX.GateSet) (z : Hash × (I → Bool) → W → Bool) (g : ℕ) : Prop :=
  ∃ (C : HashCircuit G W) (input : I ↪ W), C.gates ≤ g ∧ ∀ x, C.final input x.1 x.2 = ket (z x)

variable {z : Hash × (I → Bool) → W → Bool}

theorem Holds.mono {g' : ℕ} : Holds G z g → g ≤ g' → Holds G z g' | ⟨C, input, le, e⟩, h => ⟨C, input, le.trans h, e⟩

theorem gates_relabel {W W' : Type} (C : HashCircuit G W) (w : W ↪ W') :
    HashCircuit.gates (G := G) (QOracleCircuit.relabel C w) = C.gates := by
  unfold HashCircuit.gates QOracleCircuit.relabel
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun s _ => by cases s <;> rfl)

/-- Compute `F` of some distinct qubits into fresh ones. -/
theorem Holds.compute (h : Holds G z g) (source : A ↪ W) {F : Hash → (A → Bool) → B → Bool} (D : HashCircuit G (A ⊕ B))
    (hD : ∀ H, QOracleCircuit.op D (fun _ => xorOracle H) = xorOracle (F H)) :
    Holds G (fun x => Sum.elim (z x) (F x.1 (z x ∘ source))) (g + D.gates) := by
  obtain ⟨C, input, size, final⟩ := h
  refine ⟨QOracleCircuit.relabel C Embedding.inl ++ QOracleCircuit.relabel D (source.sumMap (.refl B)),
    input.trans Embedding.inl, ?_, fun x => ?_⟩
  · rw [← gates_relabel C (Embedding.inl (β := B))] at size
    rw [← gates_relabel D (source.sumMap (.refl B))]
    unfold HashCircuit.gates at size ⊢
    rw [List.map_append, List.sum_append]
    omega
  have start : extend (input.trans Embedding.inl) x.2 (fun _ : W ⊕ B => false) =
      Sum.elim (overwrite input x.2 fun _ => false) fun _ => false := by
    refine ((eq_overwrite_iff (input.trans Embedding.inl) x.2 (Sum.elim (overwrite input x.2 fun _ => false) fun _ : B => false)
      fun _ => false).2 ⟨?_, funext (overwrite_apply input x.2 fun _ => false)⟩).symm
    rintro (w | b) h
    exacts [overwrite_of_notMem input x.2 _ fun ⟨i, e⟩ => h ⟨i, congrArg Sum.inl e⟩, rfl]
  rw [HashCircuit.final, QOracleCircuit.op_append, QOracleCircuit.op_relabel, QOracleCircuit.op_relabel, hD, start,
    ← mulVec_mulVec, ← sideBySide_ket, onWires_inl_sideBySide]
  rw [show QOracleCircuit.op C (fun _ => xorOracle x.1) *ᵥ ket (overwrite input x.2 fun _ => false) = ket (z x) from final x]
  rw [sideBySide_ket, xorOracle, onWires_basisMap, basisMap_mulVec_ket]
  refine congrArg ket ((eq_overwrite_iff ..).2 ⟨?_, funext ?_⟩).symm
  · rintro (w | b) h
    exacts [rfl, (h ⟨.inr b, rfl⟩).elim]
  · rintro (a | b)
    exacts [rfl, (Bool.false_xor _).symm]

/-- On at most three qubits, that takes one gate. -/
theorem Holds.gate (h : Holds G z g) (source : A ↪ W) (F : (A → Bool) → B → Bool) (few : Fintype.card (A ⊕ B) ≤ 3) :
    Holds G (fun x => Sum.elim (z x) (F (z x ∘ source))) (g + 1) := by
  let e := Fintype.equivFin (A ⊕ B)
  let σ (y : A ⊕ B → Bool) : A ⊕ B → Bool := Sum.elim (y ∘ Sum.inl) fun k => xor (y (.inr k)) (F (y ∘ Sum.inl) k)
  have back (y : A ⊕ B → Bool) : (y ∘ e.symm) ∘ e = y := funext fun _ => by simp
  have twice : Involutive fun y : Fin (Fintype.card (A ⊕ B)) → Bool => σ (y ∘ e) ∘ e.symm := fun y => by
    have : σ (σ (y ∘ e)) = y ∘ e := funext fun r => by cases r <;> simp [σ]
    simp only [back, this]
    exact funext fun _ => by simp
  refine h.compute source (F := fun _ => F) [.gate ⟨_, G.permutation _ few (twice.toPerm _), e.symm.toEmbedding⟩] fun _ => ?_
  refine (Matrix.one_mul _).trans (Matrix.ext fun y x => (onWires_equiv_apply _ e.symm y x).trans ?_)
  refine (basisMap_apply ..).trans ((if_congr ?_ rfl rfl).trans (basisMap_apply ..).symm)
  change y ∘ e.symm = σ ((x ∘ e.symm) ∘ e) ∘ e.symm ↔ y = σ x
  rw [back]
  exact ⟨fun h => by rw [← back y, h, back], fun h => by rw [h]⟩

/-- Bring the wires `source` onto distinct qubits, if only those in `shared` may coincide with others. -/
theorem Holds.separate {K : Type} [DecidableEq K] (m : ℕ) (h : Holds G z g) (source : K → W) (shared : Finset K)
    (few : shared.card ≤ 2 * m) (others : ∀ k k', source k = source k' → k ≠ k' → k ∈ shared) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (z' : Hash × (I → Bool) → W' → Bool) (old : W → W') (new : K ↪ W'),
      Holds G z' (g + m) ∧ (∀ x w, z' x (old w) = z x w) ∧ ∀ x k, z' x (new k) = z x (source k) := by
  induction m generalizing W g shared with
  | zero =>
    exact ⟨W, inferInstance, inferInstance, z, id, ⟨source, fun k k' e => by_contra fun ne => by
      have := Finset.card_pos.2 ⟨k, others k k' e ne⟩; omega⟩, h, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ m ih =>
    by_cases inj : Injective source
    · exact ⟨W, inferInstance, inferInstance, z, id, ⟨source, inj⟩, h.mono (by omega), fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨a, b, same, ne⟩ : ∃ a b, source a = source b ∧ a ≠ b := by simpa [Injective] using inj
    have copies := h.gate (A := Unit) (B := Bool) ⟨fun _ => source a, fun _ _ _ => rfl⟩ (fun y _ => y ()) (by simp)
    have fewer : ((shared.erase a).erase b).card ≤ 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne.symm, others b a same.symm ne.symm⟩),
        Finset.card_erase_of_mem (others a b same ne)]
      omega
    obtain ⟨W', _, _, z', old, new, h', kept, moved⟩ := ih copies
      (fun k => if k = a then .inr false else if k = b then .inr true else .inl (source k)) _ fewer fun k k' e ne => by
        have := others k k'
        simp only [Finset.mem_erase]
        grind
    refine ⟨W', inferInstance, inferInstance, z', old ∘ Sum.inl, new, h'.mono (by omega), fun x w => kept x (.inl w),
      fun x k => (moved x k).trans ?_⟩
    split_ifs with ha hb
    · rw [ha]; rfl
    · rw [hb, ← same]; rfl
    · rfl

/-- After `g` gates, every wire in `S` is held by some qubit. -/
def Reaches (G : EKEX.GateSet) (S : Set (Hash × (I → Bool) → F2)) (g : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (z : Hash × (I → Bool) → W → Bool),
    Holds G z g ∧ ∀ f ∈ S, ∃ w, ∀ x, z x w = F2.toBool (f x)

variable {S : Set (Hash × (I → Bool) → F2)}

theorem Reaches.addGates {S' : Set (Hash × (I → Bool) → F2)} {n : ℕ} (h : Reaches G S g) (more : AddGates S n S') :
    Reaches G S' (g + n) := by
  induction more with
  | start => exact h
  | gate op _ ha hb ih =>
    obtain ⟨W, _, _, z, holds, held⟩ := ih
    obtain ⟨a, ea⟩ := held _ ha
    obtain ⟨b, eb⟩ := held _ hb
    have two : ({a, b} : Finset W).card ≤ 2 := Finset.card_insert_le _ _
    refine ⟨W ⊕ Unit, inferInstance, inferInstance, _, holds.gate (A := ({a, b} : Finset W)) (Embedding.subtype _)
      (fun y _ => F2.toBool (op (F2.ofBool (y ⟨a, by simp⟩)) (F2.ofBool (y ⟨b, by simp⟩))))
      (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]; omega), ?_⟩
    rintro f (rfl | hf)
    · refine ⟨.inr (), fun x => ?_⟩
      change F2.toBool (op (F2.ofBool (z x a)) (F2.ofBool (z x b))) = _
      rw [ea, eb, F2.ofBool_toBool, F2.ofBool_toBool]
    · exact (held f hf).elim fun w e => ⟨.inl w, e⟩

theorem Reaches.query (h : Reaches G S g) {p : Hash × (I → Bool) → Block} (input : ∀ j, (fun x => bit j (p x)) ∈ S) :
    Reaches G (S ∪ Set.range fun j x => bit j (x.1 (p x))) (g + 1568) := by
  obtain ⟨W, _, _, z, holds, held⟩ := h
  choose source read using fun i : Fin 1088 => held _ (input ⟨i, ()⟩)
  obtain ⟨W', _, _, z', old, new, holds, kept, moved⟩ := holds.separate 544 source .univ (by simp) fun _ _ _ _ => Finset.mem_univ _
  refine ⟨W' ⊕ Fin 1088, inferInstance, inferInstance, _, (holds.compute new (F := fun H => H) [.query () (.refl _)]
    fun _ => (Matrix.one_mul _).trans (onWires_refl _)).mono (by simp [HashCircuit.gates]), ?_⟩
  rintro f (hf | ⟨j, rfl⟩)
  · exact (held f hf).elim fun w e => ⟨.inl (old w), fun x => (kept x w).trans (e x)⟩
  · refine ⟨.inr j.1, fun x => Eq.trans ?_ (F2.toBool_ofBool (x.1 (p x) j.1)).symm⟩
    exact congrArg (x.1 · j.1) (funext fun i => (moved x i).trans ((read i x).trans (F2.toBool_ofBool (p x i))))

theorem reaches {α β : Type} [Bits α] [Bits β] {F : Hash → α → β} {s : ℕ} (circuit : HashCirc F s) (h : Reaches G S g)
    (constants : ∀ c, (fun _ => c) ∈ S) (a : Hash × (I → Bool) → α) (input : ∀ j, (fun x => bit j (a x)) ∈ S) :
    ∃ S', S ⊆ S' ∧ Reaches G S' (g + s) ∧ ∀ j, (fun x => bit j (F x.1 (a x))) ∈ S' := by
  induction circuit generalizing S g with
  | gates circuit =>
    obtain ⟨n, le, T, added, output⟩ := circuit
    obtain ⟨S', more, sub, has⟩ := AddGates.start.append added a fun _ => comp_mem_of_mem_inputs input constants
    obtain ⟨W, _, _, z, holds, held⟩ := h.addGates more
    exact ⟨S', sub, ⟨W, inferInstance, inferInstance, z, holds.mono (by omega), held⟩, fun j => has _ (output j)⟩
  | query => exact ⟨_, Set.subset_union_left, h.query input, fun j => .inr ⟨j, rfl⟩⟩
  | @share _ _ _ _ _ _ f _ _ _ _ _ before after =>
    obtain ⟨S', sub, h', has⟩ := before h constants a input
    obtain ⟨S'', sub', h'', has'⟩ := after h' (fun c => sub (constants c)) (fun x => (a x, f x.1 (a x)))
      (Sum.rec (fun j => sub (input j)) has)
    exact ⟨S'', sub.trans sub', Nat.add_assoc .. ▸ h'', has'⟩
  | andThen _ _ before after =>
    obtain ⟨S', sub, h', has⟩ := before h constants a input
    obtain ⟨S'', sub', h'', has'⟩ := after h' (fun c => sub (constants c)) _ has
    exact ⟨S'', sub.trans sub', Nat.add_assoc .. ▸ h'', has'⟩

end Garbage

open Complexity Garbage Shared.Quantum in
/-- **A Boolean circuit is a test of the same size,** and none of its qubits count. -/
theorem HashCirc.tests (G : EKEX.GateSet) {I J : Type} [Fintype I] [Fintype J] {F : Hash → (I → Bool) → J → Bool} {s : ℕ}
    (circuit : HashCirc F s) :
    Tests G (fun H x => .pure (F H x)) (s + 2 ^ 12 * (Fintype.card I + Fintype.card J + 2)) 0 := by
  classical
  have start : Holds G (fun x : Hash × (I → Bool) => x.2) 0 := ⟨[], .refl I, le_rfl, fun x =>
    (Matrix.one_mulVec _).trans (congrArg ket (funext fun i => overwrite_apply (.refl I) x.2 (fun _ => false) i))⟩
  have ready : Reaches G ((Set.range fun j (x : Hash × (I → Bool)) => bit j x.2) ∪ Set.range fun c _ => c) 1 := by
    refine ⟨I ⊕ Bool, inferInstance, inferInstance, _,
      start.gate (A := Empty) ⟨Empty.elim, fun e => e.elim⟩ (fun _ => id) (by simp), ?_⟩
    rintro f (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨.inl j.1, fun x => (F2.toBool_ofBool (x.2 j.1)).symm⟩, ⟨.inr (F2.toBool c), fun _ => rfl⟩]
  obtain ⟨S, -, ⟨W, _, _, z, ⟨C, input, size, final⟩, held⟩, has⟩ :=
    reaches circuit ready (fun c => .inr ⟨c, rfl⟩) Prod.snd fun j => .inl ⟨j, rfl⟩
  choose output read using fun j : J => held _ (has ⟨j, ()⟩)
  have same (H : Hash) (x : I → Bool) : z (H, x) ∘ output = F H x :=
    funext fun j => (read j (H, x)).trans (F2.toBool_ofBool (F H x j))
  have := tests_classical C input output (z := fun H x => z (H, x)) fun H x => final (H, x)
  simp only [same] at this
  have size : (C.gates : ℝ) ≤ 1 + s := by exact_mod_cast size
  exact this.mono (by linarith) le_rfl

end EKEX
