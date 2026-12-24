import LogDepthKeys.Classes.Closed

/-!
# A test of the classes

The classes of Theorem 6.2 lie where they should: `NC¹ ⊆ L/poly ⊆ ⊕L/poly ⊆ NC²` and `NC¹ ⊆ AC¹ ⊆ NC²`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Finset Real

variable {ℓ s k d : ℕ} {f : Str ℓ → F2}

theorem IsRobust.NC_one_subset {Has : Model} (h : IsRobust Has) : Family.NC 1 ⊆ polynomialSize Has := by
  rintro g ⟨C, large⟩
  refine ⟨2 * (8 * (C + 1)), ?_⟩
  filter_upwards [large, eventually_ge_atTop 2] with n circuit hn
  obtain ⟨k, hk, below, above⟩ := exists_two_pow_between hn
  have more : C * k ≤ (C + 1) * k := Nat.mul_le_mul_right k C.le_succ
  have inputs : g.inputs n ≤ 2 ^ ((C + 1) * k) := calc
    _ ≤ n ^ C := (Fintype.card_fin _).ge.trans circuit.card_le
    _ ≤ 2 ^ (C * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left below C
    _ ≤ _ := Nat.pow_le_pow_right two_pos more
  have log : logb 2 n ≤ k := (logb_le_iff_le_pow one_lt_two (by positivity)).2 (mod_cast below)
  have depth : ⌊C * logb 2 n ^ (1 : ℝ)⌋₊ ≤ C * k := Nat.floor_le_of_le <| by
    rw [rpow_one, Nat.cast_mul]
    gcongr
  refine h.mono (h.formula (Nat.mul_pos C.succ_pos hk) inputs (circuit.hasDepth.mono (depth.trans more))) ?_
  rw [← mul_assoc, pow_mul', pow_mul n]
  exact Nat.pow_le_pow_left above _

/-! ## `L/poly ⊆ ⊕L/poly` -/

/-- A node that reads `x` and goes on to `f₀` or `f₁` computes `f₀ + (f₀ + f₁) x`. -/
theorem IsDiagram.exists_nodes {l : List (Str ℓ → F2)} (h : IsDiagram l) :
    ∃ V, Nodes (coords _) l.length V ∧ ∀ f ∈ l, f ∈ V := by
  induction h with
  | nil => exact ⟨_, .start, nofun⟩
  | sink c _ ih =>
    obtain ⟨V, nodes, old⟩ := ih
    exact ⟨V, nodes.mono (Nat.le_succ _), List.forall_mem_cons.2 ⟨nodes.const_mem c, old⟩⟩
  | @query _ i next _ mem ih =>
    obtain ⟨V, nodes, old⟩ := ih
    refine ⟨_, nodes.step (V.add_mem (old _ (mem 0)) (old _ (mem 1))) (.coord i),
      List.forall_mem_cons.2 ⟨?_, fun f hf => Submodule.mem_sup_left (old f hf)⟩⟩
    exact Submodule.mem_sup.2 ⟨next 0, old _ (mem 0), _, Submodule.mem_span_singleton_self _,
      funext fun x => (F2.apply_eq (next · x) (x i)).symm⟩

theorem HasBranchingProgram.hasParityProgram (h : HasBranchingProgram f s) : HasParityProgram f (2 * s + 3) := by
  obtain ⟨l, diagram, length, mem⟩ := (h.canBranch CanBranch.coord).exists_diagram
  obtain ⟨V, nodes, all⟩ := diagram.exists_nodes
  obtain ⟨_, inputs, -⟩ := h
  exact (HasProgram.hasParityProgram ⟨V, nodes, all _ mem⟩).mono (by omega)

theorem Family.L_subset_parityL : Family.L ⊆ Family.ParityL := by
  rintro g ⟨C, large⟩
  refine ⟨C + 1, ?_⟩
  filter_upwards [large, eventually_ge_atTop 5] with n program hn
  have : 0 < n ^ C := Nat.pow_pos (by omega)
  have : n ^ C * 5 ≤ n ^ (C + 1) := Nat.mul_le_mul_left _ hn
  exact (HasBranchingProgram.hasParityProgram program).mono (by omega)

/-! ## `AC¹ ⊆ NC²` -/

/-- An AND of any number of arguments is a balanced tree over the distinct ones. -/
theorem hasDepth_of_andOr {ι : Type} {g : Gate} (hg : GateSet.andOr g) {args : Fin g.arity → (ι → Bool) → Bool}
    {wires : Finset ((ι → Bool) → Bool)} (mem : ∀ a, args a ∈ wires) (few : #wires ≤ 2 ^ k) :
    HasDepth (Set.range fun a => onBits (args a)) (k + 3) (onBits fun x => g.fn fun a => args a x) := by
  classical
  obtain ⟨_, ⟨m, rfl⟩, sign, t, rfl⟩ := hg
  let literals := univ.image fun a => (sign a, args a)
  have count : #literals ≤ 2 ^ (k + 1) := calc
    _ ≤ #((univ : Finset Bool) ×ˢ wires) :=
      card_le_card (image_subset_iff.2 fun a _ => mem_product.2 ⟨mem_univ _, mem a⟩)
    _ ≤ _ := by rw [card_product, card_univ, Fintype.card_bool]; omega
  have all : HasDepth (Set.range fun a => onBits (args a)) (1 + (k + 1))
      fun x => ∏ p ∈ literals, F2.ofBool (p.1 ^^ F2.toBool (onBits p.2 x)) :=
    HasDepth.prod count <| forall_mem_image.2 fun a _ =>
      .gate (fun _ v => F2.ofBool (sign a ^^ F2.toBool v)) (.const 0) (.input ⟨a, rfl⟩)
  refine ((HasDepth.gate (fun _ v => F2.ofBool (t ^^ F2.toBool v)) (.const 0) all).mono (by omega)).congr fun x => ?_
  rw [← F2.prod_eq_ite (c := ∀ a, (sign a ^^ args a fun i => F2.toBool (x i)) = true) literals _
    (by simp only [literals, forall_mem_image, mem_univ, forall_true_left, F2.ofBool_eq_one, onBits, F2.toBool_ofBool])]
  refine congrArg (fun b => F2.ofBool (t ^^ b)) ?_
  split_ifs with h
  exacts [decide_eq_true h, decide_eq_false h]

theorem HasCircuit.circ_of_andOr (h : HasCircuit f (2 ^ k) d .andOr) (hk : 1 ≤ k) :
    Circ (coords _) (2 ^ k * 2 ^ (k + 4)) (d * (k + 4)) {f} := by
  classical
  obtain ⟨n, hn, h⟩ := hasCircuit_iff.1 h
  obtain ⟨V, hV, network⟩ := inSizeDepth_iff_network.1 h
  let wires := V ∪ univ.image (Sum.elim (fun (i : Fin ℓ) x => x i) fun (b : Bool) _ => b)
  have few : #wires ≤ 2 ^ (k + 1) := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
    refine (card_union_le _ _).trans ((Nat.add_le_add hV card_image_le).trans ?_)
    rw [card_univ, Fintype.card_sum, Fintype.card_bool]
    omega
  have wire {d g} (hg : InNetwork .andOr ↑V d g) : g ∈ wires := by
    cases hg with
    | input _ i => exact mem_union_right _ (mem_image.2 ⟨.inl i, mem_univ _, rfl⟩)
    | const _ b => exact mem_union_right _ (mem_image.2 ⟨.inr b, mem_univ _, rfl⟩)
    | gate _ _ mem => exact mem_union_left _ mem
  refine Computes.circ (kind := formula (k + 4)) ⟨V.image onBits, card_image_le.trans (by omega), ?_⟩ fun _ _ => id
  suffices ∀ d g, InNetwork .andOr ↑V d g →
      Wire (formula (k + 4)) (coords (Fin ℓ)) ↑(V.image onBits) d (onBits g) by
    simpa using this _ _ network
  intro d g hg
  induction hg with
  | input _ i => exact .input ⟨i, funext fun x => by simp [onBits]⟩
  | const _ b => exact .const _
  | gate andOr args mem ih =>
    exact .gate (mem_coe.2 (mem_image_of_mem _ mem)) (hasDepth_of_andOr andOr (fun a => wire (args a)) few)
      (Set.forall_mem_range.2 ih)

theorem Family.AC1_subset_NC : Family.AC1 ⊆ Family.NC 2 := by
  rintro g ⟨C, large⟩
  refine Family.mem_NC_two C 6 (large.mono fun n small k hk room => ?_)
  have circuit := (isRobust_hasLogDepthCircuit inSizeDepth_andOr_of_binary).mono
    (show HasLogDepthCircuit .andOr (g.fn n) (n ^ C) by rwa [HasLogDepthCircuit, Nat.cast_pow, logb_pow]) room
  rw [HasLogDepthCircuit, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow] at circuit
  refine ⟨(Fintype.card_fin _).ge.trans circuit.card_le, (circuit.circ_of_andOr hk).mono ?_ ?_⟩
  · rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · exact (Nat.mul_le_mul_left k (by omega : k + 4 ≤ 6 * k)).trans_eq (by ring)

/-- The textbook inclusions. -/
theorem Family.inclusions :
    (Family.NC 1 ⊆ Family.L ∧ Family.L ⊆ Family.ParityL ∧ Family.ParityL ⊆ Family.NC 2) ∧
      Family.NC 1 ⊆ Family.AC1 ∧ Family.AC1 ⊆ Family.NC 2 :=
  ⟨⟨isRobust_hasBranchingProgram.NC_one_subset, L_subset_parityL, parityL_subset_NC⟩,
    AC1_eq ▸ (isRobust_hasLogDepthCircuit inSizeDepth_andOr_of_binary).NC_one_subset, AC1_subset_NC⟩

end LogDepthKeys
