import FregeModP.UpperBounds.DoubleCounting
/-!
# A counter without counting gates

Put the entries at the leaves of a tree with `D` levels, in which each node has `L` children. The count of a node,
modulo `2 ^ L`, has `L` bits. Each is a function of the `L ^ 2` bits of the children, and is written as a DNF in them.
So the formulas have depth `2 D`, and size 2^poly(L).
-/
namespace FregeModP.UpperBounds.TreeCounter
open ProofSystems Finset Game
variable {p σ d w L D : ℕ} {V ι : Type} {G : Game p V}

/-- Any Boolean function of `w` answers is the answer to one question, its DNF. -/
theorem exists_dnf {f : Answers p V → Bool} (hf : Determined (Within G.gates σ d) w f)
    (hσ : σ + 2 * w + 5 ≤ G.logSize) (hd : d + 2 ≤ G.depth) :
    ∃ A, Within G.gates (σ + 2 * w + 5) (d + 2) A ∧ G.Proves (15 * w + 11) fun α => α A = f α := by
  classical
  obtain ⟨s, few, small, same⟩ := hf
  -- The term of a set `t` says that the questions in `t` are the ones that are answered with "true".
  let term (t : Finset (Formula p V)) := conjunction (s.toList.map fun A => (A, decide (A ∈ t)))
  let terms := {t ∈ s.powerset | f (· ∈ t)}.toList.map term
  have small_term (t) : Within G.gates (σ + 1 + w + 2) (d + 1) (term t) :=
    .conjunction (by simpa using small) (by simpa using few)
  have meaning (t) : G.Proves (6 * w + 1) fun α => α (term t) = true ↔ ∀ A ∈ s, α A = decide (A ∈ t) :=
    (proves_conjunction (G := G) (small_term t).mono).imp
      (fun α h => by simpa only [List.forall_mem_map, mem_toList] using h) (by simpa using few)
  have short : terms.length ≤ 2 ^ w := by
    rw [List.length_map, length_toList]
    exact (card_filter_le _ _).trans (card_powerset s ▸ Nat.pow_le_pow_right two_pos few)
  have small_dnf := Within.bigOr (l := terms) (List.forall_mem_map.2 fun t _ => small_term t) short
  have only_if : G.Proves (6 * w + 1 + w + 5) fun α => α (bigOr terms) = true → f α = true :=
    proves_bigOr_elim small_dnf.mono short <| List.forall_mem_map.2 fun t ht =>
      (meaning t).imp fun α iff said => (same (iff.1 said)).trans (mem_filter.1 (mem_toList.1 ht)).2
  have conversely : G.Proves (7 * w + 5 + w) fun α => f α = true → α (bigOr terms) = true := by
    refine .by_cases (f := fun α => {A ∈ s | α A})
      ⟨s, few, fun A hA => (small A hA).mono, fun _ _ _ => by grind⟩ fun t => ?_
    have agree {α : Answers p V} (eq : {A ∈ s | α A} = t) : ∀ A ∈ s, α A = decide (A ∈ t) := by simp +contextual [← eq]
    by_cases ht : t ∈ {t ∈ s.powerset | f (· ∈ t)}
    · exact ((meaning t).and (proves_bigOr_intro small_dnf.mono short (List.mem_map_of_mem (mem_toList.2 ht)))).imp
        fun α both eq _ => both.2 (both.1.2 (agree eq))
    · exact .obvious fun α eq holds =>
        (ht (mem_filter.2 ⟨mem_powerset.2 (eq ▸ filter_subset _ s), same (agree eq) ▸ holds⟩)).elim
  exact ⟨_, small_dnf.mono, (only_if.and conversely).imp fun α both => Bool.eq_iff_iff.2 ⟨both.1, both.2⟩⟩

/-- So a number of `L` bits that depends on `w` answers can be read from `L` answers. -/
theorem exists_bits {f : Answers p V → ZMod (2 ^ L)} (hf : Determined (Within G.gates σ d) w f)
    (hσ : σ + 2 * w + 5 ≤ G.logSize) (hd : d + 2 ≤ G.depth) :
    ∃ g, Determined (Within G.gates (σ + 2 * w + 5) (d + 2)) L g ∧ G.Proves (L * (15 * w + 11)) fun α => g α = f α := by
  let bits : ZMod (2 ^ L) ≃ (Fin L → Bool) := Fintype.equivOfCardEq (by simp)
  choose A small meaning using fun i => exists_dnf (hf.map (bits · i)) hσ hd
  refine ⟨fun α => bits.symm fun i => α (A i), by simpa using (Determined.answers small).map bits.symm, ?_⟩
  exact (Proves.all meaning).imp (fun α each => by simp [each]) (by simp)

variable [DecidableEq ι] {X : ι → V} {address : ι → ℕ} {j : ℕ}

/-- The function `value` is the count at a node of height `j`. Each entry has an address, whose digits in base `L`
lead to its leaf, and the law holds for the sets that have at most one entry at each leaf. -/
structure IsNode (G : Game p V) (X : ι → V) (address : ι → ℕ) (L j : ℕ)
    (value : Finset ι → Answers p V → ZMod (2 ^ L)) : Prop where
  determined : ∀ S, Determined (Within G.gates (j * (2 * (L * L) + 5)) (2 * j)) L (value S)
  law : ∀ S i, i ∉ S → Set.InjOn (address · % L ^ j) (insert i S : Finset ι) →
    G.Proves (j * (2 * (L * (15 * (L * L) + 11)))) fun α => value (insert i S) α = value S α + (α (.var (X i))).toNat

/-- A leaf reads its one entry. -/
theorem exists_leaf (pos : 0 < L) : ∃ value, IsNode G X address L 0 value := by
  refine ⟨fun S α => S.toList.head?.elim 0 fun i => (α (.var (X i))).toNat, fun S => ?_, fun S i new inj => ?_⟩
  · cases S.toList.head? with
    | none => exact ⟨∅, by simp [dependsOn_const]⟩
    | some i =>
      exact ((Determined.answer (Within.var (X i))).map fun a => (a.toNat : ZMod (2 ^ L))).mono (fun _ => id) pos
  · obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun i' hS =>
      new (inj (x₁ := i') (x₂ := i) (by simp [hS]) (by simp) (by simp [Nat.mod_one]) ▸ hS)
    exact .obvious fun α => by simp

/-- A node adds up its children. Only the child that gets the new entry changes. -/
theorem IsNode.exists_parent {child} (node : IsNode G X address L j child) (pos : 0 < L)
    (hσ : (j + 1) * (2 * (L * L) + 5) ≤ G.logSize) (hd : 2 * (j + 1) ≤ G.depth) :
    ∃ value, IsNode G X address L (j + 1) value := by
  rw [Nat.succ_mul] at hσ
  let digit (i : ι) : Fin L := ⟨address i / L ^ j % L, Nat.mod_lt _ pos⟩
  have total (S : Finset ι) := (Determined.pi fun a => node.determined {i ∈ S | digit i = a}).map (∑ a, · a)
  rw [Fintype.card_fin] at total
  choose value determined sum using fun S => exists_bits (total S) (by omega) (by omega)
  refine ⟨value, fun S => Nat.succ_mul j _ ▸ determined S, fun S i new inj => ?_⟩
  have changed := node.law {i' ∈ S | digit i' = digit i} i (by simp [new]) fun a ha b hb eq => by
    have below {a} (ha : a ∈ insert i {i' ∈ S | digit i' = digit i}) : a ∈ insert i S ∧ digit a = digit i := by
      rcases mem_insert.1 ha with rfl | ha
      exacts [⟨mem_insert_self _ _, rfl⟩, (mem_filter.1 ha).imp_left mem_insert_of_mem]
    have digits := congrArg Fin.val ((below ha).2.trans (below hb).2.symm)
    refine inj (below ha).1 (below hb).1 ?_
    simp only [digit, Nat.mod_pow_succ] at digits eq ⊢
    rw [eq, digits]
  rw [Nat.succ_mul j]
  refine ((sum (insert i S)).and ((sum S).and changed)).imp fun α ⟨after, before, changed⟩ => ?_
  have each (a) : child {i' ∈ insert i S | digit i' = a} α =
      child {i' ∈ S | digit i' = a} α + if digit i = a then ((α (.var (X i))).toNat : ZMod (2 ^ L)) else 0 := by
    rcases eq_or_ne (digit i) a with rfl | ne
    · simp only [filter_insert, ite_true, changed]
    · simp only [filter_insert, ite_eq_right ne, add_zero]
  simp only [after, before, each, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

theorem exists_node (pos : 0 < L) (hσ : j * (2 * (L * L) + 5) ≤ G.logSize) (hd : 2 * j ≤ G.depth) :
    ∃ value, IsNode G X address L j value := by
  induction j with
  | zero => exact exists_leaf pos
  | succ j ih =>
    obtain ⟨child, node⟩ := ih ((Nat.mul_le_mul_right _ j.le_succ).trans hσ) (by omega)
    exact node.exists_parent pos hσ hd

/-- **The counter**, at the root of the tree. -/
theorem nonempty_counter [Fintype ι] (X : ι → V) (few : Fintype.card ι ≤ L ^ D) (shallow : D < L)
    (hσ : 7 * L ^ 4 ≤ G.logSize) (hd : 2 * D ≤ G.depth) : Nonempty (Counter G X (2 ^ L) L (52 * L ^ 4)) := by
  have pos : 0 < L := by omega
  have linear : L ≤ L ^ 4 := Nat.le_self_pow (by omega) L
  have square : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right pos (by omega)
  have cube : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right pos (by omega)
  have size : D * (2 * (L * L) + 5) ≤ G.logSize := (Nat.mul_le_mul_right _ shallow.le).trans (by linarith)
  let address := Fintype.equivFin ι
  obtain ⟨value, determined, law⟩ := exists_node (G := G) (X := X) (address := (address ·)) pos size hd
  refine ⟨value, L, fun S => (determined S).mono (fun A hA => hA.mono size hd) le_rfl, by linarith, fun S i new => ?_⟩
  refine (law S i new fun a _ b _ eq => ?_).mono ((Nat.mul_le_mul_right _ shallow.le).trans (by linarith))
  simpa [Nat.mod_eq_of_lt ((Fin.is_lt _).trans_le few), Fin.val_inj] using eq

end FregeModP.UpperBounds.TreeCounter
