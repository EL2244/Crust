import GraphIsomorphism.Matching.OnePart
import GraphIsomorphism.Matching.Setting

/-!
# Proposition 10.1, Case 1: some part has a structure of its own

We forget the tuples that meet two parts. In each part we keep the tuples that are long enough to show its structure,
and few enough for its isomorphisms to be computed. The paper keeps only the parts of one isomorphism type; here all are
kept.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise

section
variable {V C : Type} {parts : Finset (Finset V)} {R R' : Finset (List V)} {t w : ℕ} {χ χ' : List V → C} {Δ : Finset V}

open Classical in
/-- The length of the tuples that are kept in the part `Δ`. This is the paper's `l`. -/
def level (t w : ℕ) (χ : List V → C) (Δ : Finset V) : ℕ :=
  if ¬Homogeneous χ 1 Δ ∨ Homogeneous χ (40 * t) Δ then 1 else if Homogeneous χ 6 Δ then w else 7

theorem level_le (seven : 7 ≤ w) : level t w χ Δ ≤ w := by unfold level; split_ifs <;> omega

theorem homogeneous_onPart {h : ℕ} : Homogeneous (onPart χ Δ 1) h univ ↔ Homogeneous χ h Δ := by
  refine ⟨fun H u v nu nv su sv lu lv => ?_, fun H u v nu nv _ _ lu lv =>
    H _ _ (nu.map Subtype.val_injective) (nv.map Subtype.val_injective) (List.forall_mem_map.2 fun a _ => a.2)
      (List.forall_mem_map.2 fun a _ => a.2) (by lengths) (by lengths)⟩
  lift u to List {v // v ∈ Δ} using su
  lift v to List {v // v ∈ Δ} using sv
  simp only [List.length_map] at lu lv
  exact H u v (nu.of_map _) (nv.of_map _) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) lu lv

variable [DecidableEq V]

theorem level_smul {σ : Perm V} (iso : σ ∈ configIsos w χ χ') (pos : 1 ≤ t) (long : 40 * t ≤ w) :
    level t w χ' (σ • Δ) = level t w χ Δ := by
  have same (h) (le : h ≤ w) : Homogeneous χ' h (σ • Δ) = Homogeneous χ h Δ := propext (homogeneous_smul_iff iso le)
  rw [level, level, same 1 (by omega), same 6 (by omega), same _ long]

/-- The isomorphisms between what is kept of two parts. -/
def partIsos (t w : ℕ) (χ χ' : List V → C) (Δ Δ' : Finset V) : Set (Perm V) :=
  {g | level t w χ' Δ' = level t w χ Δ ∧ g ∈ localIsos (level t w χ Δ) χ χ' Δ Δ'}

theorem isLocal_partIsos : IsLocal (partIsos t w χ χ') where
  smul_eq h := h.2.1
  congr := fun ⟨same, onto, colors⟩ agree => ⟨same, (image_congr agree).trans onto, fun u sub len => by
    rw [← colors u sub len, List.map_congr_left fun v hv => agree v (sub v hv)]⟩
  trans {c d c' d' f g h} := fun ⟨lf, of, cf⟩ ⟨lg, og, cg⟩ ⟨lh, oh, ch⟩ => by
    have onto : (g⁻¹ * h) • c = d := by rw [mul_smul, oh, ← og, inv_smul_smul]
    refine ⟨by omega, by rw [mul_assoc, mul_smul, onto, of], fun u sub len => ?_⟩
    have sub' : ∀ v ∈ u.map ⇑(g⁻¹ * h), v ∈ d :=
      List.forall_mem_map.2 fun v hv => onto.le ((smul_mem_smul_finset_iff _).2 (sub v hv))
    rw [mul_assoc, Perm.coe_mul, ← List.map_map, cf _ sub' (by lengths), ← cg _ sub' (by lengths), List.map_map,
      ← Perm.coe_mul, mul_inv_cancel_left, ch u sub len]

variable [Fintype V] (H : Refinement parts R R' t w χ χ')
include H

/-- What is kept of a part is a coloring of points, or a query, or has a base by Theorem 8.1. -/
theorem Refinement.tractable (hΔ : Δ ∈ parts) : Tractable (level t w χ Δ) (onPart χ Δ 1) := by
  have := H.arity
  have := H.pos
  have coherent : IsCoherent w (onPart χ Δ 1) := by
    have := IsCoherent.restrict (w := w) (u := []) H.coherent ⟨(Subtype.val : {v // v ∈ Δ} → V), Subtype.val_injective⟩
      fun _ a a' b b' e => ⟨⟨b', (partOf_eq H.partition hΔ a'.2).le
        ((H.sees e).1 ((partOf_eq H.partition hΔ a.2).ge b.2))⟩, rfl⟩
    simp only [List.append_nil] at this
    exact this
  unfold level
  split_ifs with easy six
  · exact .inl rfl
  · obtain ⟨h, le, lt, alike, differ⟩ := six.exists_last (not_or.1 easy).2
    obtain ⟨u, len, base⟩ := exists_base coherent le (homogeneous_onPart.2 alike) (mt homogeneous_onPart.1 differ)
      (r := Nat.log 2 (Fintype.card V) + 1) (Nat.succ_pos _)
      ((Fintype.card_subtype_le _).trans_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two _)) (by omega)
    exact .inr (.inr ⟨by omega, u, by omega, base⟩)
  · exact .inr (.inl ⟨rfl, coherent.mono (by omega), homogeneous_onPart.2 (not_not.1 (not_or.1 easy).1),
      mt homogeneous_onPart.1 six⟩)

/-- What is kept of a part with a structure is not invariant under the alternating group. -/
theorem Refinement.breaks (hΔ : Δ ∈ parts) (differ : ¬Homogeneous χ (40 * t) Δ) :
    ∃ u : List V, (∀ v ∈ u, v ∈ Δ) ∧ u.length ≤ level t w χ Δ ∧ Breaks χ Δ u := by
  have := H.arity
  have := H.eight_le Δ hΔ
  unfold level
  split_ifs with easy six
  · exact exists_breaks (easy.resolve_right differ) (by omega)
  · obtain one | ⟨many, large⟩ := H.large
    · obtain ⟨Δ', hΔ', u, len, breaks⟩ := H.asymmetric
      exact ⟨u, fun v _ => mem_of_card_eq_one H.partition one hΔ v, by omega, card_le_one.1 one.le _ hΔ' _ hΔ ▸ breaks⟩
    · have room : (10 * t) ^ 2 ≤ #Δ := (Nat.pow_le_pow_iff_left (n := 4) (by decide)).1 <|
        (pow_mul ..).ge.trans (many.trans ((Nat.le_self_pow (by decide) _).trans (large Δ hΔ)))
      obtain ⟨u, sub, len, breaks⟩ := exists_breaks differ (by linarith [H.pos, Nat.le_mul_self t])
      exact ⟨u, sub, by omega, breaks⟩
  · obtain ⟨u, sub, len, breaks⟩ := exists_breaks six this
    exact ⟨u, sub, by omega, breaks⟩

/-- **Case 1.** The coset consists of the permutations that take what is kept of each part to what is kept of
another. -/
theorem Refinement.matches_componentwise (hΔ : Δ ∈ parts) (differ : ¬Homogeneous χ (40 * t) Δ) :
    Matches parts R R' (componentwise parts parts (partIsos t w χ χ')) := by
  have permutes (σ) (hσ : σ ∈ componentwise parts parts (partIsos t w χ χ')) : σ • parts = parts :=
    MulAction.mem_stabilizer_finset'.2 fun Δ hΔ => let ⟨_, mem, iso⟩ := hσ Δ hΔ; iso.2.1 ▸ mem
  refine ⟨fun f hf g hg h hh c hc => ?_, permutes, fun σ hσ maps Δ hΔ => ?_, ?_⟩
  · -- It is a coset.
    obtain ⟨d', hd', ih⟩ := hh c hc
    obtain ⟨d, hd, rfl⟩ := mem_smul_finset.1 ((permutes g hg).ge hd')
    obtain ⟨_, -, ig⟩ := hg d hd
    obtain ⟨c', hc', iso⟩ := hf d hd
    exact ⟨c', hc', isLocal_partIsos.trans iso ig (ig.2.1 ▸ ih)⟩
  · -- It contains the isomorphisms, since the refinement is canonical.
    have iso := H.canonical σ hσ maps
    have := H.long
    have := H.pos
    exact ⟨σ • Δ, hσ.le ((smul_mem_smul_finset_iff σ).2 hΔ), level_smul iso H.pos H.long, rfl,
      fun u _ len => iso u (len.trans (level_le (by omega)))⟩
  · -- It has lost a 3-cycle of `Δ`.
    obtain ⟨u, sub, len, a, ha, b, hb, c, hc, ab, ac, bc, ne⟩ := H.breaks hΔ differ
    refine ⟨Δ, hΔ, a, ha, b, hb, c, hc, ab, ac, bc, fun σ hσ hσ' => ne ?_⟩
    obtain ⟨_, -, -, -, colors⟩ := hσ Δ hΔ
    obtain ⟨_, -, -, -, colors'⟩ := hσ' Δ hΔ
    rw [← colors' u sub len, Perm.coe_mul, ← List.map_map, colors _ (List.forall_mem_map.2 fun v hv => ?_) (by lengths)]
    rw [Perm.threeCycle_apply ab ac bc]
    split_ifs
    exacts [hb, hc, ha, sub v hv]

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V C : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (C a)] {χ χ' : ∀ a, List (V a) → C a} {t w size price : α → ℕ}
  {parts : ∀ a, Finset (Finset (V a))} {R R' : ∀ a, Finset (List (V a))} {Δ Δ' : ∀ a, Finset (V a)}

theorem ptime_level (tuples : PTime e fun a => tuplesUpTo (V a) (w a))
    (hχ : PTime (ext e fun a => List (V a)) fun p => χ p.1 p.2) (hΔ : PTime e Δ) (ht : PTime e t) (hw : PTime e w)
    (long : ∀ a, 1 ≤ t a ∧ 40 * t a ≤ w a) : PTime e fun a => level (t a) (w a) (χ a) (Δ a) := by
  have test {h : α → ℕ} (hh : PTime e h) (le : ∀ a, 1 ≤ t a ∧ 40 * t a ≤ w a → h a ≤ w a) :
      PDec e fun a => Homogeneous (χ a) (h a) (Δ a) := pdec_homogeneous tuples hχ hΔ hh fun a => le a (long a)
  classical
  exact .ite ((test (.const 1) (by omega)).not.or (test ((PTime.const 40).mulNat ht) (by omega))) (.const 1)
    (.ite (test (.const 6) (by omega)) hw (.const 7))

/-- The isomorphisms between two disjoint unions are put together from those between each pair of parts. -/
theorem Computes.componentwise {iso : ∀ a, Finset (V a) → Finset (V a) → Set (Perm (V a))} (hV : Listed e V)
    (hparts : PTime e parts) (partition : ∀ a v, ∃! Δ, Δ ∈ parts a ∧ v ∈ Δ) (isLocal : ∀ a, IsLocal (iso a))
    (pair : Computes (fun p => O p.1.1)
      (sub (ext e fun a => Finset (V a) × Finset (V a)) fun p => p.2 ∈ parts p.1 ×ˢ parts p.1)
      (fun p => price p.1.1) fun p => iso p.1.1 p.1.2.1 p.1.2.2) :
    Computes O e (fun a => #(parts a) ^ 2 * price a) fun a => componentwise (parts a) (parts a) (iso a) := by
  have table := Finds.each (O := O) (c := fun a _ => price a) (P := fun a i M => M = iso a i.1 i.2)
    (hparts.sprod hparts) (pair.finds fun _ => rfl)
  refine (table.andThen (c' := fun _ => 0) (PTime.computes ?_)).mono fun a => by simp [sq]
  refine PTime.componentwise (by polytime) (by polytime) (by polytime) ?_ (fun _ => isLocal _)
    (fun p v => (partition _ v).exists) fun p c hc d hd v vc vd => (partition _ v).unique ⟨hc, vc⟩ ⟨hd, vd⟩
  refine PTime.congr ?_ fun q => (q.1.1.2 ⟨q.1.2, mem_product.2 q.2⟩).symm
  polytime

variable (H : ∀ a, Refinement (parts a) (R a) (R' a) (t a) (w a) (χ a) (χ' a)) (hV : Listed e V)
  (hχ : PTime (ext e fun a => List (V a)) fun p => χ p.1 p.2)
  (hχ' : PTime (ext e fun a => List (V a)) fun p => χ' p.1 p.2) (ht : PTime e t) (hw : PTime e w)
  (time : PBound e fun a => (Fintype.card (V a) + 1) ^ w a) (oracle : Answers O e size price)
  (fits : ∀ a, ∀ Δ ∈ parts a, #Δ ≤ size a)
include H hV hχ hχ' ht hw time oracle fits

/-- Two parts are compared with at most one query. -/
theorem computes_partIsos (hΔ : PTime e Δ) (hΔ' : PTime e Δ') (mem : ∀ a, Δ a ∈ parts a) :
    Computes O e price fun a => partIsos (t a) (w a) (χ a) (χ' a) (Δ a) (Δ' a) := by
  have long (a) : 1 ≤ t a ∧ 40 * t a ≤ w a := ⟨(H a).pos, (H a).long⟩
  have hlevel := ptime_level (ptime_tuplesUpTo hV hw time) hχ hΔ ht hw long
  have hlevel' := ptime_level (ptime_tuplesUpTo hV hw time) hχ' hΔ' ht hw long
  have isos := computes_localIsos hV hχ hχ' hlevel
    (time.of_le fun a => Nat.pow_le_pow_right (Nat.succ_pos _) (level_le (by have := long a; omega)))
    oracle hΔ hΔ' (fun a => (H a).tractable (mem a)) fun a => fits a _ (mem a)
  refine (isos.map (g := fun a M => if level (t a) (w a) (χ' a) (Δ' a) = level (t a) (w a) (χ a) (Δ a) then M else ∅)
    (.ite (.eq hlevel'.weaken hlevel.weaken) .var (by polytime))).congr fun a => Set.ext fun g => ?_
  split_ifs with same
  exacts [and_iff_right same, iff_of_false (fun h => same h.1) id]

/-- The coset of Case 1 is computed with at most one query for each pair of parts. -/
theorem computes_componentwise (hparts : PTime e parts) :
    Computes O e (fun a => #(parts a) ^ 2 * price a) fun a =>
      componentwise (parts a) (parts a) (partIsos (t a) (w a) (χ a) (χ' a)) := by
  refine .componentwise hV hparts (fun a => (H a).partition) (fun _ => isLocal_partIsos) ?_
  exact computes_partIsos (fun p : With fun a i => i ∈ parts a ×ˢ parts a => H p.1.1) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (time.pull _ (by input)) (oracle.pull _ (by input)) (fun _ => fits _)
    (by polytime) (by polytime) fun p => (mem_product.1 p.2).1

end GraphIsomorphism
