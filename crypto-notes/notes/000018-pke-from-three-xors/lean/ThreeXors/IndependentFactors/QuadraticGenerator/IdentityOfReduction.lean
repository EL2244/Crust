import ThreeXors.IndependentFactors.QuadraticGenerator.OutputOfReduction

/-! # The identity of the reduction

Lemma 21.24 (`Print.identity`). The table that the reduction computes has the form of the generator plus the hidden bit
times K_*, up to tables that Y₀ and the cofactors absorb. We call two tables congruent if their sum is absorbed in this
way.

Multiply out the masked factors of each wire. The cross terms, together with the term of K_*, are the unknown terms, and
those on the wire u are congruent to its value times the product P_u of its new factors. The product of the two forms at
u contains that same table, so it cancels. The numbers (1) to (5) are the steps of the paper's proof. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Quad

open Pke.Keys Classical

variable {X V Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm] [Fintype Jx] {T : Setting X V Cm Jx}

namespace Setting

/-- The tables that Y₀ and the cofactors absorb: a remainder, plus multiples of the aggregates of the view. -/
private noncomputable def absorbed (v : T.View) : Keys.Sub X := T.U ⊔ ⨆ l, scale (letter v l) (T.Ξ l)

variable {v : T.View} {t : Table X}

private theorem remainder_mem_absorbed (h : t ∈ T.U) : t ∈ absorbed v := Submodule.mem_sup_left h

private theorem aggregate_mul_mem_absorbed (l : T.Letter) (h : t ∈ T.Ξ l) : letter v l * t ∈ absorbed v :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem l (mul_mem_scale _ h))

/-- An absorbed table is a remainder plus a multiple of each aggregate. -/
private theorem exists_of_absorbed (h : t ∈ absorbed v) :
    ∃ (r : T.U) (ζ : ∀ l, T.Ξ l), t = r + ∑ l, letter v l * ζ l := by
  obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) _ t).1 (by simpa using ht)
  choose ζ mem eq using fun l => mem_scale.1 (μ l).2
  exact ⟨⟨r, hr⟩, fun l => ⟨ζ l, mem l⟩, by simp only [eq]⟩

/-- Step (1): merging the products of all wires into the three products of the sectors changes their sum only by a
remainder. -/
private theorem sector_cross_terms_mem (good : T.Good) (mem : ∀ o, (v.2.1 o).1 ∈ Bl (T.w.cell o)) :
    ∑ π, factor v π 0 * factor v π 1 +
      ∑ x, (∑ j, (v.2.1 (some (mask x 0 j))).1) * ∑ j, (v.2.1 (some (mask x 1 j))).1 ∈ T.U := by
  rw [← Finset.sum_fiberwise Finset.univ plane, ← Finset.sum_add_distrib]
  refine sum_mem fun π _ => ?_
  rw [factor, factor, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine sum_mem fun x hx => ?_
  rw [← Finset.sum_erase_add _ _ hx, add_assoc, Table.add_self, add_zero]
  refine sum_mem fun x' hx' => ?_
  obtain ⟨ne, hx'⟩ := Finset.mem_erase.1 hx'
  have same : plane x = plane x' := (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm
  rw [Finset.sum_mul_sum]
  refine sum_mem fun j _ => sum_mem fun j' _ => ?_
  have prod := Bl.mul_inter (mem (some (mask x 0 j))) (mem (some (mask x' 1 j')))
  obtain u | g := x <;> obtain u' | g' := x'
  · exact good.cross_item u u' j j' (fun e => ne (congrArg _ e.symm)) prod
  · cases same
  · cases same
  · exact good.cross_gate g g' j j' (fun e => ne (congrArg _ e.symm)) (Option.some.inj same) prod

end Setting

namespace Print
open Setting

variable {s : ℕ} {ε : ℝ} (m : Print T s ε) {κ : Coef X V Cm Jx} {c : V → F2} {val : Wire V Cm Jx → Table X}
  {out : Item V Cm → Table X} (good : T.Good) (runs : Runs T.w.item m.rank κ c val out) (q : m.Coins)
  {E : Item V Cm → F2 × F2 → Table X} (mem : ∀ i b, E i b ∈ Bl (T.w.item i))

/-- The product P_u of the two new factors at a wire. -/
private noncomputable def wireProd (q : m.Coins) (x : Wire V Cm Jx) : Table X :=
  (∑ j, m.wireTable q.2.2 x j 0) * ∑ j, m.wireTable q.2.2 x j 1

/-- One side Q of the sharing at an input wire: the sum of its shares. -/
private noncomputable def side (q : m.Coins) (t : (V × V) × F2) : Table X :=
  ∑ o with T.target o = t, m.prods q o 0 * m.prods q o 1

include good in
/-- Share: the product at an input wire is congruent to the sum of its two sides. -/
private theorem input_product_congr_sides (z) (u : V × V) :
    m.wireProd q (.inl u) + (m.side q (u, 0) + m.side q (u, 1)) ∈ absorbed (m.view val q z) := by
  have valid := m.valid_inputData good q.2.2
  have left : T.w.inputs.left (m.inputData q.2.2) u = ∑ j, m.wireTable q.2.2 (.inl u) j 0 := by
    simp [Pairs.left, Windows.inputs, inputData, Finset.sum_filter, Fintype.sum_prod_type (α₂ := Cm)]
  have right : T.w.inputs.right (m.inputData q.2.2) u = ∑ j, m.wireTable q.2.2 (.inl u) j 1 := by
    simp [Pairs.right, Windows.inputs, inputData, Finset.sum_filter, Fintype.sum_prod_type (α₂ := Cm)]
  have sides : ∑ o with T.share.org o = u, m.prods q o 0 * m.prods q o 1 = m.side q (u, 0) + m.side q (u, 1) := by
    simp only [side, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h : T.share.org o = u <;> rcases F2.eq_zero_or_one (T.share.side o) with e | e <;> simp [target, h, e]
  rw [wireProd, ← left, ← right, m.σ.identity q.1.1 _ valid, ← sides, add_comm, add_assoc, ← add_assoc]
  erw [Table.add_self, zero_add]
  exact add_mem (remainder_mem_absorbed (good.share_rest u (m.σ.rest_mem _ _ valid u))) (sum_mem fun l _ =>
    aggregate_mul_mem_absorbed (.inr (.inr (.inl l))) (good.share_cof u l (m.σ.cof_mem _ _ valid u l)))

include good in
/-- Copy: a side is congruent to the product of the two factors that are encrypted for it. -/
private theorem side_congr_new_factors (z) (u : V × V) (e : F2) :
    m.side q (u, e) + (∑ j, m.itemTable q.1.2 (u, 0, j) e) * ∑ j, m.itemTable q.1.2 (u, 1, j) e ∈
      absorbed (m.view val q z) := by
  let d : T.share.sides.Data := (fun j => m.prods q j 0, fun j => m.prods q j 1)
  have valid : T.share.sides.Valid d := ⟨fun j => m.σ.prod_mem _ _ (m.valid_inputData good _) j 0,
    fun j => m.σ.prod_mem _ _ (m.valid_inputData good _) j 1⟩
  have left (o) : T.share.sides.left d o = m.prods q o 0 := by simp [Pairs.left, Share.sides, d, Finset.sum_filter]
  have right (o) : T.share.sides.right d o = m.prods q o 1 := by simp [Pairs.right, Share.sides, d, Finset.sum_filter]
  have merged := m.χ.identity_merged T.target q.1.2 (u, e) d (m.sidePosts q.1.2 (m.prods q)) fun _ _ => rfl
  have comp (a) : ∑ j, m.itemTable q.1.2 (u, a, j) e = ∑ j, m.χ.merged T.target q.1.2 (u, e) j a :=
    T.copyComp.sum_comp fun j => m.χ.merged T.target q.1.2 (u, e) j a
  rw [show m.side q (u, e) = _ from .trans (by simp only [left, right, side] <;> congr!) merged, comp, comp,
    add_assoc _ (_ + _), add_right_comm, Table.add_self, zero_add]
  refine add_mem (remainder_mem_absorbed (add_mem (good.copy_cross _ (m.χ.cross_mem _ _ _)) (sum_mem fun o _ =>
    good.copy_rest o (m.χ.rest_mem _ _ _ (valid.right_mem o) _ fun o => m.χ.post_mem o _ valid)))) ?_
  exact sum_mem fun l _ => aggregate_mul_mem_absorbed (.inr (.inr (.inr l))) (sum_mem fun o _ =>
    good.copy_cof o l (m.χ.cof_mem _ _ _ (valid.right_mem o) l))

include good runs in
/-- Step (5): at an input wire, the product of the selected factors is congruent to side 0 plus the value of the wire
times its product P. -/
private theorem input_congr_selected_side (z) (u : V × V) :
    val (.inl u) * m.wireProd q (.inl u) + m.side q (u, 0) +
      (∑ j, m.itemTable q.1.2 (u, 0, j) (c u.1 * c u.2)) * ∑ j, m.itemTable q.1.2 (u, 1, j) (c u.1 * c u.2) ∈
      absorbed (m.view val q z) := by
  have live := m.side_congr_new_factors good q (val := val) z u (c u.1 * c u.2)
  rw [runs.input]
  rcases F2.eq_zero_or_one (c u.1 * c u.2) with h | h <;> rw [h] at live ⊢
  · rwa [show (fun _ => 0 : Table X) = 0 from rfl, zero_mul, zero_add]
  · convert add_mem (m.input_product_congr_sides good q z u) live using 1
    rw [show (fun _ => 1 : Table X) = 1 from rfl]
    linear_combination -Table.add_self (m.side q (u, 1))

include good mem in
/-- The ciphertexts of an item are blind to its window. -/
private theorem item_ciphertext_mem (i b) : m.itemTable q.1.2 i (b.1 * b.2) + E i b ∈ Bl (T.w.item i) :=
  add_mem (m.itemTable_mem good _ _ _) (mem i b)

include good runs mem in
/-- Step (3): the sum of the unknown terms on a wire is congruent to the value of the wire times its product P. Here the
boxes are opened and the terms are copied and merged. -/
private theorem unknown_terms_congr_wireProd (x : Wire V Cm Jx) :
    val x * (∑ o, (∑ j, known m.v₀ m.j₀ (m.forms q (κ, E)) (o, x) j) * m.ν.value o (q.2.1 o) + m.wireProd q x) ∈
      absorbed (m.view val q (κ, E)) := by
  -- Lemma 21.6 writes the sum of the terms as the product of the wire, plus remainders and multiples of aggregates.
  have hA := runs.known_mem (m.wireTable_mem good q.2.2) (m.item_ciphertext_mem good q mem) m.v₀ m.j₀
  have valid := T.w.debts.valid_data m.ν (idle := Idle m.rank) hA q.2.1
  have merged := T.w.debts.identity m.ν m.μ Windows.owedWire (some x) (fun d h => runs.known_idle m.v₀ m.j₀ h)
    q.2.1 q.2.2 (fun o => m.ν.post o (q.2.1 o)) (m.view val q (κ, E)).2.2 (fun _ _ _ => rfl) fun _ _ => rfl
  have comp (a) : ∑ j, m.wireTable q.2.2 x j a = ∑ j, m.μ.merged Windows.owedWire q.2.2 (some x) j a :=
    T.normComp.sum_comp fun j => m.μ.merged Windows.owedWire q.2.2 (some x) j a
  -- All tables lie in their spaces, and only the owed terms contribute.
  have tag : val x ∈ Bl (T.w.tag x) := by
    cases x
    exacts [runs.input _ ▸ const_mem_Bl _, runs.gate_mem _]
  have space (d) : ∑ j, known m.v₀ m.j₀ (m.forms q (κ, E)) d j ∈ T.w.debts.space d :=
    sum_mem fun j _ => Submodule.mem_iSup_of_mem j (hA d j)
  have only (o) : (∑ j, known m.v₀ m.j₀ (m.forms q (κ, E)) (o, x) j) * m.ν.value o (q.2.1 o) =
      if Windows.Owed (o, x) then (∑ j, known m.v₀ m.j₀ (m.forms q (κ, E)) (o, x) j) * m.ν.value o (q.2.1 o)
      else 0 := by
    split_ifs with h
    exacts [rfl, by simp [forms, runs.known_of_not_owed m.v₀ m.j₀ h]]
  have posts : T.opening.Valid fun o => m.ν.post o (q.2.1 o) := fun o => m.ν.post_mem o _
  have posts' : T.norm.Valid (m.view val q (κ, E)).2.2 := fun d => m.μ.post_mem d _ valid
  have mul {a : Table X} {W : Keys.Sub X} (h : a ∈ W) : val x * a ∈ Bl (T.w.tag x) * W := Submodule.mul_mem_mul tag h
  -- The product of the wire cancels.
  rw [show ∑ o, (∑ j, known m.v₀ m.j₀ (m.forms q (κ, E)) (o, x) j) * m.ν.value o (q.2.1 o) = _ from
    (Finset.sum_congr rfl fun o _ => only o).trans (.trans (by simp [Finset.sum_filter, Windows.owedWire_eq_some,
      Fintype.sum_prod_type (α₂ := Wire V Cm Jx), forms, and_comm (a := Windows.Owed _), ite_and]) merged),
    wireProd, comp, comp, add_assoc _ (_ + _), add_assoc _ (_ + _), add_right_comm, Table.add_self, zero_add]
  simp only [mul_add, Finset.mul_sum _ _ (val x), mul_left_comm (val x) (Board.total _ _ _)]
  -- The rest is absorbed, by (Unknown-remainders).
  refine add_mem (add_mem (remainder_mem_absorbed (add_mem (good.norm_cross x (mul (m.μ.cross_mem _ _ _)))
    (sum_mem fun d hd => ?_))) (sum_mem fun l _ => aggregate_mul_mem_absorbed (.inr (.inl l)) (sum_mem fun d hd => ?_)))
    (sum_mem fun l _ => aggregate_mul_mem_absorbed (.inl l) (sum_mem fun d hd => ?_))
  all_goals obtain ⟨owed, rfl⟩ : Windows.Owed d ∧ d.2 = x := by simpa [Windows.owedWire_eq_some] using hd
  · exact add_mem (good.norm_rest d owed (mul (m.μ.rest_mem _ _ _ (valid.right_mem d) _ posts')))
      (good.open_rest d owed (mul (Submodule.mul_mem_mul (space d) (m.ν.rest_mem _ _ _ _ posts))))
  · exact good.norm_cof d l owed (mul (m.μ.cof_mem _ _ _ (valid.right_mem d) l))
  · exact good.open_cof d l owed (mul (Submodule.mul_mem_mul (space d) (m.ν.cof_mem _ _ _ _)))

include runs in
/-- Step (2): the unknown terms add up to the hidden bit times K_*, plus each mask times the non-constant part of the
opposite form. -/
private theorem sum_unknown_terms (f : Cell V Cm Jx → Form X (Wire V Cm Jx)) (k : ∀ o, m.ν.Key o) :
    ∑ y, val y * ∑ o, (∑ j, known m.v₀ m.j₀ f (o, y) j) * m.ν.value o (k o) = c m.v₀ • m.ν.value none (k none) +
      ∑ x, ∑ a, m.maskSum k x a * ∑ j, ∑ y, f (some (mask x a.rev j)) (some y) * val y := by
  have square : val (.inl (m.v₀, m.v₀)) * m.ν.value none (k none) = c m.v₀ • m.ν.value none (k none) := by
    rw [runs.input]
    funext x
    rcases F2.eq_zero_or_one (c m.v₀) with h | h <;> simp [h]
  simp only [sum_over_boxes, mul_add, Finset.sum_add_distrib, known, Option.elim, partner_mask]
  congr 1
  · simp [ite_and, square]
  · simp only [← Finset.mul_sum _ _ (∑ _, _), Finset.mul_sum _ _ (val _)]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_))
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, maskSum]
    ring

/-- **Lemma 21.24.** If the active selection tables are the outputs of the program, then the table of the reduction for
the guess `b` is Ψ of its view with the bit `c v₀ + b`, after a translation of Y₀ and the cofactors within their
spaces. -/
theorem identity (good : T.Good) (runs : Runs T.w.item m.rank κ c val out) (q : m.Coins)
    {E : Item V Cm → F2 × F2 → Table X} (mem : ∀ i b, E i b ∈ Bl (T.w.item i))
    (live : ∀ i, E i (liveAt c i.1) = out i) :
    ∃ (r : T.U) (ζ : ∀ l, T.Ξ l), ∀ b (u : Table X) ξ, m.table b u ξ q (κ, E) =
      Setting.output (c m.v₀ + b) (u + (r : Table X)) (fun l => ξ l + (ζ l : Table X)) (m.view val q (κ, E)) := by
  -- `e x a` is the table H that is added to a mask. At an input wire it is a new factor of the selected side.
  let f := m.forms q (κ, E)
  let e (x a) := ∑ j, Form.eval val (f (some (mask x a j)))
  have item (u a) : e (.inl u) a = ∑ j, m.itemTable q.1.2 (u, a, j) (c u.1 * c u.2) :=
    Finset.sum_congr rfl fun j _ => (runs.eval_form_item _).trans (by
      rw [show (κ, E).2 = E from rfl, live, add_left_comm, Table.add_self, add_zero]; rfl)
  -- Step (4): at a gate, the product of the two tables is the value of the gate times its product P.
  have gate (g) : e (.inr g) 0 * e (.inr g) 1 = val (.inr g) * m.wireProd q (.inr g) := by
    simp only [e, f, forms, form, mask, map_smul, smul_eq_mul, ← Finset.sum_mul, runs.gate g, wireProd]
    ring
  have masked (x a) : ∑ j, ((m.view val q (κ, E)).2.1 (some (mask x a j))).1 = m.maskSum q.2.1 x a + e x a :=
    Finset.sum_add_distrib
  -- Add up the congruences of steps (1), (3) and (5). Their sum gives the translation.
  have planes := sector_cross_terms_mem (v := m.view val q (κ, E)) good fun o =>
    add_mem (good.cell o ▸ m.ν.value_mem o _)
      (runs.eval_form_mem (m.wireTable_mem good q.2.2) (m.item_ciphertext_mem good q mem) o)
  have all := add_mem (add_mem (remainder_mem_absorbed planes)
    (sum_mem (t := Finset.univ) fun x _ => m.unknown_terms_congr_wireProd good runs q mem x))
    (sum_mem (t := Finset.univ) fun u _ => m.input_congr_selected_side good runs q (κ, E) u)
  obtain ⟨r, ζ, eq⟩ := exists_of_absorbed all
  refine ⟨r, ζ, fun b u ξ => ?_⟩
  have first : ∑ u, m.side q (u, 0) = ∑ o with T.share.side o = 0, m.prods q o 0 * m.prods q o 1 := by
    simp only [side, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [target, ite_and]
  -- Multiply out the masked factors, and split the cross terms into known and unknown ones.
  have cross : ∑ x, (m.maskSum q.2.1 x 0 + e x 0) * (m.maskSum q.2.1 x 1 + e x 1) =
      ∑ x, m.maskSum q.2.1 x 0 * m.maskSum q.2.1 x 1 + ∑ x, e x 0 * e x 1 +
        (∑ x, ∑ a, m.maskSum q.2.1 x a * ∑ j, f (some (mask x a.rev j)) none +
        ∑ x, ∑ a, m.maskSum q.2.1 x a * ∑ j, ∑ y, f (some (mask x a.rev j)) (some y) * val y) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, Form.eval_apply, Finset.sum_add_distrib, Fin.sum_univ_two, show Fin.rev (0 : Fin 2) = 1 from rfl,
      show Fin.rev (1 : Fin 2) = 0 from rfl]
    ring
  -- The contributions of the gates cancel.
  have squares : ∑ x, e x 0 * e x 1 + ∑ x, val x * m.wireProd q x = ∑ u, val (.inl u) * m.wireProd q (.inl u) +
      ∑ u : V × V, (∑ j, m.itemTable q.1.2 (u, 0, j) (c u.1 * c u.2)) *
        ∑ j, m.itemTable q.1.2 (u, 1, j) (c u.1 * c u.2) := by
    simp only [Fintype.sum_sum_type, item, gate]
    linear_combination Table.add_self (∑ g, val (.inr g) * m.wireProd q (.inr g))
  -- Insert step (2). The claim now follows by a computation in characteristic 2.
  simp only [masked, cross, mul_add (val _), Finset.sum_add_distrib, m.sum_unknown_terms runs, first, f] at eq
  have last : ((m.view val q (κ, E)).2.1 none).1 = m.ν.value none (q.2.1 none) :=
    (congrArg (_ + ·) (map_zero (Form.eval val))).trans (add_zero _)
  have two : (2 : Table X) = 0 := one_add_one_eq_two.symm.trans (Table.add_self 1)
  simp only [table, knownTerms, output, mul_add, add_smul, Finset.sum_add_distrib, last,
    show letter (m.view 0 q (κ, E)) = letter (m.view val q (κ, E)) from rfl]
  linear_combination (norm := (ring_nf; simp only [two, mul_zero, sub_zero, neg_zero])) eq - squares

end Print

end Pke.IndependentFactors.Quad
