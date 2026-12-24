import ThreeXors.IndependentFactors.QuadraticGenerator.ShortTermsInWindows

/-! # The chosen setting is good

Lemma 21.31 (`good`). Every remainder and cross term must lie in the space of Y₀, and every cofactor in the space paired
with its aggregate. Each of their windows is an intersection of a few basic windows from Lemma 21.30. For a remainder
these use different codes, and for a cofactor one label satisfies all their terms. Either way the terms combine into one
of at most 40 literals. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Quad.Frame

open Pke.Keys Finset Classical

variable {Nd J V Jx X : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X]
  {C : Codes} {b : ℕ} (Φ : Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ)

/-- The space of a cofactor is spanned by the windows that are large at its label. -/
private theorem cofactor_eq (t : Letter b) :
    (Φ.setting lam Λ).Ξ (Φ.letterEquiv lam Λ t) = span (Φ.Short σ (some (.inr t, 1))) := by
  simp only [setting, Equiv.symm_apply_apply]

variable {d d' : Cell V (Φ.Cm lam Λ) Jx × Wire V (Φ.Cm lam Λ) Jx} {W : Finset X}

/-- A window that is 10-large inside a window of a known table, in the codes of the opening and the intermediate copy,
is allowed for Y₀ even after multiplying by the value of the wire. -/
private theorem remainder_window_short (owed : Windows.Owed d) (same : boxSigns d'.1 = boxSigns d.1) {be}
    (h : Inside σ (Stock {some .even, some .odd, some .join}) 10 ((Φ.windows lam Λ).debts.win d' be) W) :
    Φ.Short σ none ((Φ.windows lam Λ).tag d.2 ∩ W) :=
  .of_inside ((Φ.inside_tag_inter lam Λ owed same be 0).trans (h.inter_both _)
    (Apart.mono apart_stock inf_le_left le_rfl))

/-- A window that is 4-large inside a window of the known table, at the signs of the box, is 16-large at those signs
even after multiplying by the value of the wire. -/
private theorem cofactor_window_large (owed : Windows.Owed d) {be a}
    (h : Inside σ (Lit.Holds (Φ.sideLabel (boxSigns d.1) a)) 4 ((Φ.windows lam Λ).debts.win d be) W) :
    Inside σ (Lit.Holds (Φ.sideLabel (boxSigns d.1) a)) 16 univ ((Φ.windows lam Λ).tag d.2 ∩ W) :=
  (Φ.inside_tag_inter lam Λ owed rfl be a).holds.trans_holds (h.inter_both _)

/-- (Unknown-remainders) for the remainder of the copy of an unknown term. -/
private theorem norm_rest (owed : Windows.Owed d) :
    Bl ((Φ.windows lam Λ).tag d.2) * (Φ.joining lam Λ).copy.rest d ≤ span (Φ.Short σ none) := by
  refine Bl_mul_le_span ((Φ.joining_good lam Λ default).rest_le d) ?_
  rintro W (⟨d', be, same, h⟩ | h | h)
  · exact Φ.remainder_window_short lam Λ owed same
      (h.mono (sup_le openingPool_le_stock own_code_le) le_rfl subset_rfl subset_rfl)
  · exact .of_inside ((Φ.inside_tag lam Λ d.2).inter h (Apart.mono
      (apart_stock (S' := {some .even, some .odd, some .join})) le_rfl (sup_le openingPool_le_stock own_code_le)))
  · exact .of_inside ((Φ.inside_tag lam Λ d.2).inter h (Apart.mono
      (apart_stock (S' := {some .input, some .gate, some .join})) le_rfl (sup_le own_code_le (own_wire_le _))))

/-- (Unknown-remainders) for the cofactors of the copy of an unknown term. -/
private theorem norm_cof (owed : Windows.Owed d) (l) :
    Bl ((Φ.windows lam Λ).tag d.2) * (Φ.joining lam Λ).copy.cof d l ≤
      span (Φ.Short σ (some (.inr (.inr (.inl l)), 1))) := by
  refine Bl_mul_le_span ((Φ.joining_good lam Λ (boxSigns d.1)).cof_le d l) fun W ⟨same, h⟩ => ?_
  have free {a own} (h : Inside σ (Held own (Φ.sideLabel (boxSigns d.1) a)) 4 univ W) :=
    (Φ.inside_owed_tag lam Λ owed a).holds.inter_holds h.holds
  rcases l with (k | k) | k | k <;> cases same
  · exact .of_holds (free h)
  · exact h.elim fun _ h => .of_holds (Φ.cofactor_window_large lam Λ owed h.holds)
  · exact .of_holds (free h)
  · exact .of_holds (free h)

/-- (Unknown-remainders) for the remainder of the opening. -/
private theorem open_rest (owed : Windows.Owed d) : Bl ((Φ.windows lam Λ).tag d.2) *
    ((Φ.windows lam Λ).debts.space d * (Φ.opening lam Λ).rest d.1 d.2) ≤ span (Φ.Short σ none) := by
  have rest := (Φ.along_good lam Λ default).rest_le (Φ.wireBits (Φ.wordCm lam Λ)) d.1 d.2
  refine Bl_mul_le_span ((Φ.windows lam Λ).debts.space_mul_le d rest
    (p := fun W => ∃ be, Inside σ (openingPool false ⊔ openingPool true) 10 ((Φ.windows lam Λ).debts.win d be) W)
    fun be _ h => ⟨be, h.inter_left _⟩) fun _ ⟨_, h⟩ => ?_
  exact Φ.remainder_window_short lam Λ owed rfl (h.mono openingPool_le_stock le_rfl subset_rfl subset_rfl)

/-- (Unknown-remainders) for the cofactors of the opening. -/
private theorem open_cof (owed : Windows.Owed d) (l) : Bl ((Φ.windows lam Λ).tag d.2) *
    ((Φ.windows lam Λ).debts.space d * (Φ.opening lam Λ).cof d.1 d.2 l) ≤
      span (Φ.Short σ (some (.inr (.inl l), 1))) := by
  have cof := (Φ.along_good lam Λ (boxSigns d.1)).cof_le (Φ.wireBits (Φ.wordCm lam Λ)) d.1 d.2 l
  refine Bl_mul_le_span ((Φ.windows lam Λ).debts.space_mul_le d cof
    (p := fun W => boxSigns d.1 = (l.elim id id).1 ∧ ∃ be, Inside σ
      (Lit.Holds (Φ.sideLabel (boxSigns d.1) (aggregateSide l).rev)) 4 ((Φ.windows lam Λ).debts.win d be) W)
    fun be _ h => ⟨h.1, be, h.2.holds.inter_left _⟩) fun W ⟨same, _, h⟩ => ?_
  rcases l with ⟨k, _⟩ | ⟨k, _⟩ <;> cases same <;> exact .of_holds (Φ.cofactor_window_large lam Λ owed h)

/-- The cross terms between different input wires lie in the space of Y₀. -/
private theorem inputs_cross (u) : (Φ.windows lam Λ).inputs.cross (fun _ => ()) u ≤ span (Φ.Short σ none) :=
  iSup₂_le fun i ne => iSup₂_le fun _ j => iSup_le fun e => Bl_le_span <| .of_inside <|
    Φ.inside_sides lam Λ .input (fun eq => ne ((Sum.inl.inj (Φ.name_injective _ Φ.le_len eq)).trans e)) i.2 j.2

variable (top : Λ.B = b + 1)
include top

/-- (Share-remainders) for the cofactors of the sharing. -/
private theorem share_cof (u) (t : Letters b Unit) :
    (Φ.share lam Λ).cof u (letters _ b _ _ t) ≤ span (Φ.Short σ (some (.inr (.inr (.inr (.inl t))), 1))) := by
  have cover := Φ.share_windows_large lam Λ top (sg := useSign (.inr (.inr (.inr (.inl t)))) 1) (by simp [useSign])
  rcases e : (Φ.share lam Λ).mark (letters _ b _ _ t) with c | κ
  · exact (cover.cof_class u _ c e).trans (Pairs.rightSpace_le _ fun j _ =>
      .of_holds (Φ.inside_side lam Λ (u := .input) (a := 1) (by simp [useSign]) _ _).holds)
  · exact (cover.cof u _ κ e).trans (span_mono fun W h => .of_holds h.holds)

/-- (Share-remainders) for the remainder of the copy of a share. -/
private theorem copy_rest (o) : (Φ.sides lam Λ).copy.rest o ≤ span (Φ.Short σ none) := by
  have cover := Φ.share_windows_large lam Λ top (sg := fun _ => true) rfl
  have cross {j j'} (ne : j ≠ j') (e : (Φ.sides lam Λ).cls j = (Φ.sides lam Λ).cls j') :
      Φ.Short σ none ((Φ.share lam Λ).win j' 0 ∩ (Φ.share lam Λ).win j 1) :=
    .of_inside (cover.cross j j' ne (congrArg (·.1.1) e) (congrArg (·.2.1) e))
  have name := Φ.name_injective (Φ.wordNode lam Λ) Φ.le_len
  refine (Φ.sides lam Λ).rest_le (Φ.tree_is_node_based lam Λ)
    ⟨fun _ _ _ _ e e' => ⟨e, name e'⟩, fun _ _ _ _ e e' => ⟨e, name e'⟩⟩ (Code.short_target ..) ?_ ?_ ?_ ?_
  · rintro i j ne e ⟨⟩
    exact cross ne.symm e.symm
  · rintro i j ne e ⟨⟩
    exact cross ne e
  · rintro i W - h
    exact .of_inside (h.inter (cover.win_zero i)
      (Apart.mono (apart_stock (S := {some .item})) own_code_le inf_le_left))
  · rintro j W - h
    exact .of_inside (h.inter (cover.win_one j) (Apart.mono (apart_stock (S := {some .item})) own_code_le inf_le_left))

/-- (Share-remainders) for the cofactors of the copy of a share. -/
private theorem copy_cof (o l) :
    (Φ.sides lam Λ).copy.cof o l ≤ span (Φ.Short σ (some (.inr (.inr (.inr (.inr l))), 1))) := by
  have cover := Φ.share_windows_large lam Λ top (sg := fun _ => true) rfl
  rcases l with c | c
  · exact (Φ.sides lam Λ).cof_inl_le c fun j _ _ => .of_holds (cover.win_one j).holds
  · refine (Φ.sides lam Λ).cof_inr_le c ?_
    rintro j ⟨⟩ rfl
    exact .of_holds (cover.win_zero _).holds

/-- **Lemma 21.31.** The setting of Construction 21.28 is good. -/
theorem good : (Φ.setting lam Λ).Good where
  cell _ := rfl
  -- (New-windows) holds because each copy is cut like the table into which it is merged.
  wire d j a _ := (Φ.joining lam Λ).pairWin_subset_out d subset_rfl j a
  item o j a := (Φ.sides lam Λ).pairWin_subset_out subset_rfl j a
  -- (Sector-cross) holds because different wires have different names.
  cross_item _ _ j j' ne :=
    Bl_le_span (.of_inside (Φ.inside_sides lam Λ .item ((Φ.name_injective _ Φ.le_len).ne ne) j j'))
  cross_gate g g' j j' ne _ := Bl_le_span <| .of_inside <| ((Φ.inside_tag lam Λ (.inr g)).inter
    (Φ.inside_sides lam Λ .gate (fun e => ne (Sum.inr.inj (Φ.name_injective _ Φ.le_len e))) j j') apart_stock).mono
      le_rfl le_rfl subset_rfl (inter_assoc ..).ge
  -- (Unknown-remainders).
  norm_cross x := Bl_mul_le_span ((Φ.joining_good lam Λ default).cross_le _ _ ((code C b (wireUse x)).short_target σ)
    (fun _ h => (Windows.owedWire_eq_some.1 h).2 ▸ rfl) (Φ.name_injective _ Φ.le_len).injOn) fun _ h =>
      .of_inside ((Φ.inside_tag lam Λ x).inter h
        (Apart.mono (apart_stock (S' := {some .input, some .gate})) le_rfl (own_wire_le x)))
  norm_rest _ := Φ.norm_rest lam Λ
  norm_cof _ l owed := (Φ.norm_cof lam Λ owed l).trans (Φ.cofactor_eq lam Λ (.inr (.inl l))).ge
  open_rest _ := Φ.open_rest lam Λ
  open_cof _ l owed := (Φ.open_cof lam Λ owed l).trans (Φ.cofactor_eq lam Λ (.inl l)).ge
  -- (Share-remainders).
  share_rest u := ((Φ.share_windows_large lam Λ top (sg := fun _ => true) rfl).rest u).trans
    (sup_le (Φ.inputs_cross lam Λ u) (span_mono fun _ h => .of_inside h))
  share_cof u l := by
    obtain ⟨t, rfl⟩ := (letters (Φ.fall lam Λ) b (Φ.inputNames lam Λ) fun _ => ()).surjective l
    exact (Φ.share_cof lam Λ top u t).trans (Φ.cofactor_eq lam Λ (.inr (.inr (.inl t)))).ge
  copy_cross t :=
    ((Φ.sides lam Λ).cross_le _ t (Φ.tree_is_node_based lam Λ) ((code C b .item).short_target σ) (fun _ _ => rfl)
      (Φ.name_injective _ (Φ.width_le_len lam Λ)).injOn).trans (span_mono fun _ h => .of_inside h)
  copy_rest := Φ.copy_rest lam Λ top
  copy_cof o l := (Φ.copy_cof lam Λ top o l).trans (Φ.cofactor_eq lam Λ (.inr (.inr (.inr l)))).ge

end Pke.IndependentFactors.Quad.Frame
