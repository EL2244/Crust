import LpnToLwe.Garbling.Construction

/-!
# Garbling a checked circuit

We write out the forms of a checked circuit, apply Construction 8.5, and collect what the later proofs use of the
result.
-/

noncomputable section
namespace LpnToLwe
open Complexity Matrix Finset

variable {Q : ℕ} {ι Y In O : Type} [Fintype In] [Fintype O]

/-- A garbled circuit with the input wires `wire` and the outputs `out`. Any vectors `P o` can be attached to the
outputs. The columns of the input wires are kept apart, because it is up to the user to hide them. -/
structure Garbling (Q : ℕ) [NeZero Q] (ι : Type) [Fintype ι] (S : ℕ) (ε : ℝ) (pub : Set (Y → F2))
    (wire : In → Y → Prop) (out : O → Y → ZMod Q) where
  (Col Coins : Type)
  [fintype : Fintype Col]
  coins : Law Coins
  inputColumn : Coins → Y → (O → ι → ZMod Q) → In → ι → ZMod Q
  matrix : Coins → Y → (O → ι → ZMod Q) → Matrix ι Col (ZMod Q)
  secret : Coins → Y → Col → ZMod Q
  error : Coins → Y → ι → ZMod Q
  /-- The record of the computation on `y` solves the system. Only the attached vectors are left. -/
  solves : ∀ ω y P,
    ∑ ν, (𝟙[wire ν y] : ZMod Q) • inputColumn ω y P ν + matrix ω y P *ᵥ secret ω y + error ω y = ∑ o, out o y • P o
  /-- The columns depend on the input only through its public bits. -/
  isPublic : ∀ ω P, (fun y => (inputColumn ω y P, matrix ω y P)) ∈ affineIn pub _
  affine : ∀ ω y, Affine fun P => (inputColumn ω y P, matrix ω y P)
  /-- **Lemma 8.6.** The matrix is pseudorandom, even given the solution and the error. -/
  hides : ∀ y P, RandomGiven S ε (coins.map fun ω => ((secret ω y, error ω y), matrix ω y P))

attribute [instance] Garbling.fintype

variable {pub : Set (Y → F2)} {wire : In → Y → Prop} {gs : List (Gate Y)}

/-- A form in the wires before the gate `t` has explicit coefficients. -/
theorem exists_coefficients {t : ℕ} {u : Y → ZMod Q}
    (hu : u ∈ withPublic pub (extend (forms (ZMod Q) (Set.range wire)) (gs.take t))) :
    ∃ a ∈ affineIn pub (In ⊕ Fin gs.length → ZMod Q),
      ∀ y, a y ⬝ᵥ record Q wire gs.get y = u y ∧ ∀ v : Fin gs.length, t ≤ v → a y (.inr v) = 0 := by
  classical
  let Explicit : Submodule (ZMod Q) (Y → ZMod Q) :=
    { carrier := {u | ∃ a ∈ affineIn pub (In ⊕ Fin gs.length → ZMod Q),
        ∀ y, a y ⬝ᵥ record Q wire gs.get y = u y ∧ ∀ v : Fin gs.length, t ≤ v → a y (.inr v) = 0}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => ⟨a + b, add_mem ha hb, fun y => by
        simp +contextual [add_dotProduct, (h y).1, (h' y).1, (h y).2, (h' y).2]⟩
      smul_mem' := fun c _ ⟨a, ha, h⟩ => ⟨fun y => c • a y, affineIn.map ha (Affine.id.smul c), fun y => by
        simp +contextual [smul_dotProduct, (h y).1, (h y).2]⟩ }
  refine (Submodule.span_le (p := Explicit)).2 ?_ hu
  rintro _ ⟨a, ha, v, hv, rfl⟩
  have single (c : In ⊕ Fin gs.length) (hc : ∀ v : Fin gs.length, t ≤ v → .inr v ≠ c) :
      (fun y => a y * record Q wire gs.get y c) ∈ Explicit :=
    ⟨fun y => Pi.single c (a y), affineIn.map ha (.of_hom (AddMonoidHom.single (fun _ => ZMod Q) c)),
      fun y => ⟨single_dotProduct _ _ _, fun v hv => Pi.single_eq_of_ne (hc v hv) _⟩⟩
  refine (extend_le (V' := Explicit.comap (LinearMap.mulLeft _ a))).2 ⟨forms_le.2 ?_, fun g hg => ?_⟩ hv
  · rintro _ ⟨ν, rfl⟩
    exact single (.inl ν) (by simp)
  · obtain ⟨w, hw, rfl⟩ := List.mem_take_iff_getElem.1 hg
    exact single (.inr ⟨w, by omega⟩) fun v hv h => by cases h; simp only at hv; omega

variable [NeZero Q] [Fintype ι] {S : ℕ}

open Classical in
/-- The garbling of a circuit whose forms have been written out. -/
theorem garble_forms {W : Type} [Fintype W] [LinearOrder W] {gate : W → Gate Y} {I : W → SharedInstance Q ι}
    {out : O → Y → ZMod Q} {ε : W → ℝ} {γ : W → ℕ∞} {j : W → ℕ} (secure : ∀ w, (I w).Secure (j w) S (ε w))
    (order : ∀ w y, #((gate w).fails y) ≤ j w)
    (light : ∀ w F, #F ≤ j w → ∀ p ∈ (I w).law.support, weight (∑ i ∈ F, (p.2 i).1) ≤ γ w)
    (checks : ∀ w i, ∃ u ∈ affineIn pub (In ⊕ W → ZMod Q), ∀ y, (∀ v, w ≤ v → u y (.inr v) = 0) ∧
      u y ⬝ᵥ record Q wire gate y = 𝟙[(gate w).wire y] + 𝟙[i ∈ (I w).paired ((gate w).fails y)])
    (outputs : ∀ o, ∃ a ∈ affineIn pub (In ⊕ W → ZMod Q), ∀ y, a y ⬝ᵥ record Q wire gate y = out o y) :
    ∃ G : Garbling Q ι S (∑ w, ε w) pub wire out, Fintype.card G.Col = ∑ w, (1 + Fintype.card (I w).Col) ∧
      (∀ y, G.coins.map (G.error · y) = ∑ w, (I w).error ((I w).paired ((gate w).fails y))) ∧
      ∀ y, ∀ ω ∈ G.coins.support, weight (G.secret ω y) ≤ ∑ w, if (gate w).Active y then 1 + γ w else 0 := by
  choose u u_public earlier value using checks
  choose read read_public reads using outputs
  let column (ω : ∀ w, (I w).Sample) (y) := Garbled.column ω (fun w i => u w i y) (read · y)
  have split (ω : ∀ w, (I w).Sample) : Affine fun col : In ⊕ W → ι → ZMod Q =>
      (fun ν => col (.inl ν), Garbled.arrange fun w => ((ω w).1, col (.inr w))) :=
    .prodMk (fun _ _ _ => rfl) (Garbled.arrange_affine.comp (.pi fun _ => .prodMk (.const _) fun _ _ _ => rfl))
  have isPublic (ω P) := affineIn.map (affineIn.prodMk (affineIn.pi (g := fun y w i => u w i y) fun w =>
    affineIn.pi (u_public w)) (affineIn.pi (g := fun y o => read o y) read_public))
      ((split ω).comp (Garbled.column_affine ω P))
  refine ⟨{
    Col := W ⊕ Σ w, (I w).Col, Coins := ∀ w, (I w).Sample, coins := Law.pi fun w => (I w).law
    inputColumn := fun ω y P ν => column ω y P (.inl ν)
    matrix := fun ω y P => Garbled.arrange fun w => ((ω w).1, column ω y P (.inr w))
    secret := Garbled.secret gate
    error := Garbled.error gate
    solves := fun ω y P => (Garbled.solves ω (read · y) P (value · · y)).trans (by simp only [reads])
    isPublic
    affine := fun ω y => (split ω).comp (f := column ω y) <|
      .pi fun c => .sub (.sum _ fun o => .smul _ fun _ _ _ => rfl) (.const _)
    hides := fun y P => Garbled.hides secure (order · y) (earlier · · y) (read · y) P },
    by simp [sum_add_distrib],
    fun y => pi_map_sum (fun w => (I w).law) (fun w p => ∑ i ∈ (I w).paired ((gate w).fails y), (p.2 i).2) univ,
    fun y ω hω => Garbled.weight_le fun w =>
      light w _ (((I w).card_paired_le _).trans (order w y)) _ (Law.mem_support_pi.1 hω w)⟩

open Classical in
/-- **Construction 8.5.** Garble each gate `g` with an independent sample of a shared instance `I g` that fits it.
A gate takes one column besides those of its instance, the error is the sum of the errors of the shares whose checks
fail, and only the active gates add to the weight of the solution. -/
theorem garble (circuit : IsCircuit pub (forms (ZMod Q) (Set.range wire)) gs) {out : O → Y → ZMod Q}
    (hout : ∀ o, out o ∈ extend (forms (ZMod Q) (Set.range wire)) gs) (I : Gate Y → SharedInstance Q ι)
    (ε : Gate Y → ℝ) (γ : Gate Y → ℕ∞)
    (fits : ∀ g ∈ gs, ∃ j, g.Fits (Fintype.card (I g).Share) j ∧ (I g).Secure j S (ε g) ∧
      ∀ F, #F ≤ j → ∀ p ∈ (I g).law.support, weight (∑ i ∈ F, (p.2 i).1) ≤ γ g) :
    ∃ G : Garbling Q ι S (gs.map ε).sum pub wire out,
      Fintype.card G.Col = (gs.map fun g => 1 + Fintype.card (I g).Col).sum ∧
      (∀ y, G.coins.map (G.error · y) = (gs.map fun g => (I g).error ((I g).paired (g.fails y))).sum) ∧
      ∀ y, ∀ ω ∈ G.coins.support,
        weight (G.secret ω y) ≤ (gs.map fun g => if g.Active y then 1 + γ g else 0).sum := by
  have index {M : Type} [AddCommMonoid M] (f : Gate Y → M) : (gs.map f).sum = ∑ w, f (gs.get w) :=
    (Fin.sum_univ_fun_getElem gs f).symm
  choose j fit secure light using fun w => fits _ (gs.get_mem w)
  have checked (w : Fin gs.length) :
      (gs.get w).IsChecked (withPublic pub (extend (forms (ZMod Q) (Set.range wire)) (gs.take w))) := by
    rw [← List.take_append_drop w gs, isCircuit_append, List.drop_eq_getElem_cons w.2] at circuit
    exact circuit.2.1
  rw [index ε]
  simp only [index]
  refine garble_forms secure (fun w => (fit w).2) light (fun w i => ?_) fun o => ?_
  · obtain ⟨u, isPublic, hu⟩ := exists_coefficients (checked w _ ((Fintype.equivFin _ i).2.trans_le (fit w).1))
    exact ⟨u, isPublic, fun y => ⟨(hu y).2, (hu y).1.trans (by
      simp only [SharedInstance.paired, mem_filter, mem_univ, true_and])⟩⟩
  · obtain ⟨a, isPublic, ha⟩ := exists_coefficients (pub := pub) (wire := wire) (gs := gs) (t := gs.length) (u := out o)
      (le_withPublic (by rw [List.take_length]; exact hout o))
    exact ⟨a, isPublic, fun y => (ha y).1⟩

end LpnToLwe
