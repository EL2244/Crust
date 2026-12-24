import ThreeXors.PublicKeys.PathHiding.NodeProgramAndEncoding

/-! # The unused labels are secret

The step that `SwitchingOneGate` and `ExtendingContexts` share. We hardwire the outputs of a node program at one group,
and puncture the node's key there. The labels at this group are then as good as uniform. Only those that the public
input selects are revealed, so the pads of the others can be replaced by uniform strings (`Context.puncture`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path.Pass

/-! ## The pads of unused labels -/

section Plant
variable {C K P : Type} [Finite K] [Nonempty K] [Finite P] [Nonempty P]

/-- Of each pair of uniform keys, reveal the one that `y` selects. The pads of the other keys are still
indistinguishable from uniform. -/
theorem indist_unused_pads [Fintype C] [Bits K] [Bits P] {s : ℕ} {ε : ℝ} {pad : K → F2 → P} (h : Pseudorandom s ε pad)
    (y : C → F2) :
    (law fun l : C → F2 → K => (fun c => l c (y c), fun b c v => pad (l c v) b)) ≈[s, Fintype.card C * ε]
      law fun q : (C → K) × (F2 → C → F2 → P) => (q.1, fun b => plant₂ (fun c => pad (q.1 c) b) y (q.2 b)) := by
  let view (l : C → K) (Y : C → F2 → P) := (l, fun b => plant₂ (fun c => pad (l c) b) y fun c _ => Y c b)
  have real : (law fun l : C → F2 → K => (fun c => l c (y c), fun b c v => pad (l c v) b)) =
      law fun p : (C → K) × (C → K) => view p.1 fun c => pad (p.2 c) := by
    rw [← law_comp (law_plant₂_pair y)]
    refine law_congr fun p => Prod.ext (by simp [view, plant₂]) (funext₃ fun b c v => ?_)
    by_cases e : v = y c <;> simp [view, plant₂, e]
  have ideal : (law fun q : (C → K) × (F2 → C → F2 → P) =>
      (q.1, fun b => plant₂ (fun c => pad (q.1 c) b) y (q.2 b))) =
      law fun p : (C → K) × (C → F2 → P) => view p.1 p.2 := by
    rw [← law_comp_snd (fun _ => law_idle y) fun p => view p.1 p.2]
    exact law_congr fun q => Prod.ext rfl (funext fun b => (plant₂_idle ..).symm)
  rw [real, ideal]
  exact Indist.law_prod fun l => Indist.map_proj (Pseudorandom.pi fun _ => h) (f := view l) (by fun_prop)

end Plant

namespace System

variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  {S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ} {s s₀ t T i : ℕ} {ε η : ℝ}

/-! ## Sizes -/

section Sizes
variable [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text]

theorem Small.one_le (small : S.Small T) : 1 ≤ T := le_trans (Nat.le_add_left ..) small.lens

/-- A group has at most `T` cells. -/
theorem Small.card_cell (small : S.Small T) : Fintype.card (Cell Om Pc) ≤ T := by
  have := small.lens
  rw [card_idx]
  omega

/-- An output of the node program has a small circuit, as a function of the pads. -/
theorem Small.entry [Zero St] [Zero Out] [Zero KX] [Zero Pc] [Zero R] (small : S.Small T)
    (j : V u) (χ : Record n u w St KX) (g : Group u w) : HasCirc (S.entry j χ g) (2 * T ^ 2) := by
  unfold Parts.entry
  split_ifs
  · refine IsProj.comp_circ (g := fun r => ((0 : Cell Om Pc → F2 → V n), r, (0 : Out))) (by fun_prop) ?_
    refine ((small.garble _).comp_proj (f := fun P : Cell Om Pc → F2 → V n × Pd => (_, fun c v => (P c v).2))
      (by fun_prop)).mono ?_
    nlinarith [small.one_le]
  · refine IsProj.comp_circ (g := fun l => (l, (0 : R), (0 : Out))) (by fun_prop) ?_
    refine (IsShift.hasCirc (by fun_prop)).mono ?_
    have : n ≤ T := by have := small.lens; omega
    simp only [len_fun, len_F2, Fintype.card_fin, ZMod.card]
    nlinarith [Nat.mul_le_mul small.card_cell this]

/-- The pads of all labels of a group have a small circuit. -/
theorem Small.pads (small : S.Small T) :
    HasCirc (fun (l : Cell Om Pc → F2 → V n) b c v => S.pad (l c v) b) (2 * T ^ 2) := by
  have := HasCirc.pi_const fun c => HasCirc.pi_const fun v =>
    small.pad.comp_proj (f := fun l : Cell Om Pc → F2 → V n => l c v) (by fun_prop)
  refine (IsProj.comp_circ (g := fun (P : Cell Om Pc → F2 → F2 → V n × Pd) b c v => P c v b) (by fun_prop) this).mono ?_
  rw [ZMod.card]
  nlinarith [Nat.mul_le_mul_right T small.card_cell]

end Sizes

/-! ## Puncturing the key -/

variable [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]

/-- Once the outputs at `g` are hardwired, puncturing the key at `g` does not change the truth table. Nor does any
change to the records that matters only at `g`. -/
theorem program_punc (k : V n) (j : V u) {χ χ' : F2 → Record n u w St KX} {g : Group u w}
    (agree : ∀ b g' P, g' ≠ g → S.entry j (χ b) g' P = S.entry j (χ' b) g' P) :
    S.program (body (S.whole k) j χ, 0) = S.program (body (S.punc g k) j χ',
      1, g, fun b => S.entry j (χ b) g fun c v => S.pad (S.lab (S.leaf k g) c v) b) := by
  funext x
  by_cases h : x.2 = g
  · simp [Parts.program, body, S.value_whole, h]
  · simp [Parts.program, body, S.value_whole, h, S.value_punc g k _ h, agree _ _ _ h]

variable [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Pd]
  [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]
  {Φ : V n → Text × (Group u w → Pc) → Law (View n u w Om Pc Text)}

local instance {α : Type} [Bits α] : @Trans (Law α) (Law α) (Law α) (Indist s η) (Indist s ε) (Indist s (η + ε)) :=
  ⟨Indist.trans⟩

/-- **Puncturing.** Let `β` be the public input at a group `g` of level at least `i`. In the outputs of the node program
at `g`, the pads of the labels that `β` does not select may be taken uniform. The map `Θ` computes the encoding from
these outputs, and from any records `χ'` that act like the true records `χ` at all other groups. -/
theorem Context.puncture (ctx : S.Context Φ i t s η) (secure : S.Secure s₀ ε) (small : S.Small T)
    (le : s + t + 10 * T ^ 3 ≤ s₀) {g : Group u w} (level : i ≤ num g.1) (β : Cell Om Pc → F2) :
    ∃ Θ : V n × (Cell Om Pc → V n) → (V u × (F2 → Record n u w St KX)) × (F2 → Entry n (Cell Om Pc) R Out) ×
      (Group u w → Pc) → Law (View n u w Om Pc Text), (∀ q, Keeps (Θ q) (t + T)) ∧
      ∀ j χ χ' e, S.cells e g = β → (∀ b g' P, g' ≠ g → S.entry j (χ b) g' P = S.entry j (χ' b) g' P) →
        ((unif (V n × Rho)).bind fun r => Φ r.1 (S.obf (body (S.whole r.1) j χ, 0) r.2, e)) ≈[s, η + (T + 3) * ε]
          (unif ((V n × (Cell Om Pc → V n)) × (F2 → Cell Om Pc → F2 → V n × Pd))).bind fun q =>
            Θ q.1 ((j, χ'), fun b => S.entry j (χ b) g (plant₂ (fun c => S.pad (q.1.2 c) b) β (q.2 b)), e) := by
  obtain ⟨Ψ, keepsΨ, hide⟩ := ctx.hide g level β
  -- The encoding as a function of a punctured key, the revealed labels, the depth and the records, the outputs at `g`,
  -- and the public string.
  let Θ (z : (KX × (Cell Om Pc → V n)) × (V u × (F2 → Record n u w St KX)) × (F2 → Entry n (Cell Om Pc) R Out) ×
      (Group u w → Pc)) : Law (View n u w Om Pc Text) :=
    (unif Rho).bind fun ρ => Ψ (z.1, S.obf (body z.1.1 z.2.1.1 z.2.1.2, 1, g, z.2.2.1) ρ, z.2.2.2)
  have keepsΘ : Keeps Θ (t + T) := Keeps.mix _ fun ρ => keepsΨ.comp <| .mono (t := T)
    (.prodMk (s := 0) (IsProj.hasCirc (by fun_prop)) <| .prodMk (t := 0)
      ((small.obf ρ).comp_proj (by unfold body; fun_prop)) (IsProj.hasCirc (by fun_prop))) (by omega)
  refine ⟨fun q x => Θ ((S.punc g q.1, q.2), x), fun q => keepsΘ.comp (t' := 0) (IsProj.hasCirc (by fun_prop)),
    fun j χ χ' e cells agree => ?_⟩
  -- The same as a function of the pads at `g`, of all labels at `g`, and of the key's value at `g`. A reduction can
  -- compute each of these.
  let byPads (z : KX × (Cell Om Pc → V n) × (F2 → Cell Om Pc → F2 → V n × Pd)) :=
    Θ ((z.1, z.2.1), (j, χ'), fun b => S.entry j (χ b) g (z.2.2 b), e)
  let byLabels (z : KX × (Cell Om Pc → F2 → V n)) :=
    byPads (z.1, fun c => z.2 c (β c), fun b c v => S.pad (z.2 c v) b)
  let byLeaf (z : KX × V n) := byLabels (z.1, S.lab z.2)
  have keepsPads : Keeps byPads (t + T + 2 * (2 * T ^ 2)) := keepsΘ.comp <| .mono
    (.prodMk (s := 0) (IsProj.hasCirc (by fun_prop)) <| .prodMk (s := 0) (IsProj.const _).hasCirc <| .prodMk (t := 0)
      (.pi_const fun b => (small.entry j (χ b) g).comp_proj (by fun_prop)) (IsProj.const _).hasCirc) (by simp)
  have keepsLabels : Keeps byLabels (t + T + 2 * (2 * T ^ 2) + 2 * T ^ 2) := keepsPads.comp <| .mono
    (.prodMk (s := 0) IsProj.id.fst.hasCirc <| .prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (small.pads.comp_proj IsProj.id.snd)) (by omega)
  have keepsLeaf : Keeps byLeaf (t + T + 2 * (2 * T ^ 2) + 2 * T ^ 2 + T) := keepsLabels.comp <| .mono
    (.prodMk (s := 0) IsProj.id.fst.hasCirc (small.lab.comp_proj IsProj.id.snd)) (by omega)
  have size : s + (t + T + 2 * (2 * T ^ 2) + 2 * T ^ 2 + T) ≤ s₀ := by
    have : T ≤ T ^ 3 := Nat.le_self_pow three_ne_zero T
    have : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right small.one_le (by omega)
    omega
  -- Five steps: the context sees only the punctured key and the revealed labels; the outputs at `g` are hardwired and
  -- the key is punctured; its value at `g` becomes uniform; so do the labels; and so do the pads of the unused labels.
  have chain := calc
    ((unif (V n × Rho)).bind fun r => Φ r.1 (S.obf (body (S.whole r.1) j χ, 0) r.2, e))
      ≈[s, η] (unif (V n × Rho)).bind fun r =>
        Ψ ((S.punc g r.1, S.labels r.1 g β), S.obf (body (S.whole r.1) j χ, 0) r.2, e) :=
        Indist.bind _ fun r => hide _ _ cells
    _ ≈[s, ε] (unif (V n)).bind fun k => byLeaf (S.punc g k, S.leaf k g) := by
        rw [unif_prod, Law.bind_bind]
        refine Indist.bind _ fun k => ?_
        have := (secure.obf _ _ (program_punc k j agree)).keeps (F := fun x => Ψ ((S.punc g k, S.labels k g β), x, e))
          (keepsΨ.comp (t' := 0) (IsProj.hasCirc (by fun_prop))) (s' := s) (by omega)
        rw [Law.map_bind]
        rwa [law_bind, law_bind] at this
    _ ≈[s, ε] (unif (V n × V n)).bind fun p => byLeaf (S.punc g p.1, p.2) := by
        have := (secure.punc g).keeps keepsLeaf size
        rwa [law_bind, law_bind] at this
    _ ≈[s, ε] (unif (V n)).bind fun k => (unif _).bind fun l => byLabels (S.punc g k, l) := by
        rw [unif_prod, Law.bind_bind]
        refine Indist.bind _ fun k => ?_
        rw [Law.map_bind]
        exact secure.lab.keeps (F := fun l => byLabels (S.punc g k, l))
          (keepsLabels.comp (t' := 0) (IsProj.hasCirc (by fun_prop))) (by omega)
    _ ≈[s, Fintype.card (Cell Om Pc) * ε] (unif (V n)).bind fun k =>
        (unif ((Cell Om Pc → V n) × (F2 → Cell Om Pc → F2 → V n × Pd))).bind fun q =>
          byPads (S.punc g k, q.1, fun b => plant₂ (fun c => S.pad (q.1 c) b) β (q.2 b)) := by
        refine Indist.bind _ fun k => ?_
        have := (indist_unused_pads secure.pad β).keeps (F := fun z => byPads (S.punc g k, z))
          (keepsPads.comp (t' := 0) (IsProj.hasCirc (by fun_prop))) (s' := s) (by omega)
        rwa [law_bind, law_bind] at this
  have cell : (Fintype.card (Cell Om Pc) : ℝ) * ε ≤ T * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 small.card_cell) secure.lab.nonneg
  simp only [unif_prod, Law.bind_bind, Law.map_bind] at chain ⊢
  exact chain.mono le_rfl (by linarith)

end System

end Pke.Path.Pass
