import ThreeXors.IndependentFactors.QuadraticGenerator.SettingAndInclusions
import ThreeXors.IndependentFactors.ShallowCircuit.AffineFormsInWires

/-! # Programs whose gates are indexed by items

The windows of the generator are chosen before the program, so the gates must have indices that are known in advance.
Here a gate is a pair of an item and a number, as in Definition 16.17. A gate system in the sense of `Carries` is
brought into this form by renaming its gates and giving the unused gates zero forms (`carried_of_carriesAll`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

/-- An injective renaming of the wires extends the coefficients by zero. -/
theorem Pke.Keys.Form.lift_eq_extend {X W W' : Type} [Fintype W] {ι : W → W'} (h : Function.Injective ι)
    (f : Form X W) : lift ι f = Function.extend (Option.map ι) f 0 := by
  funext u
  by_cases hu : ∃ u', Option.map ι u' = u
  · obtain ⟨u, rfl⟩ := hu
    rw [lift_apply h, (Option.map_injective h).extend_apply]
  · obtain _ | u := u
    · exact absurd ⟨none, rfl⟩ hu
    · rw [Function.extend_apply' _ _ _ hu, lift_apply_of_notMem _ fun ⟨v, e⟩ => hu ⟨some v, congrArg some e⟩]
      rfl

namespace Pke.IndependentFactors.Quad

open Pke.Keys

/-- A program: a left and a right form for each gate, and an output form for each item. -/
abbrev Coef (X V Cm Jx : Type) : Type :=
  (Gate V Cm Jx → Fin 2 → Form X (Wire V Cm Jx)) × (Item V Cm → Form X (Wire V Cm Jx))

/-- The input of the reduction: a program, and four selection tables for each item. -/
abbrev Input (X V Cm Jx : Type) : Type := Coef X V Cm Jx × (Item V Cm → F2 × F2 → Table X)

variable {X V Cm Jx : Type} [Fintype X] [Fintype V] [Fintype Cm] [Fintype Jx]

/-- The program `κ` is well formed (Definition 16.17), and at the hidden bits `c` its wires have the values `val` and
its items the outputs `out`. A gate multiplies a form in earlier gates of its item by a form in the input wires that has
constant coefficients. The conclusions of Lemma 16.18 on wires and outputs are included. -/
structure Runs (win : Item V Cm → Finset X) (rank : Gate V Cm Jx → ℕ) (κ : Coef X V Cm Jx) (c : V → F2)
    (val : Wire V Cm Jx → Table X) (out : Item V Cm → Table X) : Prop where
  -- The left form of a gate has coefficients blind to its window, and reads only earlier gates of its item.
  left_mem : ∀ g u, κ.1 g 0 u ∈ Bl (win g.1)
  left_input : ∀ g p, κ.1 g 0 (some (.inl p)) = 0
  left_gate : ∀ g g', κ.1 g 0 (some (.inr g')) ≠ 0 → g'.1 = g.1 ∧ rank g' < rank g
  -- The right form of a gate has constant coefficients, and reads only input wires.
  right_mem : ∀ g u, κ.1 g 1 u ∈ Bl Finset.univ
  right_gate : ∀ g g', κ.1 g 1 (some (.inr g')) = 0
  -- The output form of an item has coefficients blind to its window, and reads no gates of other items.
  last_mem : ∀ i u, κ.2 i u ∈ Bl (win i)
  last_gate : ∀ i g, κ.2 i (some (.inr g)) ≠ 0 → g.1 = i
  -- The values of the wires and the outputs.
  input : ∀ p, val (.inl p) = fun _ => c p.1 * c p.2
  gate : ∀ g, val (.inr g) = Form.eval val (κ.1 g 0) * Form.eval val (κ.1 g 1)
  gate_mem : ∀ g, val (.inr g) ∈ Bl (win g.1)
  out_eq : ∀ i, out i = Form.eval val (κ.2 i)
  out_mem : ∀ i, out i ∈ Bl (win i)

/-- Definition 16.19, as far as this reduction needs it. A small circuit maps an instance of the hint problem to what
looks like a well-formed program, with its outputs as the active tables and with uniform inactive tables. -/
def Carried {R P : Type} [Bits R] [Bits P] [Finite P] [Nonempty P] (φ : R × (V → F2) → V → P)
    (win : Item V Cm → Finset X) (rank : Gate V Cm Jx → ℕ) (size s : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (make : Ω → R × (V → F2 → P) → Input X V Cm Jx),
    (∀ ω, HasCirc (make ω) size) ∧
    ∀ ρ c, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (κ : Ξ → Coef X V Cm Jx) (val : Ξ → Wire V Cm Jx → Table X)
      (live : Ξ → Item V Cm → Table X), (∀ ξ, Runs win rank (κ ξ) c (val ξ) (live ξ)) ∧
      (law fun p : Ω × (V → F2 → P) => make p.1 (ρ, plant₂ (φ (ρ, c)) c p.2)) ≈[s, ε]
        law fun p : Ξ × (∀ i, F2 × F2 → Bl (win i)) => (κ p.1, plantPair (·.1) c (live p.1) fun i b => p.2 i b)

section Rename
variable {w : Wiring (Item V Cm)} {name : w.Gate → Gate V Cm Jx}

/-- The program with its gates renamed. The gates that are not used get zero forms. -/
private noncomputable def rename (name : w.Gate → Gate V Cm Jx) (κ : w.Coef X V) : Coef X V Cm Jx :=
  (Function.extend name (fun γ a => Form.lift (Sum.map id name) (κ.1 γ a)) 0,
    fun i => Form.lift (Sum.map id name) (κ.2 i))

variable (inj : Function.Injective name)
include inj

/-- Renaming only moves coefficients, so it takes no gates. -/
private theorem isProj_rename : IsProj (rename (X := X) name) := by
  unfold rename
  simp only [Form.lift_eq_extend (Function.injective_id.sumMap inj)]
  fun_prop

/-- A renamed program is well formed and has the same outputs, if every gate keeps its item. -/
private theorem runs_rename (item : ∀ γ, w.item γ = some (name γ).1) {win : Item V Cm → Finset X} {κ : w.Coef X V}
    {c : V → F2} {val : w.Wire V → Table X} {out : Item V Cm → Table X} (h : Wiring.Runs win κ c val out) :
    Runs win (Function.extend name w.rank 0) (rename name κ) c (Function.extend (Sum.map id name) val 0) out := by
  have inj' : Function.Injective (Sum.map id name : w.Wire V → Wire V Cm Jx) := Function.injective_id.sumMap inj
  -- Renaming keeps the coefficients of a form, the item and ranks of the gates it reads, and its value.
  have old (f : w.Form X V) (u) : Form.lift (Sum.map id name) f (some (Sum.map id name u)) = f (some u) :=
    Form.lift_apply inj' f (some u)
  have mem {f : w.Form X V} {i r} (hf : f.On win i r) (u) :
      Form.lift (Sum.map id name) f u ∈ Bl (i.elim Finset.univ win) := by
    classical
    rw [Form.lift_eq_extend inj', Function.extend_def]
    split_ifs
    exacts [hf.mem _, zero_mem _]
  have gate {f : w.Form X V} {i r} (hf : f.On win i r) (g) (ne : Form.lift (Sum.map id name) f (some (.inr g)) ≠ 0) :
      some g.1 = i ∧ (Function.extend name w.rank 0 g : ℕ) < r := by
    obtain ⟨p | γ, e⟩ := not_imp_comm.1 (Form.lift_apply_of_notMem f) ne <;> cases e
    rw [inj.extend_apply, ← item]
    exact hf.gate γ (old f (.inr γ) ▸ ne)
  have eval (f : w.Form X V) :
      Form.eval (Function.extend (Sum.map id name) val 0) (Form.lift (Sum.map id name) f) = f.eval val := by
    rw [Form.eval_lift, Function.extend_comp inj', Wiring.Form.eval_eq]
  -- A gate is either a renamed gate, or unused with rank, forms and value zero.
  have all {Q : Gate V Cm Jx → ℕ → (Fin 2 → Form X (Wire V Cm Jx)) → Table X → Prop} (unused : ∀ g, Q g 0 0 0)
      (used : ∀ γ, Q (name γ) (w.rank γ) (fun a => Form.lift (Sum.map id name) (κ.1 γ a)) (val (.inr γ))) (g) :
      Q g (Function.extend name w.rank 0 g) ((rename name κ).1 g)
        (Function.extend (Sum.map id name) val 0 (.inr g)) := by
    by_cases hg : ∃ γ, name γ = g
    · obtain ⟨γ, rfl⟩ := hg
      simpa only [rename, inj.extend_apply, inj'.extend_apply val 0 (.inr γ), ← Sum.map_inr id name] using used γ
    · rw [Function.extend_apply' val _ _ (by simpa using hg)]
      simpa only [rename, Function.extend_apply' _ _ _ hg, Pi.zero_apply] using unused g
  exact {
    left_mem := all (Q := fun g _ f _ => ∀ u, f 0 u ∈ Bl (win g.1)) (fun _ _ => zero_mem _) fun γ =>
      mem (item γ ▸ h.left γ)
    left_input := all (Q := fun _ _ f _ => ∀ p, f 0 (some (.inl p)) = 0) (fun _ _ => rfl) fun γ p =>
      (old _ (.inl p)).trans (by_contra fun ne => by simpa [item] using (h.left γ).input p ne)
    left_gate := all (Q := fun g r f _ => ∀ g', f 0 (some (.inr g')) ≠ 0 →
        g'.1 = g.1 ∧ Function.extend name w.rank 0 g' < r) (fun _ _ ne => absurd rfl ne) fun γ g ne => by
      simpa [item] using gate (h.left γ) g ne
    right_mem := all (Q := fun _ _ f _ => ∀ u, f 1 u ∈ Bl Finset.univ) (fun _ _ => zero_mem _) fun γ => mem (h.right γ)
    right_gate := all (Q := fun _ _ f _ => ∀ g', f 1 (some (.inr g')) = 0) (fun _ _ => rfl) fun γ g =>
      by_contra fun ne => nomatch (gate (h.right γ) g ne).1
    last_mem i := mem (h.last i)
    last_gate i g ne := Option.some.inj (gate (h.last i) g ne).1
    input p := (inj'.extend_apply val 0 (.inl p)).trans (h.input p)
    gate := all (Q := fun _ _ f v => v = Form.eval _ (f 0) * Form.eval _ (f 1)) (by simp) fun γ => by
      rw [eval, eval, h.gate]
    gate_mem := all (Q := fun g _ _ v => v ∈ Bl (win g.1)) (fun _ => zero_mem _) fun γ => by
      simpa [Wiring.wireItem, item] using h.val_mem (.inr γ)
    out_eq i := (h.out i).trans (eval _).symm
    out_mem := h.out_mem }

end Rename

/-- A gate system with at most as many gates as `Jx` has elements can be indexed by pairs of an item and an element of
`Jx`. -/
theorem carried_of_carriesAll {R P : Type} [Bits R] [Bits P] [Finite P] [Nonempty P] {φ : R × (V → F2) → V → P}
    {size s : ℕ} {ε : ℝ} (h : CarriesAll φ X (Item V Cm) (·.1) (Fintype.card Jx) size s ε)
    (win : Item V Cm → Finset X) : ∃ rank : Gate V Cm Jx → ℕ, Carried φ win rank size s ε := by
  obtain ⟨w, some_item, gates, Ω, _, _, make, circ, carries⟩ := h win
  choose item hitem using fun γ => Option.ne_none_iff_exists'.1 (some_item γ)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le gates
  let name (γ : w.Gate) : Gate V Cm Jx := (item γ, e γ)
  have inj : Function.Injective name := fun _ _ h => e.injective (congrArg Prod.snd h)
  have proj : IsProj fun z : w.Coef X V × (Item V Cm → F2 × F2 → Table X) => (rename name z.1, z.2) :=
    ((isProj_rename inj).comp IsProj.id.fst).prodMk IsProj.id.snd
  refine ⟨Function.extend name w.rank 0, Ω, ‹_›, ‹_›, _, fun ω => proj.comp_circ (circ ω), fun ρ c => ?_⟩
  obtain ⟨val, Ξ, _, _, κ, val', live, -, runs, near⟩ := carries ρ c
  exact ⟨Ξ, ‹_›, ‹_›, fun ξ => rename name (κ ξ), fun ξ => Function.extend (Sum.map id name) (val' ξ) 0, live,
    fun ξ => runs_rename inj hitem (runs ξ), near.map_proj (proj.comp IsProj.id.snd)⟩

end Pke.IndependentFactors.Quad
