import ThreeXors.Background.Library
import ThreeXors.IndependentFactors.RunningTime.NoiseFactorSites
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.IndependentFactors.Shifts.Reduction.FinitelyManyCodeOwners
import ThreeXors.IndependentFactors.Shifts.Reduction.OneTimePads

/-! # One-time pads under the labels that are not selected

This is a form of Lemma 27.15, the first hybrid in the reduction. The reduction computes its open data from an instance
of the hint problem by a small circuit (`opened'`). The one-time pad of a pair is a sum of values of the weak
pseudorandom function, under one label for each bit that the pair assigns. An inactive pair involves a label that is not
selected, and such a label is uniform. So its pad can be replaced by a uniform dummy pad (`indist_dummy_pads`), even
though the evaluation points are public and may depend on the labels. -/

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Shift Pke.IndependentFactors.Shift.Whole Noise Finset
  Classical BiasedNoise.Shift

variable (S : Whole)

/-- The addresses of the weak pseudorandom function: one for each pair and each point of a table. -/
abbrev Addr : Type := S.Tri × (S.X → F2)

/-- What one key contributes: an evaluation point and a bit of one-time pad at every address. -/
abbrev Datum : Type := (Addr S → Pke.V S.π) × (Addr S → F2)

/-- The contributions of all keys. Each hidden bit has two labels, and each label is divided into several keys. -/
abbrev Data : Type := S.KeyIx → F2 → Datum S

variable {S}

/-- The tables of evaluation points of a pair, under the labels for the values that it assigns. Setting the coordinates
in the window to zero makes them blind to it. -/
def pts (W : Data S) : S.Tri → S.KeyIx → Fin S.π → S.Tb :=
  fun q x j z => (W x (q.1.1.sel.vec q.1.2 x.1)).1 (q, zeroOn (S.leafWin q.1.1) z) j

/-- The one-time pad of a pair: the sum of the bits contributed by the labels for the values that it assigns. -/
def sums (W : Data S) : S.Pads := fun q z =>
  ∑ v ∈ q.1.1.sel.S, (W (v, q.1.1.part) (q.1.1.sel.vec q.1.2 v)).2 (q, zeroOn (S.leafWin q.1.1) z)

/-- The open data made from the public bits and the contributions of the keys. -/
def view (p : (S.Pb → F2) × Data S) : S.Open := (p.1, points (pts p.2), sums p.2)

/-- A table that is read with the coordinates in `W` set to zero is blind to `W`. -/
theorem comp_zeroOn_mem {X : Type} [Fintype X] [DecidableEq X] (W : Finset X) (f : Table X) :
    (fun z => f (zeroOn W z)) ∈ Bl W :=
  Bl.mono (Bl.comp_zeroOn (W := ∅) (f := f) (by simp) W) Finset.subset_union_left

/-- The evaluation points of a pair are blind to the window of its leaf. -/
theorem points_mem (W : Data S) (q i j) : points (pts W) q i j ∈ Bl (S.leafWin q.1.1) := by
  unfold points
  cases places q.1.1.sel.S S.t i with
  | none => exact zero_mem _
  | some v => exact comp_zeroOn_mem _ fun z => (W (v, q.1.1.part) (q.1.1.sel.vec q.1.2 v)).1 (q, z) j

/-- So is its one-time pad. -/
theorem sums_mem (W : Data S) (q) : sums W q ∈ Bl (S.leafWin q.1.1) :=
  comp_zeroOn_mem _ fun z => ∑ v ∈ q.1.1.sel.S, (W (v, q.1.1.part) (q.1.1.sel.vec q.1.2 v)).2 (q, z)

/-- Assembling the open data costs only the additions in the one-time pads. -/
theorem hasCirc_view : HasCirc (view (S := S)) (Fintype.card S.Tri * (2 ^ S.n * Fintype.card S.V)) := by
  have p : IsProj fun p : (S.Pb → F2) × Data S => points (pts p.2) := by
    refine .pi fun q => .pi fun i => ?_
    unfold points
    cases places q.1.1.sel.S S.t i with
    | none => exact .const _
    | some v =>
      simp only [Option.elim_some]
      unfold pts
      fun_prop
  have s : HasCirc (fun p : (S.Pb → F2) × Data S => sums p.2) _ := HasCirc.pi_const fun q => HasCirc.pi_const fun z =>
    (HasCirc.sum q.1.1.sel.S fun v _ => IsProj.hasCirc (s := 0) (f := fun p : (S.Pb → F2) × Data S =>
      (p.2 (v, q.1.1.part) (q.1.1.sel.vec q.1.2 v)).2 (q, zeroOn (S.leafWin q.1.1) z)) (by fun_prop)).mono
      (t := Fintype.card S.V) (by simpa using card_le_univ _)
  refine ((IsProj.id.fst.hasCirc (s := 0)).prodMk ((p.hasCirc (s := 0)).prodMk s)).mono ?_
  simp

variable {Ω : Type} (P : Ω → Pke.V S.κ → Addr S → Pke.V S.π)

/-- The real contribution of a key `k` with coins `ω`: the evaluation points `P ω k` of Definition 12.31, and the values
of the weak pseudorandom function there. -/
def datum (p : Ω × Pke.V S.κ) : Datum S := (P p.1 p.2, fun a => S.prf p.2 (P p.1 p.2 a))

/-- The contributions of all keys in the labels `Y`. -/
def enc (ω : S.KeyIx → F2 → Ω) (Y : S.Lab) : Data S := fun x b => datum P (ω x b, fun o => Y x.1 b (x.2, o))

/-- The open data that the reduction computes from an instance `y` of the hint problem, with coins `ω` for the
evaluation points (Section 27.4). -/
def opened' (ω : S.KeyIx → F2 → Ω) (y : (S.Pb → F2) × S.Lab) : S.Open := view (y.1, enc P ω y.2)

variable {P} {T : ℕ}

/-- A form of Lemma 27.15(a): for fixed coins, a small circuit computes the open data from the instance. `T` bounds the
size of the weak pseudorandom function. -/
theorem hasCirc_opened' (shift : ∀ ω, IsShift (P ω)) (hT : S.Γ.d * BiasedNoise.Layered.levelSize S.W₁ ≤ T)
    (ω : S.KeyIx → F2 → Ω) : HasCirc (opened' P ω) (Fintype.card S.Tri * (2 ^ S.n * Fintype.card S.V) +
      Fintype.card S.KeyIx * (2 * (Fintype.card S.Tri * 2 ^ S.n * (2 * S.π + T)))) := by
  have one (w : Ω) : HasCirc (fun k => datum P (w, k)) (Fintype.card S.Tri * 2 ^ S.n * (2 * S.π + T)) := by
    have pad (a : Addr S) : HasCirc (fun k => S.prf k (P w k a)) (T + S.π) := by
      have := (hasCirc_prf hT).comp (f := fun k => (P w k a, k))
        ((((IsShift.apply a).comp (shift w)).hasCirc).prodMk (IsProj.id.hasCirc (s := 0)))
      exact this.mono (by simp)
    refine ((shift w).hasCirc.prodMk (HasCirc.pi_const pad)).mono (le_of_eq ?_)
    simp only [len_fun, len_F2, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Setting.n]
    ring
  have all : HasCirc (fun y : (S.Pb → F2) × S.Lab => enc P ω y.2) _ := HasCirc.pi_const fun x =>
    HasCirc.pi_const fun b => (one (ω x b)).comp_proj
      (f := fun (y : (S.Pb → F2) × S.Lab) o => y.2 x.1 b (x.2, o)) (by fun_prop)
  refine (hasCirc_view.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk all)).mono ?_
  simp

section
variable (P) (ρ : S.Pb → F2) (c : S.Vec)

/-- A hybrid in which the selected labels make their real contributions and the other labels contribute `y`. -/
def mixed (ω : S.KeyIx → Ω) (y : S.KeyIx → Datum S) : Data S :=
  plant₂ (fun x => datum P (ω x, fun o => S.labels (ρ, c) x.1 (x.2, o))) (fun x => c x.1) fun x _ => y x

/-- An active pair reads only selected labels, so the open data of the hybrid are active for `c`. -/
theorem active_mixed (ω : S.KeyIx → Ω) (y : S.KeyIx → Addr S → Pke.V S.π) :
    S.Active c (view (ρ, mixed P ρ c ω fun x => (y x, 0))) := by
  refine ⟨points_mem _, sums_mem _, fun q h => ?_⟩
  refine Eq.trans ?_ (pads_of_active h _ fun v _ => S.labels (ρ, c) v)
  simp only [view]
  rw [pads_points]
  funext z
  rw [Finset.sum_apply, sums]
  refine sum_congr rfl fun v hv => ?_
  have e : q.1.1.sel.vec q.1.2 v = c v := by
    obtain ⟨i, e⟩ := exists_places q.2.1.isSel.1 hv
    rw [Sel.vec_of_places e, h, Sel.at, e]
    rfl
  simp only [padTable, pts, mixed, plant₂, e, ite_true, datum]

/-- If the labels that are not selected contribute uniform bits, then the inactive pairs get uniform dummy pads. Both
sides are a fixed family plus the image of a linear map, and the two maps have the same range. -/
theorem law_sums (ω : S.KeyIx → Ω) (y : S.KeyIx → Addr S → Pke.V S.π) :
    (law fun u : S.KeyIx → Addr S → F2 => sums (mixed P ρ c ω fun x => (y x, u x))) =
      law fun u : S.Idle => S.idle c (sums (mixed P ρ c ω fun x => (y x, 0))) u := by
  -- `base` is what the selected labels contribute to the pads, `φ` adds the other labels, and `ψ` adds dummy pads.
  let base := sums (mixed P ρ c ω fun x => (y x, 0))
  let φ : (S.KeyIx → Addr S → F2) →+ S.Pads := .mk' (fun u q z => ∑ v ∈ q.1.1.sel.S,
      if q.1.1.sel.vec q.1.2 v = c v then 0 else u (v, q.1.1.part) (q, zeroOn (S.leafWin q.1.1) z)) fun u u' => by
    funext q z
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  let ψ : S.Idle →+ S.Pads := .mk' (fun u q => if q.1.2 = q.1.1.sel.at c then 0 else u q) fun u u' => by
    funext q
    simp only [Pi.add_apply]
    split_ifs <;> simp
  -- An inactive pair gives some hidden bit the wrong value.
  have other (q : S.Tri) (h : q.1.2 ≠ q.1.1.sel.at c) : ∃ v ∈ q.1.1.sel.S, q.1.1.sel.vec q.1.2 v ≠ c v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    cases e : places q.1.1.sel.S S.t i with
    | none => exact (hi (by rw [q.2.2 i e, Sel.at, e]; rfl)).elim
    | some v =>
      refine ⟨v, mem_of_places e, ?_⟩
      rwa [Sel.at, e, ← Sel.vec_of_places (b := q.1.2) e] at hi
  have range : φ.range = ψ.range := by
    refine le_antisymm ?_ ?_
    -- The other labels add nothing to an active pair, and a blind table to an inactive one.
    · rintro _ ⟨u, rfl⟩
      refine ⟨fun q => ⟨φ u q, comp_zeroOn_mem _ fun z => ∑ v ∈ q.1.1.sel.S,
        if q.1.1.sel.vec q.1.2 v = c v then 0 else u (v, q.1.1.part) (q, z)⟩,
        funext fun q => ite_eq_right_iff.2 fun h => ?_⟩
      funext z
      refine (sum_eq_zero fun v hv => ite_eq_left ?_).symm
      obtain ⟨i, e⟩ := exists_places q.2.1.isSel.1 hv
      rw [Sel.vec_of_places e, h, Sel.at, e]
      rfl
    -- Conversely, the label of one wrong bit can contribute the whole dummy pad.
    · rintro _ ⟨u, rfl⟩
      refine ⟨fun x a => if h : a.1.1.2 = a.1.1.1.sel.at c then 0 else
        if x.1 = (other a.1 h).choose then (u a.1 : S.Tb) a.2 else 0, funext₂ fun q z => ?_⟩
      by_cases h : q.1.2 = q.1.1.sel.at c
      · simp [φ, ψ, h]
      · obtain ⟨mem, ne⟩ := (other q h).choose_spec
        simp only [φ, ψ, AddMonoidHom.mk'_apply, h, dite_false, ite_false]
        rw [sum_eq_single_of_mem _ mem fun v _ hv => by simp [hv], ite_eq_right ne, ite_eq_left rfl]
        exact Bl.apply_zeroOn (u q).2 z
  -- Linear maps with the same range have the same distribution, and uniform dummy pads absorb `base`.
  calc _ = law fun u => base + φ u := law_congr fun u => by
        funext q z
        simp only [base, φ, sums, mixed, plant₂, Pi.add_apply, AddMonoidHom.mk'_apply, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by split_ifs <;> simp
    _ = law fun u => base + ψ u := law_comp_congr (law_eq_of_range_eq φ ψ range) (base + ·)
    _ = _ := by
        refine (law_congr fun u => funext fun q => ?_).trans
          (law_comp (law_add_left (Ω := S.Idle) fun q => ⟨base q, sums_mem _ q⟩) _)
        by_cases h : q.1.2 = q.1.1.sel.at c <;> simp [ψ, h, idle, base]

end

/-- A form of Lemma 27.15(b). The hypothesis `h` is the security of the weak pseudorandom function for one key. Applied
to each key that is not selected, it shows that the real open data look like active open data `y` with uniform dummy
pads. -/
theorem indist_dummy_pads [Finite Ω] [Nonempty Ω] {s s' : ℕ} {ε : ℝ}
    (h : (law (datum P)) ≈[s, ε] law fun p : (Ω × Pke.V S.κ) × (Addr S → F2) => (P p.1.1 p.1.2, p.2))
    (hs : s' + Fintype.card S.Tri * (2 ^ S.n * Fintype.card S.V) ≤ s) (ρ c) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (y : Ξ → S.Open), (∀ ξ, S.Active c (y ξ)) ∧
      (law fun p : (S.KeyIx → F2 → Ω) × S.Lab => opened' P p.1 (ρ, plant₂ (S.labels (ρ, c)) c p.2))
        ≈[s', Fintype.card S.KeyIx * ε]
        law fun p : Ξ × S.Idle => ((y p.1).1, (y p.1).2.1, S.idle c (y p.1).2.2 p.2) := by
  -- The open data `y` keep all evaluation points, but take the bits of their pads only from the selected labels.
  refine ⟨(S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ), inferInstance, inferInstance,
    fun ξ => view (ρ, mixed P ρ c ξ.1 fun x => (P (ξ.2 x).1 (ξ.2 x).2, 0)), fun ξ => active_mixed P ρ c _ _, ?_⟩
  -- Replace the bits of the other keys by uniform ones, and assemble the open data by a circuit.
  have all := Indist.pi (ι := S.KeyIx) fun _ => h
  have circ (ω : S.KeyIx → Ω) : HasCirc (fun y => view (ρ, mixed P ρ c ω y)) _ :=
    hasCirc_view.comp_proj (f := fun y => (ρ, mixed P ρ c ω y)) (by unfold mixed; fun_prop)
  have main := Indist.law_prod (X := fun p : (S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ) =>
      view (ρ, mixed P ρ c p.1 fun x => datum P (p.2 x)))
    (Y := fun p : (S.KeyIx → Ω) × (S.KeyIx → (Ω × Pke.V S.κ) × (Addr S → F2)) =>
      view (ρ, mixed P ρ c p.1 fun x => (P (p.2 x).1.1 (p.2 x).1.2, (p.2 x).2)))
    fun ω => by have := all.map (circ ω) hs; rwa [law_map, law_map] at this
  rw [sum_const, card_univ, nsmul_eq_mul] at main
  refine Eq.mpr (congrArg₂ (fun μ ν => μ ≈[s', Fintype.card S.KeyIx * ε] ν) ?_ ?_) main
  -- The left side is the real distribution, since the labels that are not selected are uniform.
  · have keys : (law fun (Z : S.Lab) (x : S.KeyIx) o => Z x.1 (c x.1 + 1) (x.2, o)) = unif _ :=
      law_of_surjective (.mk' (fun (Z : S.Lab) (x : S.KeyIx) o => Z x.1 (c x.1 + 1) (x.2, o)) fun _ _ => rfl)
        fun k => ⟨fun v _ x => k (v, x.1) x.2, rfl⟩
    have split : Function.Bijective fun p : (S.KeyIx → F2 → Ω) × (S.KeyIx → Pke.V S.κ) =>
        ((fun x => p.1 x (c x.1), fun x => (p.1 x (c x.1 + 1), p.2 x)) :
          (S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ)) := by
      refine Function.bijective_iff_has_inverse.2 ⟨fun q => (plant₂ q.1 (fun x => c x.1) fun x _ => (q.2 x).1,
        fun x => (q.2 x).2), fun p => Prod.ext (funext₂ fun x b => ?_) rfl, fun q => ?_⟩
      · by_cases e : b = c x.1
        · simp [plant₂, e]
        · simp [plant₂, e, F2.add_one_eq_of_ne e]
      · simp [plant₂]
    rw [← law_comp (law_bijective split), ← law_comp_snd fun _ => keys]
    refine law_congr fun p => congrArg (fun W => view (ρ, W)) (funext₂ fun x b => ?_)
    by_cases e : b = c x.1
    · simp [enc, mixed, plant₂, e]
    · simp [enc, mixed, plant₂, e, F2.add_one_eq_of_ne e]
  -- The right side has uniform dummy pads, by `law_sums`.
  · let e : ((S.KeyIx → Ω) × (S.KeyIx → Ω × Pke.V S.κ)) × (S.KeyIx → Addr S → F2) ≃
        (S.KeyIx → Ω) × (S.KeyIx → (Ω × Pke.V S.κ) × (Addr S → F2)) :=
      ⟨fun p => (p.1.1, fun x => (p.1.2 x, p.2 x)), fun q => ((q.1, fun x => (q.2 x).1), fun x => (q.2 x).2),
        fun _ => rfl, fun _ => rfl⟩
    rw [← law_equiv e]
    refine law_prod_congr fun ξ => ?_
    have := law_comp_congr (law_sums P ρ c ξ.1 fun x => P (ξ.2 x).1 (ξ.2 x).2)
      fun pd => (ρ, points (pts (mixed P ρ c ξ.1 fun x => (P (ξ.2 x).1 (ξ.2 x).2, 0))), pd)
    refine this.symm.trans (law_congr fun u => Prod.ext rfl (Prod.ext ?_ rfl))
    refine congrArg points (funext fun q => funext fun x => funext₂ fun j z => ?_)
    simp only [pts, mixed, plant₂, e, Equiv.coe_fn_mk]
    split_ifs <;> rfl

end Pke.WeakPrfs
