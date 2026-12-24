import RefutingSat.Hints.Problem

/-!
# Puzzles with long labels (Lemma 11.18, first part)

Each hint of a hard puzzle masks the key of a fresh generator, whose output becomes the new hint. The masked keys and
the public strings are added to the public data. Where the old hint was noise, the key stays hidden and the new hint
looks like noise too.
-/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Cryptography

variable {R ι A P Z : Type} [Fintype ι] [Finite A] [Nonempty A] [Finite P] [Nonempty P] [Finite Z] [Nonempty Z]

/-- A table of independent entries. Those that `x` selects are drawn from `active`, and the others are uniform. -/
def table (active : ι → Law A) (x : ι → F2) : Law (ι → F2 → A) :=
  Law.pi fun i => Law.pi fun b => if b = x i then active i else unif A

theorem hints_eq_table (label : ι → A) (x : ι → F2) : hints label x = table (fun i => Law.pure (label i)) x := by
  have entry (i b) :
      (if b = x i then Law.pure (label i) else unif A) = law fun y : A => if b = x i then label i else y := by
    split_ifs <;> simp
  simp only [table, entry, ← law_pi_eq_pi, hints_eq]

theorem table_bind {B : Type} (active : ι → Law A) (x : ι → F2) (f : ι → F2 → A → Law B) :
    ((table active x).bind fun Y => Law.pi fun i => Law.pi fun b => f i b (Y i b)) =
      Law.pi fun i => Law.pi fun b => (if b = x i then active i else unif A).bind (f i b) := by
  simp only [Law.pi_bind, table]

variable [AddCommGroup A] (seed : Law (A × P)) (pad : A × P → Z)

/-- The new hint for the old hint `y`, with its header. -/
def lengthen (y : A) : Law ((A × P) × Z) := seed.map fun s => ((s.1 + y, s.2), pad s)

/-- The new labels: unmask the selected key with the old label, and run the generator. -/
def longLabels (g : R × (ι → F2) → ι → A) (p : (R × (ι → F2 → A × P)) × (ι → F2)) (i : ι) : Z :=
  pad ((p.1.2 i (p.2 i)).1 + g (p.1.1, p.2) i, (p.1.2 i (p.2 i)).2)

/-- The new public data. -/
def withHeaders (g : R × (ι → F2) → ι → A) (μ : Law (R × (ι → F2))) : Law ((R × (ι → F2 → A × P)) × (ι → F2)) :=
  μ.bind fun p => (table (fun i => (lengthen seed pad (g p i)).map Prod.fst) p.2).map fun H => ((p.1, H), p.2)

variable [Bits R] [Bits A] [LinearBits A] [Bits P] [Bits Z] {seed pad} {S : ℕ} {ε δ : ℝ}

/-- The reduction, with the coins `ω`. -/
def lengthenAll (pad : A × P → Z) (ω : ι → F2 → A × P) (old : R × (ι → F2 → A)) :
    (R × (ι → F2 → A × P)) × (ι → F2 → Z) :=
  ((old.1, fun i b => ((ω i b).1 + old.2 i b, (ω i b).2)), fun i b => pad (ω i b))

/-- If the old hint is noise, then the new hint and its header look like noise. -/
theorem lengthen_noise (looks : (seed.map fun s => (s.2, pad s)) ≈[S, δ] unif _) :
    (unif A).bind (lengthen seed pad) ≈[S, δ] unif _ := by
  have masked : (unif A).bind (lengthen seed pad) =
      (unif A).bind fun h => (seed.map fun s => (s.2, pad s)).map fun p => ((h, p.1), p.2) := by
    refine Law.ext' fun φ => ?_
    simp only [lengthen, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm, Law.ex_comm (unif A)]
    exact seed.ex_congr fun s => ex_unif_comp (law_add_left s.1) fun h => φ ((h, s.2), pad s)
  have uniform : unif ((A × P) × Z) = (unif A).bind fun h => (unif (P × Z)).map fun p => ((h, p.1), p.2) :=
    Law.ext' fun φ => by simp only [Law.ex_bind, Law.ex_map, ex_unif_pair]
  rw [masked, uniform]
  exact Indist.bind _ fun h => looks.map_proj (((IsProj.const h).prodMk IsProj.id.fst).prodMk IsProj.id.snd)

/-- The reduction turns a puzzle for `g` into what looks like a puzzle with long labels. -/
theorem lengthenAll_puzzle (looks : (seed.map fun s => (s.2, pad s)) ≈[S, δ] unif _) (g : R × (ι → F2) → ι → A)
    (μ : Law (R × (ι → F2))) :
    (((seed.iid F2).iid ι).bind fun ω => (puzzle g μ).map (lengthenAll pad ω)) ≈[S, 2 * Fintype.card ι * δ]
      puzzle (longLabels pad g) (withHeaders seed pad g μ) := by
  let split (ρ : R) (T : ι → F2 → (A × P) × Z) := ((ρ, fun i b => (T i b).1), fun i b => (T i b).2)
  have real : (((seed.iid F2).iid ι).bind fun ω => (puzzle g μ).map (lengthenAll pad ω)) = μ.bind fun p =>
      ((hints (g p) p.2).bind fun Y => Law.pi fun i => Law.pi fun b => lengthen seed pad (Y i b)).map (split p.1) := by
    refine (Law.bind_comm _ _ _).trans (Law.ext' fun φ => ?_)
    simp only [lengthen, Law.pi_map]
    rfl
  have ideal : puzzle (longLabels pad g) (withHeaders seed pad g μ) =
      μ.bind fun p => (table (fun i => lengthen seed pad (g p i)) p.2).map (split p.1) := by
    rw [puzzle, withHeaders, Law.bind_bind]
    refine μ.bind_congr fun p => ?_
    have entry (i b) : (if b = p.2 i then lengthen seed pad (g p i) else unif _) =
        (if b = p.2 i then (lengthen seed pad (g p i)).map Prod.fst else unif _).bind fun h =>
          (if b = p.2 i then Law.pure (pad (h.1 + g p i, h.2)) else unif Z).map fun z => (h, z) := by
      split_ifs
      · exact Law.ext' fun φ => by
          simp only [lengthen, Law.ex_bind, Law.ex_map, Law.ex_pure, LinearBits.add_add_cancel_right]
      · exact unif_prod
    conv_rhs => rw [table]; simp only [entry]; rw [← table_bind, Law.bind_map]
    rw [Law.map_bind]
    refine Law.bind_congr _ fun H => ?_
    simp only [Law.pi_map, Law.map_map, hints_eq_table, table, longLabels]
    exact congrArg (Law.map · _) (congrArg _ (funext fun i => congrArg _ (funext fun b =>
      ite_congr rfl (fun h => by rw [h]) fun _ => rfl)))
  rw [real, ideal]
  have entry (i b) : IsProj fun T : ι → F2 → (A × P) × Z => T i b := (IsProj.apply b).comp (IsProj.apply i)
  refine Indist.bind _ fun p => Indist.map_proj ?_
    (((IsProj.const _).prodMk (.pi fun i => .pi fun b => (entry i b).fst)).prodMk
      (.pi fun i => .pi fun b => (entry i b).snd))
  rw [hints_eq_table, table_bind _ _ fun _ _ => lengthen seed pad]
  refine (Indist.pi fun i => Indist.pi (e := fun _ => δ) fun b => ?_).mono le_rfl (le_of_eq (by simp; ring))
  split_ifs
  exacts [(Indist.refl (s := S) _).mono le_rfl looks.nonneg, lengthen_noise looks]

/-- Puzzles that look alike still do with long labels. -/
theorem long_puzzles_look_alike (looks : (seed.map fun s => (s.2, pad s)) ≈[S, δ] unif _) {g : R × (ι → F2) → ι → A}
    {μ ν : Law (R × (ι → F2))} (alike : puzzle g μ ≈[S, ε] puzzle g ν) :
    puzzle (longLabels pad g) (withHeaders seed pad g μ) ≈[S, ε + 4 * Fintype.card ι * δ]
      puzzle (longLabels pad g) (withHeaders seed pad g ν) := by
  have hint (i b) : IsProj fun old : R × (ι → F2 → A) => old.2 i b :=
    (IsProj.apply b).comp ((IsProj.apply i).comp IsProj.id.snd)
  have shift (ω : ι → F2 → A × P) : IsShift (lengthenAll (R := R) pad ω) :=
    .prodMk (.prodMk IsShift.id.fst (.pi fun i => .pi fun b => .prodMk ((hint i b).isShift.const_add _) (.const _)))
      (.const _)
  exact (((lengthenAll_puzzle looks g μ).symm.trans (Indist.bind _ fun ω => alike.map_shift (shift ω))).trans
    (lengthenAll_puzzle looks g ν)).mono le_rfl (le_of_eq (by ring))

omit [Finite A] [Nonempty A] [Finite P] [Nonempty P] [Finite Z] [Nonempty Z] in
/-- The public strings may be very long, so the circuit runs both generators and then selects. -/
theorem hasCirc_longLabels {g : R × (ι → F2) → ι → A} {s t : ℕ} (hg : HasCirc g t) (hpad : HasCirc pad s) :
    HasCirc (longLabels pad g) (Fintype.card ι * (2 * (s + t + len A) + 3 * len Z)) := by
  refine HasCirc.pi_const fun i => ?_
  have run (b) : HasCirc (fun p : (R × (ι → F2 → A × P)) × (ι → F2) =>
      pad ((p.1.2 i b).1 + g (p.1.1, p.2) i, (p.1.2 i b).2)) (s + (0 + t + len A + 0)) :=
    have header : IsProj fun p : (R × (ι → F2 → A × P)) × (ι → F2) => p.1.2 i b :=
      (IsProj.apply b).comp ((IsProj.apply i).comp IsProj.id.fst.snd)
    hpad.comp ((header.fst.hasCirc.add ((IsProj.apply i).comp_circ
      (hg.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)))).prodMk header.snd.hasCirc)
  refine ((HasCirc.ite (((IsProj.apply i).comp IsProj.id.snd).hasCirc (s := 0)) (run 1) (run 0)).congr fun p => ?_).mono
    (by omega)
  rcases F2.eq_zero_or_one (p.2 i) with h | h <;> simp [longLabels, h]

end RefutingSat.Sparse
