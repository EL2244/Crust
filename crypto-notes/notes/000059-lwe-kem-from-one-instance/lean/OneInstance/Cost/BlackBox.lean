import OneInstance.Definitions.Cost
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic

/-!
# Putting black-box circuits together

When such circuits are run one after another or side by side, their runs add and so do their gates.
-/

noncomputable section
namespace OneInstance.BlackBox
open Complexity

variable {Q R X Y Z : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] [Bits Z] {F F' : (Q → Law R) → X → Law Y} {r r' s s' : ℕ}

theorem congr (h : BlackBox F r s) (same : ∀ A x, F' A x = F A x) : BlackBox F' r s := by
  rwa [show F' = F from funext fun A => funext (same A)]

theorem mono (h : BlackBox F r s) (runs : r ≤ r') (gates : s ≤ s') : BlackBox F r' s' := by
  induction h generalizing r' s' with
  | output circuit => exact .output (circuit.mono gates)
  | @run _ _ _ _ _ _ r s t circuit _ rest =>
    rw [show r' = r' - 1 + 1 by omega, show s' = s + (s' - s) by omega]
    exact .run circuit (rest (by omega) (by omega))
  | draw μ _ each => exact .draw μ fun ω => each ω runs gates

/-- The black box itself takes one run and no gates. -/
theorem self : BlackBox (fun (A : Q → Law R) q => A q) 1 0 :=
  (run (g := fun q : Q => (q, q)) (s := 0) (IsProj.id.prodMk .id).hasCirc
    (output (r := 0) (s := 0) IsProj.id.fst.hasCirc)).congr fun A q => (Law.bind_pure (A q)).symm

/-- A circuit may prepare the input. -/
theorem comp {g : Z → X} (h : BlackBox F r s) (prepare : HasCirc g s') : BlackBox (fun A z => F A (g z)) r (s + s') := by
  induction h with
  | output circuit => exact .output (circuit.comp prepare)
  | run circuit rest => exact (run (circuit.comp prepare) rest).mono le_rfl (by omega)
  | draw μ _ each => exact .draw μ fun ω => each ω prepare

/-- Some wires `W` can be carried past the first circuit, for use by the second. -/
private theorem carry {W : Type} [Bits W] {G : (Q → Law R) → W × Y → Law Z} (first : BlackBox F r s)
    (second : BlackBox G r' s') :
    BlackBox (fun A (p : W × X) => (F A p.2).bind fun y => G A (p.1, y)) (r + r') (s + s') := by
  induction first with
  | output circuit =>
    have keep := (IsProj.id.fst.hasCirc (s := 0) (β := W)).prodMk (circuit.comp_proj IsProj.id.snd)
    exact ((second.comp keep).congr fun A p => Law.pure_bind _ _).mono (by omega) (by omega)
  | @run X S _ _ g _ _ s _ circuit _ rest =>
    have keep : HasCirc (fun p : W × X => ((g p.2).1, p.1, (g p.2).2)) (0 + s) :=
      (IsProj.id.snd.fst.prodMk (IsProj.id.fst.prodMk IsProj.id.snd.snd)).comp_circ
        (IsProj.id.fst.hasCirc.prodMk (circuit.comp_proj IsProj.id.snd))
    have regroup : HasCirc (fun p : R × W × S => (p.2.1, p.1, p.2.2)) 0 :=
      (IsProj.id.snd.fst.prodMk (IsProj.id.fst.prodMk IsProj.id.snd.snd)).hasCirc
    exact ((run keep (rest.comp regroup)).congr fun A p => Law.bind_bind _ _ _).mono (by omega) (by omega)
  | draw μ _ each => exact (draw μ each).congr fun A p => Law.bind_bind _ _ _

/-- One circuit after another. The second sees the input and the output of the first. -/
theorem bind {G : (Q → Law R) → X → Y → Law Z} (first : BlackBox F r s)
    (second : BlackBox (fun A (p : X × Y) => G A p.1 p.2) r' s') :
    BlackBox (fun A x => (F A x).bind (G A x)) (r + r') (s + s') :=
  (carry first second).comp (g := fun x => (x, x)) (s' := 0) (IsProj.id.prodMk .id).hasCirc

/-- A circuit may process the output, together with the input. -/
theorem map {g : X → Y → Z} (h : BlackBox F r s) (finish : HasCirc (fun p : X × Y => g p.1 p.2) s') :
    BlackBox (fun A x => (F A x).map (g x)) r (s + s') :=
  h.bind (G := fun _ x y => .pure (g x y)) (r' := 0) (.output finish)

/-- Many circuits side by side, with independent randomness. -/
theorem pi {ι : Type} [Fintype ι] [Nonempty Y] {F : ι → (Q → Law R) → X → Law Y} (each : ∀ i, BlackBox (F i) r s) :
    BlackBox (fun A x => Law.pi fun i => F i A x) (Fintype.card ι * r) (Fintype.card ι * s) := by
  classical
  obtain ⟨blank⟩ := ‹Nonempty Y›
  suffices ∀ done : Finset ι, BlackBox (fun A x => Law.pi fun i => if i ∈ done then F i A x else .pure blank)
      (done.card * r) (done.card * s) by simpa using this Finset.univ
  intro done
  induction done using Finset.induction_on with
  | empty => exact (output (IsProj.const fun _ => blank).hasCirc).congr fun A x => by simp [Law.pi_pure]
  | insert i done new before =>
    have next := ((each i).comp (s' := 0) (IsProj.id.fst (γ := ι → Y)).hasCirc).map
      (g := fun (p : X × (ι → Y)) y => Function.update p.2 i y) (s' := 0)
      (IsProj.id.fst.snd.update i IsProj.id.snd).hasCirc
    rw [Finset.card_insert_of_notMem new, add_one_mul, add_one_mul]
    refine (before.bind (G := fun A x v => (F i A x).map (Function.update v i)) next).congr fun A x => ?_
    rw [← Law.pi_update]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]

/-- If the black box is itself a circuit that runs `A` once, then its gates are needed again for each run. -/
theorem nest {Q' R' : Type} [Bits Q'] [Bits R'] {D : (Q' → Law R') → Q → Law R} (outer : BlackBox F r s)
    (inner : BlackBox D 1 s') : BlackBox (fun A => F (D A)) r (r * s' + s) := by
  induction outer with
  | output circuit => exact .output (circuit.mono (by omega))
  | @run X S _ _ g F r s t circuit _ rest =>
    have both := (inner.comp (s' := 0) (IsProj.id.fst (γ := S)).hasCirc).bind (G := fun A p a => F (D A) (a, p.2))
      (rest.comp (s' := 0) (IsProj.id.snd.prodMk IsProj.id.fst.snd).hasCirc)
    exact (both.comp circuit).mono (by omega) (by rw [add_one_mul]; omega)
  | draw μ _ each => exact .draw μ each

end OneInstance.BlackBox
