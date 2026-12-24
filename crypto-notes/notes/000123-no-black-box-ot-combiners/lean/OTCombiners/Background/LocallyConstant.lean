import OTCombiners.Background.Protocols
import OTCombiners.Background.Queries
/-!
# Quantities that depend on a finite part of the oracle

An oracle is a point of an infinite product of finite sets. A computation that ends has read only finitely many
coordinates, so its result is a locally constant function of the oracle. Hence so are the advantage and the error of a
protocol. Since the product is compact, they are integrable, and one finite set of coordinates determines them.
-/
noncomputable section
open Filter MeasureTheory

variable {X α β γ : Type} [TopologicalSpace X] {f : X → α}

namespace IsLocallyConstant

/-- The value of one locally constant function may decide which one is used next. -/
theorem bind (hf : IsLocallyConstant f) (g : α → X → β) (hg : ∀ x, IsLocallyConstant (g (f x))) :
    IsLocallyConstant fun x => g (f x) x :=
  (iff_eventually_eq _).2 fun x => by
    filter_upwards [hf.eventually_eq x, (hg x).eventually_eq x] with y first second
    rw [first, second]

theorem pi [Finite γ] {f : X → γ → α} (hf : ∀ k, IsLocallyConstant (f · k)) : IsLocallyConstant f :=
  (iff_eventually_eq _).2 fun x => (eventually_all.2 fun k => (hf k).eventually_eq x).mono fun _ => funext

theorem ex (μ : Law γ) {f : X → γ → ℝ} (hf : ∀ k, IsLocallyConstant (f · k)) : IsLocallyConstant fun x => μ.ex (f x) :=
  (iff_eventually_eq _).2 fun x =>
    ((eventually_all_finset μ.support).2 fun k _ => (hf k).eventually_eq x).mono fun _ => μ.ex_congr_support

open Classical in
theorem pr (μ : Law γ) {E : X → γ → Prop} (h : ∀ k, IsLocallyConstant (E · k)) :
    IsLocallyConstant fun x => μ.pr (E x) :=
  ex μ fun k => (h k).comp fun holds => if holds then 1 else 0

theorem integrable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : IsLocallyConstant f) : Integrable f μ :=
  hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace f)

/-- On a compact product, a locally constant function depends on finitely many coordinates. -/
theorem exists_dependsOn {ι : Type} {F : ι → Type} [∀ i, TopologicalSpace (F i)] [∀ i, CompactSpace (F i)]
    {f : (∀ i, F i) → α} (hf : IsLocallyConstant f) : ∃ S : Finset ι, DependsOn f S := by
  classical
  choose S U near constant using fun x => isOpen_pi_iff.1 (hf.isOpen_fiber (f x)) x rfl
  obtain ⟨t, -, cover⟩ := isCompact_univ.elim_nhds_subcover (fun x => Set.pi (S x) (U x)) fun x _ =>
    set_pi_mem_nhds (S x).finite_toSet fun i hi => (near x i hi).1.mem_nhds (near x i hi).2
  refine ⟨t.biUnion S, fun y z same => ?_⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (cover (Set.mem_univ y))
  have hz : z ∈ Set.pi (S x) (U x) := fun i hi => same i (Finset.mem_biUnion.2 ⟨x, hx, hi⟩) ▸ hy i hi
  exact (constant x hy).trans (constant x hz).symm

end IsLocallyConstant

namespace OTCombiners

/-- If each answer is locally constant, then so is the output of an algorithm. -/
theorem Computes.isLocallyConstant {Q R : Type} {O : X → Q → R} {n : ℕ} (h : Computes O f n)
    (hO : ∀ q, IsLocallyConstant (O · q)) : IsLocallyConstant f := by
  obtain ⟨A, -, run⟩ := h
  obtain rfl := funext run
  clear run
  induction A with
  | ret a => exact .const a
  | ask q k ih => exact (hO q).bind (fun r x => (k r).run (O x)) fun _ => ih _

namespace OT
variable {s : Shape} {κ : ℕ} {P : X → OT s} (next : ∀ v, s.Allows κ v → IsLocallyConstant fun x => (P x).next v)
include next

theorem isLocallyConstant_view (p : Party) (e : Inputs (s.tape κ)) : IsLocallyConstant fun x => (P x).view κ p e := by
  have transcript (i : ℕ) (hi : i ≤ s.messages κ) : IsLocallyConstant fun x => (P x).transcript κ e i := by
    induction i with
    | zero => exact .const []
    | succ i ih =>
      exact (ih (by omega)).bind (fun l x => l ++ [List.ofFn ((P x).next (e.view κ (speaker i) l))]) fun x =>
        (next _ ((P x).allows_transcript e _ (by omega))).comp fun y => (P x).transcript κ e i ++ [List.ofFn y]
  exact (transcript _ le_rfl).comp (e.view κ p)

theorem isLocallyConstant_advantage (p : Party) {Z : X → View → Bool}
    (guess : ∀ v, s.Allows κ v → IsLocallyConstant (Z · v)) : IsLocallyConstant fun x => (P x).advantage p (Z x) κ :=
  have guessed (e) := (isLocallyConstant_view next p e).bind (fun v x => Z x v) fun x => guess _ ((P x).allows_view p e)
  (IsLocallyConstant.pr (unif _) fun e => (guessed e).comp (· = e.hiddenFrom p)).comp fun r : ℝ => r - 1 / 2

theorem isLocallyConstant_error (output : ∀ v, s.Allows κ v → IsLocallyConstant fun x => (P x).output v) :
    IsLocallyConstant fun x => (P x).error κ :=
  .pr _ fun e => ((isLocallyConstant_view next .bob e).bind (fun v x => (P x).output v)
    fun x => output _ ((P x).allows_view .bob e)).comp (· ≠ e.bit e.choice)

end OT
end OTCombiners
