import Join.SimulatorMeans
/-! The simulator needs no witness: for every statement, true or false, and all coins the accepted views form a finite
nonempty set; its members pass V; on true statements the uniform law on it is the honest law. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open TapeTheorems

theorem low_finite {B ι : Type} [Field B] [Fintype B] [Fintype ι] (d : ℕ) : {φ : ι → B[X] | Low d φ}.Finite :=
  Set.Finite.pi' (t := fun _ : ι => {p : B[X] | p.natDegree ≤ d}) fun _ => Set.Finite.of_finite_image
    (f := fun p (i : Fin (d + 1)) => p.coeff i) (Set.toFinite _) fun p hp q hq e =>
      (ext_iff_natDegree_le hp hq).2 fun i hi => congrFun e ⟨i, by omega⟩
/-- The uniform law on a finite nonempty set, read on the ambient type. -/
noncomputable def unifE {α : Type} {s : Set α} (fi : s.Finite) (ne : s.Nonempty) (f : α → ℝ) : ℝ :=
  @Law.E s fi.fintype (@Law.uniform s fi.fintype ne.to_subtype) fun a => f a
theorem unifE_eq {α : Type} {s : Set α} (fi : s.Finite) (ne : s.Nonempty) (f : α → ℝ) : unifE fi ne f = mean s f :=
  @mean_eq _ s fi.fintype ne.to_subtype f
theorem uniform_P {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : (Law.uniform α).P E = ClaimLayer.Pr E := by
  rw [ClaimLayer.Pr_eq_sum, sum_div]
  exact sum_congr rfl fun a _ => one_div_mul_eq_div _ _

section
variable {B St Pt : Type} {l : ℕ} (pt : St × Pt ↪ B) (c : ClaimLayer.Coin7 St Pt l)
/-- The opened points. -/
noncomputable def opened : Finset B := c.1.1.image fun a => pt (a, c.2 a)
theorem opened_card : #(opened pt c) = l :=
  (card_image_of_injective _ fun _ _ e => congrArg Prod.fst (pt.injective e)).trans c.1.2
theorem opened_off {b : B} (h : ∀ z, pt z ≠ b) : b ∉ opened pt c := fun m =>
  let ⟨_, _, e⟩ := mem_image.1 m; h _ e
theorem opens_opened (G : B → Prop) : ClaimLayer.Opens pt c G ↔ ∀ a ∈ opened pt c, G a := forall_mem_image.symm
end

section outer
variable {B L H D U I P C G St Pt Ω : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype H]
  [Fintype D] [Fintype U] [Fintype I] [Fintype P] [Fintype C] [Fintype G] [Fintype St] [Fintype Pt] [Fintype Ω] {l : ℕ}
  (n : Inner B L D I P C) (κ : Module.Basis U B L) {x : I → B} (M : B[X]) (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (d : ℕ)
  (g : G) (r : C) (δ : P → L) (T : Finset B)
theorem views_finite : (Views n κ x M Γ d g r δ T).Finite :=
  ((((low_finite d).prod (low_finite (d + Fintype.card I))).prod
    (Set.finite_univ (α := (P → L) × (T → Col B H D U)))).image fun z =>
      ((⟨g, r, z.1.1, z.2.1, δ, z.1.2⟩ : Pre B L H U P C G), z.2.2)).subset (by
    rintro ⟨⟨g', r', R, y, δ', W⟩, cs⟩ ⟨rfl, rfl, rfl, c, -⟩
    exact ⟨((R, W), y, cs), ⟨⟨c.1, c.2.2.1⟩, trivial⟩, rfl⟩)
theorem views_nonempty [Nonempty I] (hx : Function.Injective x) {y : P → L} (te : n.test r y) :
    (Views n κ x M Γ d g r δ T).Nonempty := by
  obtain ⟨ω0⟩ := ‹Nonempty I›
  let W : U → B[X] := fun u => Lagrange.interpolate univ x (Pi.single ω0 (κ.repr (∑ p, δ p * y p) u))
  let v : B → Rw D U → B := fun a => Sum.elim 0 fun z => if z.1 = 0 then (W z.2).eval a else 0
  refine ⟨(⟨g, r, 0, y, δ, W⟩, fun a => (-Γ g (v a), v a)), rfl, rfl, rfl, ⟨fun _ => Nat.zero_le _, te, fun u => ?_, fun u => ?_⟩,
    fun a => ⟨fun h => by simp, fun u => by simp [v]⟩⟩
  · exact (natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_lt _ hx.injOn).le).trans (Nat.le_add_left _ _)
  · exact (sum_congr rfl fun ω _ => Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ ω)).trans (by simp)
variable {n κ M Γ d g r δ}
/-- A view passes V on any table that shows its columns. -/
theorem Views.acc {pt : St × Pt ↪ B} {draw : Ω → ClaimLayer.Coin7 St Pt l} {ω : Ω} {v}
    (hv : v ∈ Views n κ x M Γ d g r δ (opened pt (draw ω))) {ok : Prop} (h : ok) (O : B → Col B H D U)
    (e : ∀ a : opened pt (draw ω), O a = v.2 a) : AccT n κ x M Γ d pt draw ok v.1 O univ ω :=
  ⟨h, ⟨hv.2.2.2.1.1, trivial, hv.2.2.2.1.2.2⟩, (opens_opened _ _ _).2 fun a ha =>
    ⟨mem_univ _, (e ⟨a, ha⟩).symm ▸ hv.2.2.2.2 ⟨a, ha⟩⟩⟩
end outer

namespace Lay
variable {B L H D U I S J Je G0 Gp Wc Qc G A St Pt Ω : Type} {m l : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B]
  [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0]
  [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype G] [Fintype A] [Fintype St] [Fintype Pt] [Fintype Ω] [Nonempty (G0 ⊕ Gp)]
  [Nonempty I] (Y : Lay B L D I S J Je G0 Gp Wc Qc m) (κ : Module.Basis U B L) {x : I → B} (M : B[X])
  (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (d : ℕ)
/-- The test has solutions whatever the ports: part v_0 absorbs it. -/
theorem solvable (r) : ∃ y, Y.inner.test r y :=
  ⟨fun z => if z.1 = Y.vo then Y.gates.e r 0 z.2 * Y.gates.f r 0 z.2 - Y.gates.v r 0 z.2 else 0, fun σ => by
    simp [gates, vo, apply_ite (Y.τ.ψ _), Y.τ.ψo]⟩
theorem views_ne (hx : Function.Injective x) (g r δ T) : (Views Y.inner κ x M Γ d g r δ T).Nonempty :=
  (Y.solvable r).elim fun _ te => views_nonempty _ κ M Γ d g r δ T hx te
/-- Sim: the uniform law on the accepted views. It reads the statement and the coins only. -/
noncomputable def sim (hx : Function.Injective x) (g r δ T) :=
  unifE (views_finite Y.inner κ M Γ d g r δ T) (Y.views_ne κ M Γ d hx g r δ T)
/-- What is shown: the view, the parts with their public share sh, the tail. -/
noncomputable def shown (o : S ↪ L) (sh : (∀ σ, Y.gates.Rs σ) → Cl Je J × S → L) {T : Finset B}
    (v : Pre B L H U (Cl Je J × S) (∀ σ, Y.gates.Rs σ) G × (T → Col B H D U)) := (v, v.1.y + sh v.1.r, Y.tail o v.1.r v.1.y)
variable {Y κ M Γ d}
/-- Simulated views pass all checks, on false statements too. -/
theorem sim_passes (o : S ↪ L) {pt : St × Pt ↪ B} {draw : Ω → ClaimLayer.Coin7 St Pt l} {g r θ ω v}
    (hv : v ∈ Views Y.inner κ x M Γ d g r (Y.dl θ) (opened pt (draw ω))) (O : B → Col B H D U)
    (e : ∀ a : opened pt (draw ω), O a = v.2 a) :
    AccT Y.inner κ x M Γ d pt draw (Y.chk o v.1.r v.1.y (Y.tail o v.1.r v.1.y) θ) v.1 O univ ω :=
  Views.acc hv (tests_hon o _ _ _ hv.2.2.2.1.2.1 _) O e
variable (κ Γ) (h : Y.OK) (hx : Function.Injective x) (pt : St × Pt ↪ B) (off : ∀ ω z, pt z ≠ x ω)
  (hd : d + 1 = Fintype.card I + l) (hM : M.natDegree = Fintype.card I) (M0 : M ≠ 0)
include hx off hd hM M0
theorem hides_at {w} (hw : Y.Rel w) (g r δ) (c : ClaimLayer.Coin7 St Pt l) :
    Set.BijOn (view Y.inner κ x M Γ (fill h hw) g r δ (opened pt c)) (Tapes Y.inner x M d (fill h hw))
      (Views Y.inner κ x M Γ d g r δ (opened pt c)) :=
  ApprovalProof.hides Y.inner κ Γ (fill h hw) g r δ _ hx (fun ω => opened_off pt c (off ω)) (by rw [opened_card, hd]) hM M0
/-- Zero knowledge in laws: wires (spare cells too) by any law on the relation, tapes uniform; any function of what is shown. -/
theorem wires_any_law (μ : Law A) (w : A → Wc → B) (hw : ∀ a, Y.Rel (w a)) (o sh g r δ) (c : ClaimLayer.Coin7 St Pt l) (f : _ → ℝ) :
    ∃ ne : ∀ a, (Tapes Y.inner x M d (fill h (hw a))).Nonempty, μ.E (fun a => unifE (tapes_finite _ _) (ne a) fun z =>
      f (Y.shown o sh (view Y.inner κ x M Γ (fill h (hw a)) g r δ (opened pt c) z))) =
      Y.sim κ M Γ d hx g r δ (opened pt c) fun v => f (Y.shown o sh v) :=
  have b := fun a => hides_at κ Γ h hx pt off hd hM M0 (hw a) g r δ c
  ⟨fun a => (b a).surjOn.comap_nonempty (Y.views_ne κ M Γ d hx g r δ _), (μ.E_congr fun a => (unifE_eq _ _ _).trans
    ((mean_bij (b a) fun v => f (Y.shown o sh v)).trans (unifE_eq _ _ _).symm)).trans (μ.E_const _)⟩
end Lay
end LoggedLedger.ApprovalProof
