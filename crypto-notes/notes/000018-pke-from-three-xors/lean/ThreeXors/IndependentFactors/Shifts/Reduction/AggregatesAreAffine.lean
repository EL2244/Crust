import ThreeXors.IndependentFactors.Shifts.NoiseFactors.TablesBlindToWindows
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables

/-! # The aggregates are affine in the open data (Lemma 27.14)

The reduction does a great deal of work, which all collapses into one affine map. With its coins fixed, the
aggregates are affine functions of the open data: the parameter, the evaluation points and the one-time pads
(`isAddAffine_seed`). The lemmas follow this dependence from the edge tables through the induced terms, the data and the
final tables to the aggregates. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

variable {A : Type} [AddCommGroup A]

/-- A map that is affine over the ring of tables is affine as a map of additive groups. -/
theorem IsAddAffine.of_tableAffine {X M M' : Type} [AddCommGroup M] [Module (Table X) M] [AddCommGroup M']
    [Module (Table X) M'] {f : M → M'} (h : TableAffine X f) : IsAddAffine f :=
  let ⟨L, hL⟩ := h
  ((IsAddAffine.id.map L).add (.const (f 0))).congr hL

theorem isAddAffine_slotPub {Pb Pt M : Type} [AddCommGroup M] {t : ℕ} {ρ : A → Pb → M} {P : A → Fin t → Pt → M}
    {ct : A → M} (hρ : IsAddAffine ρ) (hP : IsAddAffine P) (hct : IsAddAffine ct) :
    IsAddAffine fun a => slotPub (ρ a) (P a) (ct a) := by
  refine .pi ?_
  rintro (b | p | _)
  exacts [hρ.eval b, (hP.eval p.1).eval p.2, hct]

section Norm
variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X} {Src Ty Cmp : Type}
  {L : CutLaw σ Src Ty Cmp} {Rt Rc Pos : Type} [Fintype Pos] {Cell : Pos → Type} {m : ℕ} {F : Forest L Rt Rc}
  {Dbt Tg U : Type} (ν : F.Norm Cell m Dbt Tg U) [Fintype Nd] [Fintype Ty] [Fintype Cmp] [∀ j, Fintype (Cell j)]
  [Fintype Dbt] {D : A → Dbt → Poly X F.Node} (h : IsAddAffine D)
include h

omit [Fintype Dbt] in
/-- The messages of a normal form are affine in the data. -/
theorem isAddAffine_msg (o) : IsAddAffine fun a => ν.msg (D a) o := .ite _ ((h.eval _).mul_const _) (.const _)

/-- The aggregates of a normal form are affine in the data. -/
theorem isAddAffine_letter (τ) : IsAddAffine fun a => ν.letter (D a) τ :=
  .sum _ fun o => (isAddAffine_msg ν h o).add (.const _)

omit [Fintype Dbt] in
theorem isAddAffine_restAll (d) : IsAddAffine fun a => ν.restAll (D a) d := .ite _ ((h.eval _).mul_const _) (.const _)

theorem isAddAffine_restData (d) : IsAddAffine fun a => ν.restData (D a) d :=
  .sum _ fun _ => .mul_const (.sum _ fun o => isAddAffine_msg ν h o) _

end Norm

namespace Engine
variable (S : Engine) (Γ : S.Circ) {δ : A → S.Data} (h : IsAddAffine δ)
include h

/-- An edge table is a constant or one of the public tables. -/
theorem isAddAffine_coef (g e) : IsAddAffine fun a => S.coef Γ (δ a) g e := by
  unfold coef
  split
  case h_4 l b e w w' w'' =>
    unfold BiasedNoise.Layered.coefVal
    cases (S.circ Γ l b).coef e w w' w'' with
    | inl q => exact (IsAddAffine.dite _ (fun _ => h.eval _) fun _ => .const _).eval q
    | inr => exact .const _
  all_goals exact .const _

theorem isAddAffine_spread (g π) : IsAddAffine fun a => S.spread Γ (δ a) g π := by
  unfold spread
  split
  exacts [.const _, .sum _ fun e => S.isAddAffine_coef Γ h _ e]

/-- The induced terms are affine in the public tables. -/
theorem isAddAffine_birth (b) : IsAddAffine fun a => S.birth Γ (δ a) b := by
  refine .sum _ fun x => .sum _ fun V => ?_
  cases x.wire with
  | none => exact .const _
  | some g => exact (S.isAddAffine_spread Γ h g _).C.mul_const _

end Engine

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} (μ : Print S s ε) (Γ : S.Circ) (O : Owed S.toSetting) (k : S.FKey) (κ : μ.SKey)

/-- The remainder of a batch is affine in its data. -/
theorem isAddAffine_rest (u) {D : A → S.Dbt u → S.P} (h : IsAddAffine D) (π) :
    IsAddAffine fun a => μ.rest κ u (D a) π :=
  .map _ ((((IsAddAffine.sum _ fun d => ((isAddAffine_restAll _ h d).add (isAddAffine_restData _ h d)).add
    (.const _))).add (.const _)).add (.const _))

/-- The data are affine in the public tables, since each round of their recursion is affine in the public tables and the
earlier data. -/
theorem isAddAffine_datum {δ : A → S.Data} (h : IsAddAffine δ) : IsAddAffine fun a => μ.datum Γ O k κ (δ a) := by
  refine isAddAffine_iterate (Φ := fun a => μ.step Γ O k κ (δ a)) (fun D hD => .pi fun x => ?_) (.const _) _
  refine IsAddAffine.eval (.map _ (.add (.add ((S.isAddAffine_birth Γ h _).add (.const _)) ?_) ?_)) x
  · exact .sum _ fun u => (μ.isAddAffine_rest κ u (.pi fun d => hD.eval _) _).mul_const _
  · exact .sum _ fun φ => ((hD.eval _).map (S.ev k)).C.mul_const _

end Print

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins)

omit μ ω in
/-- The public tables are affine in the open data if the ciphertexts are. -/
private theorem isAddAffine_of_ciphertexts {ct : S.Tri → S.Open → S.Tb} (h : ∀ q, IsAddAffine (ct q)) :
    IsAddAffine fun (y : S.Open) q => slotPub (fun b _ => y.1 b) (y.2.1 q) (ct q y) :=
  .pi fun q => isAddAffine_slotPub (.pi fun b => .pi fun _ => IsAddAffine.id.fst.eval b)
    (IsAddAffine.id.snd.fst.eval q) (h q)

theorem isAddAffine_data₁ : IsAddAffine (μ.data₁ ω) := by
  refine isAddAffine_of_ciphertexts fun q => ?_
  split
  exacts [(IsAddAffine.const _).add (IsAddAffine.id.snd.snd.eval q), .const _]

theorem isAddAffine_dat : IsAddAffine (μ.dat ω) := μ.isAddAffine_datum _ _ _ _ (μ.isAddAffine_data₁ ω)

theorem isAddAffine_fin (φ) : IsAddAffine fun y => μ.fin ω y φ := ((μ.isAddAffine_dat ω).eval _).map (S.ev ω.1)

theorem isAddAffine_sides (l e) : IsAddAffine fun y => μ.sides ω y l e := by
  cases l with
  | fin => exact .dite _ (fun _ => (IsAddAffine.const _).add ((μ.isAddAffine_fin ω _).const_smul e)) fun _ => .const _
  | _ => exact .const _

/-- The edge tables of the branching programs of the noise factors are affine in the open data. -/
theorem isAddAffine_tabs : IsAddAffine (μ.tabs ω) := by
  have data : IsAddAffine (μ.data ω) :=
    isAddAffine_of_ciphertexts fun q => (μ.isAddAffine_sides ω _ _).add (IsAddAffine.id.snd.snd.eval q)
  have sink : IsAddAffine (μ.sinkTable ω) := .pi fun φ => .ite _ (.const _) (μ.isAddAffine_fin ω _)
  have coef : IsAddAffine (μ.laneCoef ω) := .pi fun g => .pi fun e => S.isAddAffine_coef _ data _ e
  exact (IsAddAffine.of_tableAffine S.D.tableAffine_tabs).comp (sink.prodMk coef)

/-- For fixed coins, the aggregates are affine functions of the open data. -/
theorem isAddAffine_seed : IsAddAffine (μ.seed ω) := by
  refine .pi ?_
  rintro (l | l)
  -- In the first component, only the aggregates of the normal forms depend on the open data.
  · refine .map (S.ev ω.1) ?_
    cases l with
    | nrm u τ => exact isAddAffine_letter _ (.pi fun d => (μ.isAddAffine_dat ω).eval _) τ
    | _ => exact .const _
  -- Those of the noise factors are affine in the edge tables of the branching programs.
  · exact ((IsAddAffine.of_tableAffine (μ.lane.tableAffine_letter _)).comp (μ.isAddAffine_tabs ω)).eval l

end Maps

end Pke.IndependentFactors.Shift
