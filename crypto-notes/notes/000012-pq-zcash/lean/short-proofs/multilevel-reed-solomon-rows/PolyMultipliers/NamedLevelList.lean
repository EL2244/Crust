import PolyMultipliers.ListProperty
import PolyMultipliers.OneRowTest
import PolyMultipliers.LevelsAsOracleProofs
/-! The list property of the named level, and any level as an oracle proof. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K F I W M Ch Uu Ξ Y Y' St O Wit Q : Type} [Field B] [Field K] [Field F] [Algebra B K]
  [Algebra B F] [Fintype I] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Uu] [Fintype Ξ] [Fintype Q]
  {Dom : Finset B} {s N As r μ : ℕ}

lemma Frac.height {R : Type} [Fintype R] (σ : Split B B I μ) {H : ℕ} {S : Finset Dom} {U : R → Dom → B}
    {D : B[X]} {P : R → B[X]} (b : Frac (μ * H) r S U D P) :
    σ.Height H r fun i => rat (P i) / rat D := by
  obtain ⟨N, D', hN, h1, e, -, h2⟩ := σ.components (B₀ := B) b.ne b.degD
  rw [finrank_self, one_mul] at h1 h2
  have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
  refine ⟨N, fun i => D' * P i, hN.ne_zero, h1, fun i => ⟨?_, ?_⟩⟩
  · dsimp only
    rw [← σ.asm_cmp (D' * P i)]
    exact σ.asm_deg (h2 H _ (b.degP i))
  · have := rat_ne hD'
    rw [← e, mul_comm _ D']
    simp only [rat, map_mul _ D'] at this ⊢
    rw [mul_div_mul_left _ _ this]

theorem named_property (σ : Split B B I μ) {H ℳ d δ : ℕ} {ε εh εp : ℝ≥0} {Off : Set (Fin s → M → Dom → K)}
    {z : Ch → Fin s → W → K[X]} {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'}
    (A : Solver (μ * H) r Dom W M) (hN : N ≤ As) (hd : 0 < d) (h₁ : FewLive Off z N As (μ * H) r ℳ ε)
    (hh : KeepsRank K name d εh) (hp : KeepsRank K name' 1 εp) {Z : Finset F}
    {Mu : O → F → W × M → B[X]} (hM : ∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ δ) :
    let S := fun (p : Stage St K W M Unit Dom s N) (g : Resp K M s N) =>
      agree p.U₀ p.U p.z fun a c => g a c
    ∃ Λ, ListProperty (Ch := Unit) σ H 1 r (level Off (ε + ℳ.choose (d + 1) * εh) z name
        (⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * εp) name' fun _ => .done ())
      Λ 0 Z 0 (fun t (f : Resp K M s N × degreeLT B (μ * H + δ)) => t.past.named f.1 ∧
        max As (μ * H + δ + r) - 1 <
          #(passing (S t.past f.1) (fun i => t.past.U i.1 i.2) (Mu t.out t.ζ) f.2))
      (fun _ f => f.2) (fun t => Mu t.out t.ζ) fun t f => A.fracs t.past.U (S t.past f.1) := by
  intro S
  refine ⟨fun p => if h : ∃ g ∈ live N As p.U₀ p.U p.z, p.named g then {A.fracs p.U (S p h.choose)}
    else ∅, ?_⟩
  rintro ⟨⟨U₀, hU⟩, U⟩
  refine ⟨fun c => ¬ (ForAllResponses N As U₀ U (z c.1) (CommonDenom (μ * H) r U) ∧ ∀ y,
    finrank K (vectorSpan K {g ∈ live N As U₀ U (z c.1) | name c.2 g = y}) < d), ?_, fun c hc y => ?_⟩
  · refine (Pr_prod_le (Bad := fun χ => ¬ (ForAllResponses N As U₀ U (z χ) (CommonDenom (μ * H) r U) ∧
      (live N As U₀ U (z χ)).encard ≤ ℳ)) (q := ℳ.choose (d + 1) * εh) zero_le_one (by positivity)
      (fun _ _ => Pr_le_one _) fun χ hχ => le_trans ?_
        (names_flat hd εh.2 hh (not_not.1 hχ).2)).trans ?_
    · apply Pr_mono
      exact fun u hu => by_contra fun h => hu ⟨(not_not.1 hχ).1, fun y => not_le.1 fun e => h ⟨y, e⟩⟩
    · push_cast
      linarith [h₁ U₀ hU U]
  obtain ⟨h2, h3⟩ := not_not.1 hc
  refine ⟨_, (names_separate εp.2 hp (flat_count hN (Set.sep_subset _ _) (h3 y))).trans_eq (by simp),
    fun ξ hξ y' st => ?_⟩
  have hF := fun (g : Resp K M s N) (hg : g ∈ live N As U₀ U (z c.1)) =>
    A.spec _ _ (h2 _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl hg)
  refine ⟨?_, fun φ hφ => ?_, fun o h => Proto.rbr_coin_of_forall fun ζ =>
    Proto.rbr_coin_of_forall fun _ => ?_⟩
  · dsimp only
    split_ifs <;> simp
  · dsimp only at hφ
    split_ifs at hφ with h
    · exact mem_singleton.1 hφ ▸ (hF _ h.choose_spec.1).height σ
    · simp at hφ
  rintro ⟨g, G⟩ ⟨a, b⟩
  dsimp only [S] at a b ⊢
  have hg : g ∈ live N As U₀ U (z c.1) := by
    have := b.trans_le (card_le_card (filter_subset _ _))
    show As ≤ _
    omega
  have ex : ∃ g ∈ live N As U₀ U (z c.1), name c.2 g = y ∧ name' ξ g = y' := ⟨g, hg, a⟩
  have e : ex.choose = g := not_not.1 hξ ⟨ex.choose_spec.1, ex.choose_spec.2.1⟩ ⟨hg, a.1⟩
    (ex.choose_spec.2.2.trans a.2.symm)
  refine ⟨by rw [dite_eq_left ex, e]; exact mem_singleton_self _, by_contra fun hn => ?_⟩
  have := passing_lt (hF g hg) (hM o ζ ζ.2) (mem_degreeLT.1 G.2) hn
  omega

theorem pinned_level {P Cells O₁ Γ : Type} [Fintype Γ] (σ : Split B B I μ) {H ℒ r' : ℕ}
    {naming : Proto P} {Λ : P → Finset (W → RatFunc B)} {εζ εz η εq εγ : ℝ≥0} {Z : Finset F}
    {surv : Hand P O F Ch → Cells → Prop} {G : Hand P O F Ch → Cells → B[X]}
    {ψ : Hand P O F Ch → W → B[X]} {solve : Hand P O F Ch → Cells → W → RatFunc B}
    (hΛ : ListProperty σ H ℒ r' naming Λ εζ Z εz surv G ψ solve) (pr : Projection B H)
    {pin : Ξ → Table B (W × I) H → Y} (hp : KeepsRank B pin 1 η)
    {Rel : P → O → Table B (W × I) H → Prop}
    {early : P → Ξ → Y → Proto O₁} {holds : P → Table B (W × I) H → O₁ → Q → Prop}
    {rest : P → Ξ → Y → O₁ → Q → Γ → Proto O} {y : O → W × I → F} {Adm : O → Set F[X]}
    (h₁ : ∀ p ξ υ f, (early p ξ υ).RBR fun o => Pr (holds p f o) ≤ εq)
    (h₂ : ∀ p ξ υ o q f, ¬ (holds p f o q ∧ pin ξ f = υ) → (Proto.coin εγ Γ (rest p ξ υ o q)).RBR
      fun o => fold (y o) (fun j => (f j : B[X])) ∈ Adm o → Rel p o f) {Φ : Hand P O F Ch → B[X] → F}
    (hR : ∀ t : Hand P O F Ch, t.ζ ∈ Z → ∃ d, Realises σ t.ζ (y t.out) d (Φ t) (ψ t)) :
    (frame naming (fun p => .coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => (early p ξ υ).bind fun o =>
        .coin (εq + ℒ * εγ) (Q × Γ) fun c => (rest p ξ υ o c.1 c.2).times ℒ)
      H (εζ + ℒ * ((H + r' - 1 : ℕ) / #Z)) Z εz Ch).RBR fun t =>
      ∀ f, surv t f → t.h ∈ Adm t.out → Φ t (G t f) = t.h.eval t.ζ →
        Rel t.past t.out fun j => pr.pr (σ.cmpRat (solve t f j.1) j.2) := by
  refine list_joint σ hΛ (Wit := fun p o φ => Rel p o fun j => pr.pr (σ.cmpRat (φ j.1) j.2))
    (fun p hp' => ?_) hR
  refine (list_pinned (T := (Λ p).image fun φ j => pr.pr (σ.cmpRat (φ j.1) j.2))
    (card_image_le.trans hp') hp (Rel := fun _ => False) (fun ξ υ f _ => h₁ p ξ υ f) (h₂ p)).mono
    fun o ho φ hφ hn h hh e => ?_
  refine hn (ho _ (mem_image_of_mem _ hφ) id ?_)
  rwa [← pr.fold_eq (mem_degreeLT.1 h.2) e]

theorem iop_stage {Pos Col Out : Type} [Inhabited Col] {Tr Wit' : Type} {π : Proto Tr} {valid : (Pos → Col) → Tr → Wit' → Prop}
    {ext : (Pos → Col) → Tr → Wit' → Option Wit} {Rel : Tr → Wit → Prop}
    (h : ∀ U, π.RBR fun tr => ∀ f, valid U tr f → ∃ w ∈ ext U tr f, Rel tr w)
    {ι : Iop Pos Col Tr} {Us : List (Pos → Col)} (hι : ∀ U, ι.Runs (Us ++ [U]) π)
    {next : Tr → Iop Pos Col (Out × Prop)} {ext' : Out → List (Pos → Col) → Option Wit'}
    (h' : ∀ U tr, ((next tr).toProto (Us ++ [U])).RBR fun o => Us ++ [U] <+: o.2 ∧
      (o.1.2 → ∃ f ∈ ext' o.1.1 o.2, valid U tr f)) :
    (((Iop.commit ι).bind fun tr => (next tr).bind fun o => .done ((tr, o.1), o.2)).toProto Us).RBR
      fun o => Us <+: o.2 ∧ (o.1.2 → ∃ w ∈ (ext' o.1.1.2 o.2).bind
        (ext (o.2[Us.length]?.getD default) o.1.1.1), Rel o.1.1.1 w) := by
  refine iop_compose fun U => ?_
  show (ι.toProto (Us ++ [U])).RBR _
  rw [hι U]
  refine (Proto.rbr_bind _ _).2 ((h U).mono fun tr ht => iop_compose ((h' U tr).mono ?_))
  rintro o ⟨⟨t, e⟩, ho⟩
  refine ⟨⟨[U] ++ t, by rw [← e, List.append_assoc]⟩, fun ha => ?_⟩
  obtain ⟨f, e1, hf⟩ := ho ha
  obtain ⟨w, e2, hw⟩ := ht f hf
  refine ⟨w, Option.mem_bind_iff.2 ⟨f, e1, ?_⟩, hw⟩
  simpa [← e] using e2

theorem tables_first {J : Type} [Fintype J] {H : ℕ} (pr : Projection B H)
    {Rel : St → Table B J H → Prop} {π : St → Proto O} {y : O → J → F} {Adm : O → Set F[X]}
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm) (φ : J → RatFunc B) :
    (Proto.send St fun st => (π st).bind fun o => .done (st, o)).RBR fun o =>
      ¬ Rel o.1 (fun j => pr.pr (φ j)) →
        ∀ h : degreeLT F H, h.1 ∈ Adm o.2 → rat h.1 ≠ foldRat (y o.2) φ := by
  refine fun st => (Proto.rbr_bind _ _).2 ?_
  by_cases h : Rel st fun j => pr.pr (φ j)
  · refine Proto.rbr_of_forall (fun o => ?_) _
    exact fun hn => (hn h).elim
  · refine (avoid_proj pr (s1 st) h).mono fun o ho => ?_
    exact fun _ => ho

theorem second_handed [FiniteDimensional B F] (σ : Split B B I μ) {H : ℕ} (hH : 0 < H) {π : Proto O}
    {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]} {Rel : Table B (W × I) H → Prop}
    (s1 : S1 Rel π (fun o j => y' o j.1 * y'' o j.2) Adm) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (pr : Projection B H) :
    let k₂ := μ * H + (finrank B F - 1) * μ
    SoundForFractions (μ * H) r (max As (k₂ + r) - 1)
      (fun φ => some fun j : W × I => pr.pr (σ.cmpRat (φ j.1) j.2)) Rel
      ((upToZeta π H ((H + r - 1 : ℕ) / #Z) Z).bind fun o => .send (degreeLT B k₂) fun g₂ =>
        .done (σ.lastChecks y' y'' Adm k₂ o g₂)) := by
  have := second_projected σ hH (r := r) (Z := Z) (fun o ζ h =>
    realises_product σ (hZ ζ h) (y' o) (y'' o)) (Nat.sub_le_sub_right (le_max_right As _) 1) pr s1
  rw [second_eq, finrank_self, one_mul] at this
  exact this

theorem late_clear {π : St → Proto O} {H : ℕ} {ε : ℝ≥0} {Z : Finset F} {good : Late St W O F Ch Dom → Prop}
    (h : (late W Dom π H ε Z Ch).RBR good) (U : W → Dom → B) :
    (Proto.send St fun st => (π st).bind fun o => .send (degreeLT F H) fun h =>
      .coin ε (Z × Ch) fun c => .done (st, o, h, c)).RBR
      fun t => good ⟨t.1, U, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩ := by
  refine fun st => (Proto.rbr_bind _ _).2 ?_
  have := (Proto.rbr_bind (π st) _).1 (h U st)
  exact this

variable {Pos Col Out : Type} [Inhabited Col]
theorem iop_scale {ι : Iop Pos Col Out} {Us : List (Pos → Col)} {π : Proto Out} (h : ι.Runs Us π) (ℓ : ℕ) :
    (ι.times ℓ).Runs Us (π.times ℓ) := by
  have a : ∀ (ι : Iop Pos Col Out) Us, (ι.times ℓ).toProto Us = (ι.toProto Us).times ℓ := fun ι => by
    induction ι <;> intro Us <;> simp only [Iop.times, Iop.toProto, Proto.times, *]
  have b : ∀ π : Proto Out, (π.bind fun o => .done (o, Us)).times ℓ =
      (π.times ℓ).bind fun o => .done (o, Us) := fun π => by
    induction π <;> simp only [Proto.bind, Proto.times, *]
  rw [Iop.Runs, a, h, b]

theorem iop_clear {Cells : Type} {Θ j : ℕ} {εq : ℝ≥0} {pts : Q → List Dom}
    (hq : LastRound (fun q => {x | x ∈ pts q}) Θ εq) (pos : Dom → Pos) (eqs : Cells → Prop)
    (pass : Cells → Dom → Col → Prop) {Us : List (Pos → Col)} {U : Pos → Col} (hU : Us[j]? = some U) :
    ((Iop.send Cells fun f => .coin εq Q fun q => (Iop.readAll j ((pts q).map pos)).bind fun cols =>
      .done (f, eqs f ∧ ∀ x ∈ pts q, pass f x (cols (pos x)))).toProto Us).RBR fun o =>
      Us <+: o.2 ∧ (o.1.2 → ∃ f ∈ some o.1.1, eqs f ∧ Θ < #{x | pass f x (U (pos x))}) := by
  intro f
  refine ⟨fun q => ¬ (eqs f ∧ Θ < #{x | pass f x (U (pos x))}) ∧ eqs f ∧
    ∀ x ∈ pts q, pass f x (U (pos x)), ?_, fun q hb => ?_⟩
  · by_cases h : eqs f ∧ Θ < #{x | pass f x (U (pos x))}
    · exact (Pr_false fun q h' => h'.1 h).trans_le εq.2
    · exact (Pr_mono fun q h' => h'.2).trans (invalid_rare hq h)
  obtain ⟨cols, e, hc⟩ := iop_readAll j ((pts q).map pos) Us
  refine iop_compose ?_
  rw [e]
  refine ⟨List.prefix_rfl, fun ha => ⟨f, rfl, by_contra fun hn => hb ⟨hn, ha.1, fun x hx => ?_⟩⟩⟩
  have e' : cols (pos x) = U (pos x) := by simpa [hU] using hc _ (List.mem_map_of_mem hx)
  exact e' ▸ ha.2 x hx
end PolyMultLevels
