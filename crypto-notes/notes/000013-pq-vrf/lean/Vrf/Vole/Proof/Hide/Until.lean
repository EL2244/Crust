import Vrf.Vole.Proof.Hide.Lazy
import Vrf.Math.Rounds.Proof.Steps
/-! # Real and simulated proofs, until a bad event

The real table is the simulator's table T with an overlay O ω, which follows coins ω that the simulated game never reads. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Nizk Function Rounds
open scoped ENNReal
variable {G S W Z P K Ω : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}

/-- k counts the requests that may still come. -/
structure Until (Γ : System rel V P K) (ν : (z : Z) → PMF (V z)) (μ : PMF Ω) where
  Inv : ℕ → List (S × W) → Γ.σ → Log V → Tab V → (Ω → Tab V) → Prop
  bad : List (S × W) → Γ.σ → Log V → Ω → Prop
  grows : ∀ {L u log ω} y, bad L u log ω → bad L u (y :: log) ω
  set : ∀ {k L u log T O z v ω}, Inv k L u log T O → Γ.set u z = some v → ¬ bad L u log ω → O ω z = some v
  pass : ∀ {k L u log T O z v ω}, Inv k L u log T O → Γ.set u z = none → ¬ bad L u (⟨z, v⟩ :: log) ω → O ω z = none
  keep : ∀ {k L u log T O z}, Inv k L u log T O → ∀ r ∈ (ro ν z T).support, Inv k L u (⟨z, r.1⟩ :: log) r.2 O
  less : ∀ {k L u log T O}, Inv (k + 1) L u log T O → Inv k L u log T O
  step : ∀ {k L u log T O s w}, Inv (k + 1) L u log T O → Γ.Admits L s w →
    ∃ (β : Type) (p : Prog Z V β) (out : β → (Option P × Γ.σ) × Log V) (O' : β → Ω → Tab V),
      (out <$> p).Same (record (Γ.simulate s u) log) ∧
      (∀ r ∈ (lawWith (ro ν) p T).support, Inv k ((s, w) :: L) (out r.1).1.2 (out r.1).2 r.2 (O' r.1)) ∧
      ∀ φ, mean μ (fun ω => if bad L u log ω then 1 else sc ν (Γ.prove s w >>= φ) (atop T (O ω))) ≤
        mean (lawWith (ro ν) p T) fun r => mean μ fun ω => if bad ((s, w) :: L) (out r.1).1.2 (out r.1).2 ω then 1 else
          sc ν (φ (out r.1).1.1) (atop r.2 (O' r.1 ω))
variable {Γ : System rel V P K} {ν : (z : Z) → PMF (V z)} {μ : PMF Ω} (U : Until Γ ν μ) (E : Env G RG)

theorem mean_if_le {α : Type} (p : PMF α) (c : Prop) (f : α → ℝ≥0∞) :
    (if c then 1 else mean p f) = mean p fun a => if c then 1 else f a := by
  split <;> simp [mean_const]
theorem Until.runs (B : Asker RG V S W P Prop) {k : ℕ} (h : Law.Calls (· matches .prove ..) B k) (L : List (S × W)) (t : Γ.State)
    (e : E.σ) (T : Tab V) (O : Ω → Tab V) (hi : U.Inv k L t.sim t.log T O) :
    mean μ (fun ω => if U.bad L t.sim t.log ω then 1 else
      mean (lawWith (romA E ν) (B.serve Γ.realHost L) (e, atop T (O ω))) fun r => ind r.1.1) ≤
    mean (lawWith (romA E ν) ((B.serve Γ.forgetHost L).serve (Γ.idealHost true) t) (e, T))
      fun r => mean μ fun ω => ind (r.1.1.1 ∨ U.bad r.1.1.2 r.1.2.sim r.1.2.log ω) := by
  induction B generalizing k L t e T O with
  | ret a =>
    simp only [Prog.serve, lawWith, mean_pure]
    refine mean_mono _ fun ω _ => ?_
    split
    · rw [ind_pos (.inr ‹_›)]
    · exact ind_mono .inl
  | draw l f ih =>
    simp only [Prog.serve, lawWith, mean_bind, mean_if_le l]
    rw [mean_comm]
    exact mean_mono _ fun b hb => ih b (h b hb) L t e T O hi
  | ask c f ih =>
    rw [Prog.ask_eq]
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    cases c with
    | other g =>
      simp only [System.realHost, System.forgetHost, serve_map, serve_call, System.idealHost, mean_lawWith_map, lawWith_call,
        romA_inl, mean_map, mean_if_le (E.answer g e)]
      rw [mean_comm]
      exact mean_mono _ fun r _ => ih r.1 (by simpa using h.2 r.1) L t r.2 T O hi
    | hash z =>
      have hk : ∀ v, Law.Calls (· matches .prove ..) (f v) k := fun v => by simpa using h.2 v
      simp only [System.realHost, System.forgetHost, serve_map, serve_call, System.idealHost, mean_lawWith_map, lawWith_call,
        romA_inr, mean_map, mean_own, System.query]
      rcases hz : Γ.set t.sim z with _ | v
      · simp only [mean_lawWith_map, lawWith_call, if_true]
        refine le_trans ?_ (mean_mono _ fun r hr =>
          ih r.1 (hk _) L { t with asked := ⟨z, r.1⟩ :: t.asked, log := ⟨z, r.1⟩ :: t.log } e r.2 O (U.keep hi r hr))
        rw [mean_comm]
        refine mean_mono _ fun ω _ => ?_
        have one : ∀ (v) (T' : Tab V), mean (lawWith (romA E ν) ((f v).serve Γ.realHost L) (e, T')) (fun r => ind r.1.1) ≤ 1 :=
          fun _ _ => mean_ind_le_one _ _
        by_cases b : O ω z = none
        · split
          · exact le_mean _ fun r _ => by rw [if_pos (U.grows _ ‹_›)]
          · rcases h' : T z with _ | v
            · rw [ro_none ν h', ro_none ν ((atop_none b).trans h'), mean_map, mean_map]
              refine mean_mono _ fun v _ => ?_
              split
              · exact one ..
              · rw [update_atop b]
            · rw [ro_some ν h', ro_some ν ((atop_none b).trans h'), mean_pure, mean_pure]
              split
              · exact one ..
              · rfl
        · refine le_trans (b := 1) ?_ (le_mean _ fun r _ => ?_)
          · split
            · rfl
            · exact mean_le_one _ fun _ => one ..
          · rw [if_pos (by_contra fun c => b (U.pass hi hz c))]
      · simp only [mean_lawWith_pure, if_true]
        refine le_trans (mean_mono _ fun ω _ => ?_) (ih v (hk _) L { t with asked := ⟨z, v⟩ :: t.asked } e T O hi)
        split
        · rfl
        · rw [ro_some ν (atop_some (U.set hi hz ‹_›)), mean_pure]
    | prove s w =>
      obtain ⟨k, rfl⟩ : ∃ n', k = n' + 1 := ⟨k - 1, by have : 1 ≤ k := h.1; omega⟩
      have hk : ∀ v, Law.Calls (· matches .prove ..) (f v) k := fun v => by simpa using h.2 v
      simp only [System.realHost, System.forgetHost]
      by_cases a : Γ.Admits L s w
      · simp only [if_pos a, serve_map, serve_call, System.idealHost, mean_lawWith_map, mean_own]
        let C : Option P → Prog Z V Prop := fun π => (·.1.1) <$> fold E ((f π).serve Γ.realHost ((s, w) :: L)) e
        have hC : ∀ π U, mean (lawWith (romA E ν) ((f π).serve Γ.realHost ((s, w) :: L)) (e, U)) (fun r => ind r.1.1) =
            sc ν (C π) U := fun π U => by rw [mean_fold, sc, mean_lawWith_map]
        obtain ⟨β, p, out, O', same, inv, le⟩ := U.step hi a
        simp only [hC, ← sc_bind]
        refine (le C).trans ?_
        rw [← same, mean_lawWith_map]
        refine mean_mono _ fun r hr => ?_
        simp only [← hC]
        exact ih _ (hk _) _ { t with sim := (out r.1).1.2, simulated := s :: t.simulated, log := (out r.1).2 } e r.2 _ (inv r hr)
      · simp only [if_neg a, serve_pure, mean_lawWith_pure]
        exact ih none (hk _) L t e T O (U.less hi)
/-- The slack is at most the chance of the bad event with no right guess. -/
theorem Until.slack (B : Asker RG V S W P Prop) {n : ℕ} (h : Law.Calls (· matches .prove ..) B n)
    (h0 : U.Inv n [] Γ.start [] (fun _ => none) fun _ _ => none) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : mean ((rom E ν).law (Γ.ideal true (Γ.forget B))) (fun r => mean μ fun ω => ind (U.bad r.1.2 r.2.sim r.2.log ω ∧
      ¬ ∃ x ∈ r.1.2, ∃ z ∈ r.2.asked, (x.1, Γ.secret x.2) ∈ Γ.guess r.2.sim z)) ≤ .ofReal ε) : Γ.slack (rom E ν) B ≤ ε := by
  rw [System.slack, System.orGuessed_eq, sub_le_iff_le_add', Env.Pr, Env.Pr]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) hε (le_trans ?_ (add_le_add_right hb _))
  rw [← mean_ind_true, ← mean_ind_true, Env.law_map, mean_map, ← mean_add, System.real, Env.law_map, mean_map,
    Env.mean_law, Env.mean_law]
  simp only [rom, mean_map]
  refine mean_mono _ fun e _ => ?_
  refine le_trans ?_ ((U.runs E B h [] Γ.first e _ _ h0).trans (mean_mono _ fun r _ => ?_))
  · refine le_mean _ fun ω _ => ?_
    split
    · exact mean_ind_le_one _ _
    · rw [atop_empty]; rfl
  · rw [← mean_const μ (ind _), ← mean_add]
    refine mean_mono _ fun ω _ => le_trans (ind_mono fun h => ?_) (ind_or_le ..)
    exact h.elim (fun a => .inl (.inl a)) fun b => (Classical.em _).imp .inr fun c => ⟨b, c⟩
end Vrf.Vole
