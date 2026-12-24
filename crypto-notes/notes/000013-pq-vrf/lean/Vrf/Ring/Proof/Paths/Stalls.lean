import Vrf.Vole.Proof.CompleteHashed
/-! Completeness for any prover that ends with the search of Vrf.Vole. The steps are those of Vole/Proof/CompleteLaw.lean. -/
noncomputable section
namespace Vrf.Ring
open Classical Common Vrf.Vole Vrf.Vole.Gadget
open scoped ENNReal
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {St W P K : Type} {rel : St → W → Prop}
/-- The prover is `before` and then the search, and its proofs are accepted on all tables. -/
structure Searches (O : Ops R Z V) (Γ : Nizk.System rel V P K) (before : St → W →
    Prog Z V ((O.Salt × O.T.Tops × Bits S.Head) × O.C.D × (Fin O.C.counters × S.Chal × O.T.Open → P))) : Prop where
  prove : ∀ s w, Γ.prove s w = before s w >>= fun y =>
    Option.map y.2.2 <$> O.search y.2.1 (O.T.reveal y.1.1 y.1.2.1 y.1.2.2) (List.finRange _)
  accepts : ∀ g s w π, rel s w → some π ∈ (fixed g (Γ.prove s w)).support → fixed g (Γ.verify s π) = .pure true
variable {Γ : Nizk.System rel V P K} {before} (H : Searches O Γ before) {short : S.Chal → Prop} (hT : O.T.Correct short)
  (hO : O.Plain)
include H hT hO
theorem Searches.fail_le {E : Env Z V} (A : Tabled E) {Φ : O.C.D → E.σ → ℝ≥0∞}
    (step : ∀ h z s, mean (E.answer z s) (fun r => Φ h r.2) ≤ Φ h s) (one : ∀ h s, (∀ g, A.Ext g s → O.Stuck short g h) → 1 ≤ Φ h s)
    {s w} (hw : rel s w) (u : E.σ) :
    mean (lawWith E.answer (Γ.prove s w >>= fun π => π.elim (pure false) (Γ.verify s)) u)
      (fun r => ind (r.1 = false)) ≤ mean (lawWith E.answer (before s w) u) fun r => Φ r.1.2.1 r.2 := by
  calc _ ≤ mean (lawWith E.answer (Γ.prove s w) u) fun r => ind (r.1 = none) := by
        rw [mean_lawWith_seq]
        refine mean_mono _ fun ⟨π, u'⟩ hr => ?_
        cases π with
        | none => simp [lawWith]
        | some π =>
          refine mean_le _ fun r' hr' => (ind_neg ?_).le.trans zero_le
          obtain ⟨g, e⟩ := A.some r'.2
          obtain ⟨e', h'⟩ := A.mem_fixed hr' e
          change r'.1 ∈ (fixed g (Γ.verify s π)).support at h'
          rw [H.accepts g s w π hw (A.mem_fixed hr e').2] at h'
          simpa using h'
    _ ≤ _ := by
        rw [H.prove, mean_lawWith_seq]
        refine mean_mono _ fun r _ => ?_
        rw [mean_lawWith_map]
        refine (mean_mono _ fun r' hr' => ?_).trans (mean_lawWith_le_potential (step r.1.2.1) _ r.2)
        by_cases c : r'.1 = none
        · refine (ind_le_one _).trans (one _ _ fun g e i => Ops.stuck_of_none hT (σ := r.1.1.1) (a := r.1.1.2.1) (δ := r.1.1.2.2) ?_ i
            (List.mem_finRange i))
          rw [← (mem_fixed_val g (Ops.noDraw_search hO (hT.reveal _ _ _) _)).1 (A.mem_fixed hr' e).2, c]
        · rw [ind_neg (by simpa using c)]; exact zero_le
theorem Searches.incomplete_le {E : Env Z V} (A : Tabled E) {Φ : O.C.D → E.σ → ℝ≥0∞}
    (step : ∀ h z s, mean (E.answer z s) (fun r => Φ h r.2) ≤ Φ h s) (one : ∀ h s, (∀ g, A.Ext g s → O.Stuck short g h) → 1 ≤ Φ h s)
    {G : Type} {RG : G → Type} (E' : Env G RG) (B : Nizk.World RG V (St × W)) (u : E'.σ × E.σ) :
    mean (lawWith (Core.beside E' E).answer (B >>= fun x => Nizk.own (Γ.prove x.1 x.2 >>= fun π =>
        π.elim (pure false) (Γ.verify x.1)) >>= fun ok => pure (rel x.1 x.2 ∧ ok = false)) u) (fun r => ind r.1) ≤
      mean (lawWith (Core.beside E' E).answer B u) fun x =>
        mean (lawWith E.answer (before x.1.1 x.1.2) x.2.2) fun r => Φ r.1.2.1 r.2 := by
  refine (mean_lawWith_seq ..).le.trans (mean_mono _ fun x _ => (mean_lawWith_seq ..).le.trans ?_)
  simp only [mean_lawWith_pure]
  by_cases hw : rel x.1.1 x.1.2
  · simp only [hw, true_and]
    exact (lawWith_beside_own E' E _ x.2 fun r => ind (r.1 = false)).le.trans (H.fail_le hT hO A step one hw _)
  · simp [hw]
theorem Searches.rom (ν : (z : Z) → PMF (V z)) {D : Type} [Fintype D] {own : Z → Option D} {bad : D → Prog Z V Prop} {ε : ℝ≥0∞}
    (loc : ∀ h, (bad h).Calls (fun z => own z ≠ some h) 0) (rare : ∀ h, odds ν (bad h) (fun _ => none) ≤ ε)
    (plain : ∀ h, NoDraw (bad h)) (d : O.C.D → D) (tests : ∀ g h, O.Stuck short g h → val g (bad (d h)))
    (quiet : ∀ s w, Law.Calls (fun z => (own z).isSome) (before s w) 0) {G : Type} {RG : G → Type} (E' : Env G RG)
    {B : Nizk.World RG V (St × W)} {q : ℕ} (hB : Law.Calls Sum.isRight B q) :
    (Nizk.rom E' ν).law (B >>= fun x => Nizk.own (Γ.prove x.1 x.2 >>= fun π =>
        π.elim (pure false) (Γ.verify x.1)) >>= fun ok => pure (rel x.1 x.2 ∧ ok = false)) True ≤
      (min (q + 1) (Fintype.card D) : ℕ) * ε := by
  rw [Env.law_true]
  refine (mean_map _ _ _).le.trans (mean_le _ fun s _ => ?_)
  have h1 := rare_key ν loc rare E' hB (fun x u => mean (lawWith (ro ν) (before x.1 x.2) u)
    fun r => odds ν (bad (d r.1.2.1)) r.2) (fun x u => odds_after _ loc rare (quiet x.1 x.2) (fun y => d y.2.1) u)
    (fun x u => odds_after_all ν (before x.1 x.2) (fun y => d y.2.1) u) s
  have h2 := H.incomplete_le hT hO (.random ν) (Φ := fun h => odds ν (bad (d h))) (fun h z u => (odds_step ..).le)
    (fun h u st => odds_one _ (plain _) fun g e => tests g h (st g e)) E' B (s, fun _ => none)
  rw [← rom_answer] at h2
  exact h2.trans h1
end

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e}
  {C : X.Chain R} {sa co} {St W P K : Type} {rel : St → W → Prop}
theorem Searches.complete {Γ : Nizk.System rel Pt.Ans P K} {before} (H : Searches (hashed T e C sa co) Γ before) {short}
    (hT : T.Correct short) (hC : C.Known) (quiet : ∀ s w, (before s w).Calls (·.digest.isSome) 0) :
    Γ.Complete Pt.law fun q => (min (q + 1) (Fintype.card X.D) : ℕ) *
      (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) ^ X.counters := by
  intro G RG E B q hB
  obtain ⟨hP, -, d, n, hd⟩ := hC.facts
  set p : ℝ := 1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal) with hp
  have p0 : 0 ≤ p := sub_nonneg.2 (mul_le_one₀ (div_le_one_of_le₀ (by exact_mod_cast min_le_right _ _) (by positivity))
    (by positivity) (div_le_one_of_le₀ (by exact_mod_cast Finite.card_subtype_le _) (by positivity)))
  let bad := fun h => allOf (miss R (X := X) short h) (List.finRange _)
  have loc : ∀ h, (bad h).Calls (fun z => z.digest ≠ some h) 0 := fun h =>
    calls_allOf fun i _ => calls_miss (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial])
  have rare : ∀ h, odds Pt.law (bad h) (fun _ => none) ≤ .ofReal p ^ X.counters := fun h => by
    rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial]))
      (List.nodup_finRange _)]
    simp only [odds_miss, ← hp]
    simp
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow p0]
  exact H.rom hT (hashed_plain hP) Pt.law loc rare
    (fun h => noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _) d
    (fun g h st => (val_allOf ..).2 fun i _ => by rw [miss, val_map]; exact hd h i ▸ st (i.cast n)) (fun s w => (quiet s w).law) E hB
end Vrf.Ring
