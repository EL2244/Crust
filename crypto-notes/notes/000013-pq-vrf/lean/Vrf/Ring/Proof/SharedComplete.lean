import Vrf.Ring.Statement.SharedAscon
import Vrf.Ring.Proof.Paths.Stalls
import Vrf.Ring.Proof.Hashed
/-! # Completeness in both layouts of the hashes

The proof of work reads points that the two-step hashes leave as they are, so the code's layout costs nothing here. -/
noncomputable section
namespace Vrf.Ring
open Classical Common Function Vrf.Vole Vrf.Vole.Gadget Vrf.Nizk Vrf.Nizk.Digests
open scoped ENNReal
section
variable {Z D α : Type} {V : Z → Type} (δ : Digests V) (tag : Z → Option D) (hm : ∀ τ, tag (δ.ι.e τ) = none)
def restTag : δ.Pt → Option D | .rest y => tag y.1 | _ => none
theorem noDraw_run (z : Z) : NoDraw (δ.run z) := by
  induction z using δ.ι.cases with
  | h τ => rw [run_e]; exact noDraw_map _ (noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => noDraw_call _)
  | h' y => rw [run_rest]; exact noDraw_call _
/-- The new oracles, seen through the two steps. -/
def through (ν : (z : Z) → PMF (V z)) : Env Z V := ⟨Tab δ.Ans, .pure fun _ => none, fun z T => lawWith (Common.ro (δ.law ν)) (δ.run z) T⟩
def throughTabled (ν : (z : Z) → PMF (V z)) : Tabled (through δ ν) where
  Ext g T := ∃ g', Extends g' T ∧ g = fun z => val g' (δ.run z)
  step z _ _ _ hr := fun ⟨g', e, x⟩ => ⟨⟨g', (mem_fixed_of_ro _ hr e).1, x⟩, x ▸ (eq_val_of_ro _ (noDraw_run δ z) hr e).symm⟩
  some T := have ⟨g', e⟩ := exists_extends (δ.law ν) T; ⟨_, g', e, rfl⟩
include hm
theorem quiet_run (o : Option D → Bool) {p : Prog Z V α} (h : p.Calls (fun z => o (tag z)) 0) :
    (p.via δ.run).Calls (fun y => o (restTag δ tag y)) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    have hz : o (tag z) = false := by simpa using h.1
    refine quiet_bind (p := δ.run z) ?_ fun v => ih v (by simpa using h.2 v)
    induction z using δ.ι.cases with
    | h τ =>
      rw [hm] at hz; rw [run_e]
      have z : ∀ y, restTag δ tag y = none → (call (R := δ.Ans) y).Calls (fun y => o (restTag δ tag y)) 0 :=
        fun y e => .call_zero (o := fun y => o (restTag δ tag y)) (by rw [e]; exact hz) _
      unfold Digests.twice
      exact (Prog.Calls.bind_le (.each (a := 0) fun j => z (.inner (δ.parts τ.1 τ.2 j)) rfl) (fun d => z (.outer τ.1 d) rfl) (by simp)).map
    | h' y => rw [run_rest]; exact .call_zero (o := fun y => o (restTag δ tag y)) (x := .rest y) hz _
theorem odds_rest (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : p.Calls (fun z => (tag z).isNone) 0) {T : Tab V} {T' : Tab δ.Ans}
    (e : ∀ y, T' (.rest y) = T y.1) : Vole.odds (δ.law ν) (p.via δ.run) T' = Vole.odds ν p T := by
  induction p generalizing T T' with
  | ret a => simp [Vole.odds, Prog.via, lawWith]
  | draw l k ih => simp only [Vole.odds, Prog.via, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b (h b) e
  | ask z k ih =>
    have hk : ∀ v, (k v).Calls (fun z => (tag z).isNone) 0 := fun v => by simpa using h.2 v
    induction z using δ.ι.cases with
    | h τ => simpa [hm] using h.1
    | h' y =>
      show mean (lawWith _ (δ.run y.1 >>= _) _) _ = _
      rw [run_rest, mean_lawWith_call_seq]
      simp only [Vole.odds, lawWith, mean_bind]
      cases c : T y.1 with
      | some v => rw [ro_some _ c, ro_some _ ((e y).trans c), mean_pure, mean_pure]; exact ih v (hk v) e
      | none =>
        rw [ro_none _ c, ro_none _ ((e y).trans c), mean_map, mean_map]
        refine mean_congr _ fun v _ => ih v (hk v) fun x => ?_
        by_cases i : x = y
        · subst i; simp
        · dsimp only
          rw [update_of_ne (fun h => i (Digests.Pt.rest.inj h)), update_of_ne fun h => i (Subtype.ext h), e]
variable {δ tag} {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} {St W P K : Type} {rel : St → W → Prop}
theorem Searches.twice {Γ : Nizk.System rel V P K} {before} (H : Searches O Γ before) {short : S.Chal → Prop} (hT : O.T.Correct short)
    (hO : O.Plain) (ν : (z : Z) → PMF (V z)) [Fintype D] {bad : D → Prog Z V Prop} {ε : ℝ≥0∞}
    (loc : ∀ h, (bad h).Calls (fun z => tag z ≠ some h) 0) (rare : ∀ h, Vole.odds ν (bad h) (fun _ => none) ≤ ε)
    (plain : ∀ h, NoDraw (bad h)) (d : O.C.D → D) (tests : ∀ g h, O.Stuck short g h → val g (bad (d h)))
    (quiet : ∀ s w, (before s w).Calls (fun z => (tag z).isSome) 0) {G : Type} {RG : G → Type} (E : Env G RG)
    {B : Nizk.World RG δ.Ans (St × W)} {q : ℕ} (hB : Law.Calls Sum.isRight B q) :
    (Nizk.rom E (δ.law ν)).law (B >>= fun x => Nizk.own ((Γ.prove x.1 x.2).via δ.run >>= fun π =>
        π.elim (pure false) fun π => (Γ.verify x.1 π).via δ.run) >>= fun ok => pure (rel x.1 x.2 ∧ ok = false)) True ≤
      (min (q + 1) (Fintype.card D) : ℕ) * ε := by
  have loc' := fun h => quiet_run δ tag hm (· ≠ some h) (loc h)
  have rare' : ∀ h, Vole.odds (δ.law ν) ((bad h).via δ.run) (fun _ => none) ≤ ε := fun h =>
    (odds_rest δ tag hm ν ((loc h).of_le fun z hz => by simp [Option.isNone_iff_eq_none.1 hz]) fun _ => rfl).trans_le (rare h)
  rw [Env.law_true]
  refine (mean_map _ _ _).le.trans (mean_le _ fun s _ => le_trans ?_ (rare_key (δ.law ν) loc' rare' E hB
    (fun x u => mean (lawWith (Common.ro (δ.law ν)) ((before x.1 x.2).via δ.run) u) fun r =>
      Vole.odds (δ.law ν) ((bad (d r.1.2.1)).via δ.run) r.2)
    (fun x u => odds_after _ loc' rare' (quiet_run δ tag hm Option.isSome (quiet x.1 x.2)).law (fun y => d y.2.1) u)
    (fun x u => le_trans (by exact le_rfl) <| odds_after_all _ ((before x.1 x.2).via δ.run) (fun y => d y.2.1) u) s))
  refine (mean_lawWith_seq ..).le.trans (mean_mono _ fun x _ => (mean_lawWith_seq ..).le.trans ?_)
  simp only [mean_lawWith_pure]
  by_cases hw : rel x.1.1 x.1.2
  swap; · simp [hw]
  simp only [hw, true_and, Vole.rom_answer]
  refine (lawWith_beside_own E (.random _) _ x.2 fun r => ind (r.1 = false)).le.trans ?_
  have := H.fail_le hT hO (throughTabled δ ν) (Φ := fun h => Vole.odds (δ.law ν) ((bad (d h)).via δ.run))
    (fun h z u => odds_run _ _ _ u) (fun h u st => odds_one _ (noDraw_via (noDraw_run δ) (plain _)) fun g e => by
        rw [val_via]; exact tests _ h (st _ ⟨g, e, rfl⟩)) hw x.2.2
  rw [lawWith_via]
  refine Eq.trans_le (congrArg (mean · _) ((congrArg (lawWith _ · _) ?_).trans (lawWith_via δ.run _ _))) this
  rw [via_bind]
  exact bind_congr fun π => by cases π <;> rfl
end

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e}
  {C : X.Chain R} {sa co} {St W P K : Type} {rel : St → W → Prop}
theorem Searches.digested {Γ : Nizk.System rel Pt.Ans P K} {before} (H : Searches (Vole.hashed T e C sa co) Γ before) {short}
    (hT : T.Correct short) (hC : C.Known) (quiet : ∀ s w, (before s w).Calls (·.digest.isSome) 0) (δ : Digests Pt.Ans)
    (hm : ∀ τ, (δ.ι.e τ).digest = none) (own same) :
    (Γ.digested δ own same).Complete (δ.law Pt.law) fun q => (min (q + 1) (Fintype.card X.D) : ℕ) *
      (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) ^ X.counters := by
  intro G RG E B q hB
  obtain ⟨hP, -, d, n, hd⟩ := hC.facts
  set p : ℝ := 1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal) with hp
  have p0 : 0 ≤ p := invalid_nonneg short
  let bad := fun h => allOf (miss R (X := X) short h) (List.finRange _)
  have loc : ∀ h, (bad h).Calls (fun z => z.digest ≠ some h) 0 := fun h =>
    calls_allOf fun i _ => calls_miss (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial])
  have rare : ∀ h, Vole.odds Pt.law (bad h) (fun _ => none) ≤ .ofReal p ^ X.counters := fun h => by
    rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial]))
      (List.nodup_finRange _)]
    simp only [odds_miss, ← hp]
    simp
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow p0]
  exact H.twice hm hT (hashed_plain hP) Pt.law loc rare
    (fun h => noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _) d
    (fun g h st => (val_allOf ..).2 fun i _ => by rw [miss, val_map]; exact hd h i ▸ st (i.cast n)) quiet E hB

theorem asconComplete : AsconComplete := fun S X M hG hβ => by
  have carries : (S.outer X M).Carries := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  refine ⟨wholeComplete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S.outer X M) _ _ _ hG (S.graded X M) (.inl rfl) (S.honest X M hβ) carries,
    fun ℓ => ?_⟩
  have hT : (S.whole X M).ops.T.Correct (Fits S.G S.tree S.cap) :=
    wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _
  obtain ⟨hP, hQ, -⟩ := Space.Chain.Known.facts (C := (S.whole X M).ops.C) (.inl rfl)
  refine Searches.digested (before := (S.whole X M).ops.before (S.outer X M))
    ⟨fun s w => Ops.system_prove .., fun g s w π r h => ?_⟩ hT (.inl rfl) (fun s w => ?_) _ (by rintro ⟨_ | _, _⟩ <;> rfl) _ _
  · obtain ⟨y, hy, h⟩ := (mem_fixed_bind g).1 h
    exact (congrArg (fixed g) (if_pos trivial)).trans (accepted _ _ _ _ _ _ hG (S.graded X M) hT (hashed_plain hP) g _ _
      (S.honest X M hβ s w r y (by simpa [sample, fixed] using hy)) π h)
  · exact .sample_bind fun _ => quiet_bind (.sample _ _) fun _ => quiet_bind (.call_zero rfl _) fun _ =>
      quiet_bind (.map (.sample _ _)) fun _ => quiet_bind (quiet_bind (quiet_bind (quiet_bind
        (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ => quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..)
          fun _ => trivial) fun _ => quiet_bind (quiet_allD fun _ => .call_zero rfl _) fun _ =>
      quiet_bind (quiet_all fun _ => .call_zero rfl _) fun _ => quiet_bind (quiet_all fun _ => .call_zero rfl _) fun _ => trivial)
      fun _ => quiet_bind (hQ.talk _ _ _ _ _ _ _) fun _ => trivial) fun _ => trivial
end Vrf.Ring
