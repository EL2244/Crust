import WalkPrivacy.StrayBits
/-! stray_form: the part of the extraction lemma on one form with witnesses.  H, keys and signatures are arbitrary. -/
namespace WalkPrivacy.WalkResults
open PrunedLedger WalkPrivacy
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {s : Bool} {E : Env U ℕ} {R : Rec U} {h : Hon U ℕ}
  {cm : Note ℕ → ℕ} {W : WForm}

/-- In a state that a run reaches, a stray form that meets N1 and Admits and has witnesses of V2 to V6 and S gives
a break among the listed calls, or a signature under an account's key on a message that no device signed. -/
theorem stray_form (hP : P.Ok) (r : Reach P S s E R h) (n1 : N1 P W.toForm) {B} (b : R.Admits B W.toForm)
    (st : wide P s (host E) h R cm W.toForm) (wt : Wits P S E.H W) :
    (∃ x, finder E.H (calls P (host E) h R s W) = some x ∧ Break E.H x) ∨
      ∃ a, ¬ NoForgery E.H S (signed P (host E) h R) (E.K a).avk W :=
  (stray_form_core hP r n1 b st wt).imp_left fun c => (Option.isSome_iff_exists.1 c).imp fun _ e => ⟨e, (finder_some e).1⟩

theorem stray_between (Y) : (narrow P s E h R cm Y → stray P s E h R cm Y) ∧ (stray P s E h R cm Y → wide P s E h R cm Y) :=
  ⟨narrow_sub P s E h R cm Y, stray_sub P s E h R cm Y⟩

/-- the forms in the list meet N1 and V2 to V6, devices accept what is logged, and releases have their terms -/
theorem plans_by_construction (hP : P.Ok) (r : Reach P S s E R h) :
    (∀ X ∈ planForms P E h R, N1 P X.toForm ∧ ∀ j < X.eff.c, VCell P E.H (X.inst P 0 j) (X.v j)) ∧
    (∀ e ∈ h.plans, (e.plan P E).run.Ok P E.H) ∧ ∀ y ∈ R.rels, Terms P E h y.1 y.2 := by
  have i := r.iv hP
  refine ⟨fun X m => ?_, fun e m => plan_device hP (i.ok e m), fun y m => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
      exact pf_ring hP (i.ok e m') (Nat.zero_le _) (Nat.zero_le _)
    · obtain ⟨y, m, q⟩ := List.mem_filterMap.1 m
      obtain ⟨e, me, a, b, -⟩ := i.rel y m
      rw [me] at q; cases q
      exact pf_ring hP (i.ok e (List.mem_of_getElem? me)) a b
  · obtain ⟨e, me, -, b, -, c, d⟩ := i.rel y m
    exact ⟨e, me, b.trans (i.ok e (List.mem_of_getElem? me)).2.2.2.2.2.1, by rw [Entry.terms, ← c, ← d]; rfl⟩

open StrayFormTests PrunedLedger.ToySizeRuns in
/-- Columns: Admits, V, S, stray; break, forgery.  1: an unreleased plan with its true signature; 2: a stranger's
payment when nullifiers collide (so both ends occur).  Without S (3), Admits (4) or V (5) a stray form gives neither
end.  6: a remix at another epoch and fee is not stray. -/
theorem stray_form_tests (s) : let E := env H; let W := form E s 1 (own E) [] 0
    Case E s W True True True True False True ∧ Case (env HConst) s (strange HConst) True True True True True False ∧
    Case E s {W with sw := W.sw.map fun x => {x with sig := 0}} True True False True False False ∧
    Case E s (form E s 0 (fun _ => 3) [] 1) False True True True False False ∧
    Case E s {form E s 0 (own E) [] 1 with cms := 12} True False True True False False ∧
    Case E s (form E s 0 (own E) [[], [], [], []] 2) True True True False False False := by
  obtain ⟨a, b, c, d, e⟩ := bitsH s
  exact ⟨by simpa using case_of (reachH s) a rfl rfl, by simpa using case_of (reachConst s) (bitsConst s) rfl rfl,
    by simpa using case_of (reachH s) b rfl rfl, by simpa using case_of (reachH s) c rfl rfl,
    by simpa using case_of (reachH s) d rfl rfl, by simpa using case_of (reachH s) e rfl rfl⟩
end WalkPrivacy.WalkResults
