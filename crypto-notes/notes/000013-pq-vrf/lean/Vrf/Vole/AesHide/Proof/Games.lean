import Vrf.Vole.AesHide.Proof.Tie
import Vrf.Vole.AesHide.Proof.Fake
/-! # The real and the simulated game of `wary B` as runs of B under the two hosts -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G α : Type} {RG : G → Type} (E : Env G RG) (t : ℕ)

/-- The system, with its statements named as those of the parameter set. -/
def sys (P : Params) (t : ℕ) : Nizk.System (S := P.St) (W := Bits P.S.Wit) (fun s => P.R.Holds (say s)) (V P) (Proof (ops P)) Blk :=
  system P t
variable (g : (z : Z P) → V P z)
theorem real_check (p : Prog (Z P) (V P) α) (h : NoDraw p) (u) :
    lawWith (Common.under (outer E g) (sys P t).realHost) (p.via fun z => call (Ask.hash z)) u = .pure (val g p, u) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask z k ih =>
    refine (lawWith_call_seq (R := Reply P RG) _ (Ask.hash z) (fun v => (k v).via fun z => call (R := Reply P RG) (Ask.hash z)) u).trans ?_
    have : Common.under (outer E g) (sys P t).realHost (Ask.hash z) u = .pure (g z, u) := by
      simp only [Common.under, System.realHost, lawWith_map, lawWith_call, outer, PMF.pure_map]
    rw [this, PMF.pure_bind]; exact ih _ (h _)
theorem real_eq (B : Adv P RG Prop) (e : E.σ) :
    mean (lawWith (outer E g) ((system P t).real (wary B)) e) (fun r => ind r.1) =
      mean (lawWith (realStep E t g) B (start e).b) fun r => ind (r.1 ∨ r.2.stale) := by
  change mean (lawWith (outer E g) ((sys P t).real (wary B)) e) _ = _
  rw [System.real, mean_lawWith_map, mean_lawWith_serve, wary, mean_lawWith_map, mean_lawWith_serve]
  refine mean_rel (fun s b => s = ((b.salted, b.proved, b.stale), b.L, b.e)) ?_ B rfl (by rintro a _ u rfl; rfl)
  rintro (x | z | ⟨s, w⟩) _ b rfl ψ ψ' h
  · simp only [Common.under, waryHost, System.realHost, realStep, mean_map, mean_lawWith_map, lawWith_call, outer]
    exact mean_congr _ fun r _ => h _ _ _ rfl
  · simp only [Common.under, waryHost, System.realHost, realStep, mean_map, mean_lawWith_map, lawWith_call, outer, mean_pure]
    exact h _ _ _ rfl
  · have : Common.under (outer E g) (sys P t).realHost (Ask.prove s w) (b.L, b.e) = .pure
        (if (sys P t).Admits b.L s w then (val g ((ops P).prove (say s) w), (s, w) :: b.L, b.e) else (none, b.L, b.e)) := by
      simp only [Common.under, System.realHost]
      split
      · have : fixed g ((sys P t).prove s w) = .pure (val g ((ops P).prove (say s) w)) :=
          (PMF.pure_bind _ _).trans (fixed_eq_val g (noDraw_prove (say s) w))
        simp only [lawWith_map, outer_own, this, PMF.pure_map]
      · simp only [lawWith_pure, PMF.pure_map]
    rw [Common.under, mean_map, waryHost, mean_lawWith_call_seq, this, mean_pure, realStep, mean_pure]
    by_cases ad : (sys P t).Admits b.L s w
    · rw [if_pos ad, if_pos (show (system P t).Admits b.L s w from ad)]
      dsimp only
      rcases val g ((ops P).prove (say s) w) with _ | π
      · exact (mean_pure _ _).trans (h _ _ _ rfl)
      · dsimp only
        rw [mean_lawWith_seq, real_check E t g _ (noDraw_verify s π), mean_pure]
        exact (mean_pure _ _).trans (h _ _ _ rfl)
    · rw [if_neg ad, if_neg (show ¬ (system P t).Admits b.L s w from ad)]
      exact (mean_pure _ _).trans (h _ _ _ rfl)

/-- The tables with the plans written in. -/
def State.over {σ : Type} (u : State P σ) (z : Z P) : V P z := ((system P t).set (u.sim t) z).getD (g z)
theorem run_check {σ : Type} (u : State P σ) (s w) (π : Proof (ops P)) (h : NoDraw ((ops P).verify s π)) (D) :
    run g (u.check t s w (some π)) D = .pure ((some π,
      { u with b := u.b.served s w (some π), asked := trace (u.over t g) ((ops P).verify s π) ++ u.asked }),
      trace g ((record ((ops P).verify s π) u.asked).via (u.patched t)) ++ D) := by
  have n : NoDraw ((record ((ops P).verify s π) u.asked).via (u.patched t)) :=
    noDraw_via (fun z => noDraw_patch _ z) (noDraw_record h _)
  have v : (fun z => val g (u.patched t z)) = u.over t g := funext fun z => val_patch g _ z
  simp only [State.check]
  rw [run_noDraw g (noDraw_map _ n), val_map, trace_map, val_via, v, val_record]
theorem run_hash (u : State P E.σ) (z) (D) : run g (step E t (.hash z) u) D = .pure ((u.over t g z,
    { u with b := { u.b with salted := salted z ++ u.b.salted }, asked := ⟨z, u.over t g z⟩ :: u.asked }),
    trace g (u.patched t z) ++ D) := by
  rw [step, run_noDraw g (noDraw_map _ (show NoDraw (u.patched t z) from noDraw_patch _ z)), val_map, trace_map, State.patched, val_patch]; rfl
theorem find_sim {σ : Type} (u : State P σ) (s : P.St) (p) (hp : ∀ y, p y = true ↔ y.1 = s) : (u.sim t).find? p =
    (u.made.find? fun y => decide (y.1 = s)).map fun y => (y.1, y.2.map Made.plain) := by
  rw [State.sim, List.find?_map]; congr 2; funext y; exact Bool.eq_iff_iff.2 ((hp _).trans (by simp))
theorem simulate_old {σ : Type} (u : State P σ) (s : P.St) {y} (h : u.made.find? (fun y => decide (y.1 = s)) = some y) :
    (sys P t).simulate s (u.sim t) = pure (y.2.map Made.π, u.sim t) := by
  refine (simulate_some (faker P) _ t s (u.sim t) (y := (y.1, y.2.map Made.plain)) ?_).trans ?_
  · exact fun p hp => (find_sim t u s p hp).trans (by rw [h]; rfl)
  · rcases y with ⟨_, _ | y⟩ <;> rfl
theorem simulate_new (parts : (ops P).Parts) {σ : Type} (u : State P σ) (s : P.St) (w)
    (h : u.made.find? (fun y => decide (y.1 = s)) = none) : fixed g ((sys P t).simulate s (u.sim t)) =
      (fixed g (fake s w)).map fun m => (m.map Made.π, (s, m.map Made.plain) :: u.sim t) := by
  refine ext_mean fun φ => ?_
  refine (simulate_none (faker P) _ t s (u.sim t) g (a := (say s).2) rfl ?_ φ).trans ?_
  · exact fun p hp => (find_sim t u s p hp).trans (by rw [h]; rfl)
  refine (fake_eq g parts s w _).trans (Eq.trans (mean_congr _ fun m _ => ?_) (mean_map _ _ _).symm)
  rcases m with _ | m <;> rfl
abbrev H₁ := Common.under (outer E g) ((sys P t).idealHost (RG := RG) true)
abbrev H₂ := Common.under (H₁ E t g) (sys P t).forgetHost
theorem ideal_hash (u : State P E.σ) (z) (T : (sys P t).State) (e) (h : T.sim = u.sim t) : ∃ T' : (sys P t).State,
    H₁ E t g (.hash z) (T, e) = .pure (u.over t g z, T', e) ∧ T'.sim = T.sim ∧ T'.asked = ⟨z, u.over t g z⟩ :: T.asked := by
  have : u.over t g z = ((sys P t).set T.sim z).getD (g z) := by rw [h]; rfl
  simp only [H₁, Common.under, System.idealHost, outer_own, System.query, this]
  cases (sys P t).set T.sim z with
  | none => exact ⟨{ T with asked := ⟨z, g z⟩ :: T.asked, log := ⟨z, g z⟩ :: T.log },
      by simp only [Math.fixed_map, Math.fixed_call, PMF.pure_map]; rfl, rfl, rfl⟩
  | some v => exact ⟨{ T with asked := ⟨z, v⟩ :: T.asked }, by simp only [Math.fixed_pure, PMF.pure_map]; rfl, rfl, rfl⟩
theorem ideal_hash₂ (u : State P E.σ) (z) (L) (T : (sys P t).State) (e) (h : T.sim = u.sim t) : ∃ T' : (sys P t).State,
    H₂ E t g (.hash z) (L, T, e) = .pure (u.over t g z, L, T', e) ∧ T'.sim = T.sim ∧ T'.asked = ⟨z, u.over t g z⟩ :: T.asked := by
  obtain ⟨T', a, b⟩ := ideal_hash E t g u z T e h
  exact ⟨T', by simp only [H₂, Common.under, System.forgetHost, lawWith_map, lawWith_call, a, PMF.pure_map], b⟩
theorem ideal_check (u : State P E.σ) (p : Prog (Z P) (V P) α) (n : NoDraw p) (L) (T : (sys P t).State) (e)
    (h : T.sim = u.sim t) : ∃ T' : (sys P t).State,
    lawWith (H₂ E t g) (p.via fun z => call (Ask.hash z)) (L, T, e) = .pure (val (u.over t g) p, L, T', e) ∧
      T'.sim = T.sim ∧ T'.asked = trace (u.over t g) p ++ T.asked := by
  induction p generalizing T with
  | ret a => exact ⟨T, rfl, rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih =>
    obtain ⟨T', a, b, c⟩ := ideal_hash₂ E t g u z L T e h
    obtain ⟨T'', a', b', c'⟩ := ih _ (n (u.over t g z)) T' (b.trans h)
    refine ⟨T'', ?_, b'.trans b, by rw [c', c]; simp [trace]⟩
    refine (lawWith_call_seq (R := Reply P RG) _ (Ask.hash z) (fun v => (k v).via fun z => call (R := Reply P RG) (Ask.hash z)) _).trans ?_
    rw [a, PMF.pure_bind]; exact a'
/-- What `wary` does with the answer to a request. -/
def afterProof (s : P.St) (u : List P.St × List P.St × Prop) :
    Option (Proof (ops P)) → Adv P RG (Option (Proof (ops P)) × List P.St × List P.St × Prop)
  | some π => do
    let _ ← ((ops P).verify s π).via fun z => call (Ask.hash z)
    pure (some π, u.1, s :: u.2.1, u.2.2 ∨ s ∈ u.1 ∧ s ∉ u.2.1)
  | none => pure (none, u)
theorem wary_prove (s w u) : waryHost (RG := RG) (.prove s w) u = call (R := Reply P RG) (Ask.prove s w) >>= afterProof s u := by
  rw [waryHost]; congr 1; funext π; cases π <;> rfl
theorem ideal_run (parts : (ops P).Parts) (B : Adv P RG Prop) (e : E.σ)
    (Ψ : Prop → List (P.St × Bits P.S.Wit) → (sys P t).σ → Log (V P) → ℝ≥0∞) :
    mean (lawWith (Common.under (Common.under (outer E g) ((sys P t).idealHost true)) (sys P t).forgetHost) (wary B)
      ([], ⟨[], [], [], [], False, False⟩, e)) (fun r => Ψ r.1 r.2.1 r.2.2.1.sim r.2.2.1.asked) =
      mean (run g (B.serve (step E t) (start e)) []) fun r => Ψ (r.1.1 ∨ r.1.2.b.stale) r.1.2.b.L (r.1.2.sim t) r.1.2.asked := by
  rw [wary, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  refine mean_rel (fun s (u : State P E.σ × Log (V P)) => s.1 = (u.1.b.salted, u.1.b.proved, u.1.b.stale) ∧ s.2.1 = u.1.b.L ∧
    s.2.2.2 = u.1.b.e ∧ s.2.2.1.sim = u.1.sim t ∧ s.2.2.1.asked = u.1.asked) ?_ B ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
  swap
  · rintro a ⟨_, _, T, _⟩ ⟨u, D⟩ ⟨rfl, rfl, rfl, hs, ha⟩
    dsimp only at hs ha ⊢
    rw [hs, ha]
  rintro (x | z | ⟨s, w⟩) ⟨_, _, T, _⟩ ⟨u, D⟩ ⟨rfl, rfl, rfl, hs, ha⟩ ψ ψ' h
  · simp only [Common.under, waryHost, System.forgetHost, System.idealHost, step, mean_map, mean_lawWith_map, lawWith_call, outer,
      mean_lawWith_sample]
    exact mean_congr _ fun r _ => h _ _ _ ⟨rfl, rfl, rfl, hs, ha⟩
  · obtain ⟨T', a, b, c⟩ := ideal_hash₂ E t g u z u.b.L T u.b.e hs
    rw [Common.under, Common.under, mean_map, mean_map, waryHost, mean_lawWith_map, lawWith_call]
    refine (congrArg (mean · _) a).trans ((mean_pure _ _).trans (Eq.trans ?_ (congrArg (mean · _) (run_hash E t g u z D)).symm))
    rw [mean_pure]
    exact h _ _ _ ⟨rfl, rfl, rfl, b.trans hs, c.trans (congrArg _ ha)⟩
  · have fin (u' : State P E.σ) (hb : u'.b = u.b) (T' : (sys P t).State) (hs : T'.sim = u'.sim t) (ha : T'.asked = u'.asked)
        (π : Option (Proof (ops P))) (D') :
        mean (lawWith (H₂ E t g) (afterProof s (u.b.salted, u.b.proved, u.b.stale) π) ((s, w) :: u.b.L, T', u.b.e))
          (fun r => ψ (r.1.1, r.1.2, r.2)) = mean (run g (u'.check t s w π) D') fun r => ψ' (r.1.1, r.1.2, r.2) := by
      rcases π with _ | π
      · refine (mean_pure _ _).trans (Eq.trans ?_ (mean_pure _ _).symm)
        exact h _ _ _ ⟨by simp [Both.served, hb], by simp [Both.served, hb], by simp [Both.served, hb], hs, ha⟩
      · obtain ⟨T'', a, b, c⟩ := ideal_check E t g u' _ (noDraw_verify s π) ((s, w) :: u.b.L) T' u.b.e hs
        rw [afterProof, mean_lawWith_seq, a, mean_pure, run_check t g u' s w π (noDraw_verify s π), mean_pure]
        refine (mean_pure _ _).trans ?_
        exact h _ _ _ ⟨by simp [Both.served, hb], by simp [Both.served, hb], by simp [Both.served, hb], b.trans hs,
          c.trans (congrArg _ ha)⟩
    rw [Common.under, mean_map, wary_prove, mean_lawWith_call_seq, Common.under, mean_map, Common.under, mean_map, step,
      System.forgetHost]
    dsimp only at hs ha ⊢
    by_cases ad : (sys P t).Admits u.b.L s w
    swap
    · rw [if_neg ad, if_neg (show ¬ (system P t).Admits u.b.L s w from ad)]
      refine (mean_pure _ _).trans ((mean_pure _ _).trans (Eq.trans ?_ (mean_pure _ _).symm))
      exact h _ _ (u, D) ⟨rfl, rfl, rfl, hs, ha⟩
    rw [if_pos ad, if_pos (show (system P t).Admits u.b.L s w from ad), mean_lawWith_map, lawWith_call, Common.under, mean_map, System.idealHost, mean_lawWith_map, outer_own, mean_map]
    rw [hs]
    split
    · next y hf =>
      rw [simulate_old t u s hf]
      exact (mean_pure _ _).trans (fin u rfl { T with sim := u.sim t, simulated := s :: T.simulated } rfl ha (y.2.map Made.π) D)
    · next hf =>
      let c (a : Option (Proof (ops P)) × (sys P t).σ) := mean (lawWith (H₂ E t g) (afterProof s (u.b.salted, u.b.proved, u.b.stale) a.1) ((s, w) :: u.b.L, { T with sim := a.2 }, u.b.e))
          (fun r => ψ (r.1.1, r.1.2, r.2))
      have law := simulate_new t g parts u s w hf
      refine (mean_record g _ _ (F' := c) fun a ha' L => ?_).trans ?_
      · rw [law] at ha'
        obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha'
        exact (fin { u with made := (s, m) :: u.made } rfl
            { T with sim := (s, m.map Made.plain) :: u.sim t, simulated := s :: T.simulated, log := L } rfl ha (m.map Made.π) []).trans
          (fin { u with made := (s, m) :: u.made } rfl { T with sim := (s, m.map Made.plain) :: u.sim t } rfl ha (m.map Made.π) []).symm
      · rw [law]
        refine (mean_map _ _ _).trans ((mean_fixed g _ D _).trans (Eq.trans ?_ (mean_lawWith_seq _ _ _ _ _).symm))
        exact mean_congr _ fun r _ => fin { u with made := (s, r.1) :: u.made } rfl
          { T with sim := (s, r.1.map Made.plain) :: u.sim t } rfl ha (r.1.map Made.π) r.2
theorem ideal_eq (parts : (ops P).Parts) (B : Adv P RG Prop) (e : E.σ) :
    mean (lawWith (outer E g) (Prod.fst <$> (system P t).ideal true ((system P t).orGuessed (wary B))) e) (fun r => ind r.1) =
      mean (run g (B.serve (step E t) (start e)) []) fun r => ind (r.1.1 ∨ r.1.2.b.stale ∨ r.1.2.Guessed t) := by
  change mean (lawWith (outer E g) (Prod.fst <$> (sys P t).ideal true ((sys P t).orGuessed (wary B))) e) _ = _
  rw [mean_lawWith_map, System.ideal, mean_lawWith_serve, System.orGuessed, mean_lawWith_seq, System.forget, mean_lawWith_serve]
  refine Eq.trans (mean_congr _ fun r _ => ?_) ((ideal_run E t g parts B e fun a L l A =>
    ind (a ∨ ∃ x ∈ L, (x.1, P.S.cut x.2) ∈ A.flatMap ((sys P t).guess l))).trans (mean_congr _ fun r _ => by rw [or_assoc]; rfl))
  simp only [mean_lawWith_call_seq, Common.under, System.idealHost, lawWith_pure, mean_map, mean_pure]; rfl
end Vrf.Vole.Cipher
