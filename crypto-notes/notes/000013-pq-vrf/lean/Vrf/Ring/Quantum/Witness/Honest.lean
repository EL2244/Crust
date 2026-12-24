import Vrf.Ring.Quantum.MainHonest
import Vrf.Ring.Witness.AnyKeyToy
import Vrf.Qrom.Witness.Counted
/-! # Witnesses and broken schemes for parts 3 and 4 against quantum queries -/
noncomputable section
namespace Vrf.Ring.QHonest.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom Vrf.Ring.Scheme Vrf.Ring.Witness
open Quantum (Tabled)
open scoped ENNReal

abbrev St := Stm (List Bool) Unit Bool Bool
/-- The statement, or with `mal` the statement without its message. -/
def norm (mal : Bool) (s : St) : St := if mal then { s with m := false } else s
/-- A key is a public key and a value side by side. The verifier asks an oracle about the statement. With `names` a proof shows the
member's public key, and with `lax` all is accepted. -/
@[reducible] def tape (names lax mal : Bool) : Scheme .none (Bool × Bool) Unit Bool Bool where
  F k a := Calc.pure (a.elim k.1 fun _ => k.2)
  T := lists False
  C := Unit
  Wit := Bool × Bool
  inst _ := Calc.pure ()
  rel s k := k.1 ∈ s.1.root ∧ k.2 = s.1.v
  key := id
  path _ := ()
  wit _ k _ := Calc.pure k
  sound _ _ _ h := ⟨.inr h.1, h.2⟩
  complete _ _ _ _ h h' := ⟨⟨h.resolve_left id, h'⟩, rfl⟩
  Z := St ⊕ Bool × Bool
  Pf := Bool
  G := Bool × Bool
  RZ _ := Bool
  ν _ := .pure false
  Γ := { prove := fun _ k => pure (some (names && k.1)), verify := fun s _ => .ask (.inl (norm mal s.1)) fun b => .ret (lax || b)
         once := False, σ := Unit, start := (), set := fun _ _ => none, simulate := fun _ u => pure (none, u), secret := id
         guess := fun _ _ => [], extract := fun _ _ _ => none }
  fresh := id
  apart _ _ h := congrArg _ h
  unset _ := rfl
  keyOf := id
  guessed _ := rfl
variable {names lax mal nosy : Bool}
/-- The oracle says whether a statement has a witness. -/
def truth : St ⊕ Bool × Bool → Bool := Sum.elim (fun s => decide (s.root ≠ [])) fun _ => false
abbrev env : Env (tape names lax mal).Z (tape names lax mal).RZ := .fixed truth
/-- The simulator makes the oracle accept what it simulated. With `nosy` it shows the result of a test. -/
@[reducible] def sim (nosy : Bool) : (tape names lax mal).Told where
  τ := List St
  start := []
  query u
    | .inl s => .ask (.inl (.inl s)) fun b => .ret (b || decide (s ∈ u))
    | .inr k => if nosy then .ask (.inr (0, k)) fun w => .ret (Option.isSome w) else .ask (.inl (.inr k)) .ret
  simulate s u := pure (some false, norm mal s.1 :: u)
def every : (tape names lax mal).Listed := ⟨some, fun _ _ h _ => by cases h; rfl, fun _ _ => Calc.pure (),
  fun _ _ _ _ h h' => by cases h; exact .inr h'⟩
theorem lifts : (sim (names := names) (lax := lax) (mal := mal) nosy).Lifts := by
  rintro u (s | k)
  · exact ⟨⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl, le_rfl, fun _ => trivial⟩
  · cases nosy
    exacts [⟨⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl, le_rfl, fun _ => trivial⟩, ⟨⟨rfl, le_rfl, fun _ => trivial⟩, rfl, Nat.zero_le _, fun _ => trivial⟩]
theorem tabled : Tabled (env (names := names) (lax := lax) (mal := mal)) all := stillTabled _ _ _ _ fun _ _ _ => ⟨_, rfl⟩
theorem read : (every (names := names) (lax := lax) (mal := mal)).Read :=
  ⟨fun _ _ _ _ h => h.resolve_left id, fun _ _ _ _ _ a b e => by cases a; cases b; exact e⟩

section
variable {Q α σ τ : Type} {R : Q → Type}
theorem abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {Inv : σ → Prop}
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s) ∧ ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) (φ : α → ℝ≥0∞) :
    ∀ s, Inv s → mean (lawWith h p s) (fun r => φ r.1) = mean (lawWith h' p (abs s)) fun r => φ r.1 := by
  induction p with
  | ret a => intro s _; simp [lawWith]
  | draw d k ih => intro s i; simp only [lawWith, mean_bind, ih _ s i]
  | ask x k ih => intro s i; simp only [lawWith, mean_bind, ← (e x s i).1, mean_map]; exact mean_congr _ fun r hr => ih _ _ ((e x s i).2 r hr)
theorem leaves_inv {Q' : Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop}
    (e : ∀ x s, Inv s → Leaves (Inv ·.2) (h x s)) (p : Prog Q R α) : ∀ s, Inv s → Leaves (Inv ·.2) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ i => i
  | draw d k ih => exact fun s i b => ih b s i
  | ask x k ih => exact fun s i => Hop.leaves_bind (e x s i) fun r i => ih r.1 r.2 i
end
theorem answer {G : Type} {RG : G → Type} (E : Env G RG) (z s) :
    ((tape names lax mal).wide E env).answer (.inr z) s = .pure (truth z, s) := PMF.pure_map ..
theorem hides : (sim (names := false) (lax := lax) (mal := mal) false).Hides env fun _ _ _ _ => 0 := fun G RG E B _ _ _ _ _ _ => by
  rw [Told.gap, Env.pr_eq_mean, Env.pr_eq_mean, abs_nonpos_iff, sub_eq_zero]
  congr 2; funext s
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve]
  refine (abs_inv (h := under _ (sim false).host) Prod.snd (Inv := fun u => ∀ s ∈ u.1.1, s.root ≠ []) (fun c u i => ?_) B ind
    (([], []), s) nofun).symm
  rcases c with g | (z | k) | ⟨z, w⟩
  · simp only [under, Told.host, proving, lawWith_map, PMF.map_comp]
    exact ⟨PMF.map_id _, fun r hr => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact i⟩
  · have : under ((tape false lax mal).wide E env).answer (sim false).host (.hash (.inl z)) u = .pure (truth (.inl z), u) := by
      have : (truth (.inl z) || decide (z ∈ u.1.1)) = truth (.inl z) := by by_cases m : z ∈ u.1.1 <;> simp [m, truth, i z]
      have e : (sim false).host (RG := RG) (.hash (.inl z)) u.1 =
        .ask (.inr (.inl z)) fun b : Bool => (.ret (b || decide (z ∈ u.1.1), u.1) : (tape false lax mal).Wide RG _) := rfl
      simp only [under, e, lawWith]
      erw [answer, PMF.pure_bind, PMF.pure_map, this]
    rw [this]
    exact ⟨(PMF.pure_map ..).trans ((lawWith_call ..).trans (answer ..)).symm, fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact i⟩
  · have : under ((tape false lax mal).wide E env).answer (sim false).host (.hash (.inr k)) u = .pure (truth (.inr k), u) := by
      have e : (sim false).host (RG := RG) (.hash (.inr k)) u.1 =
        .ask (.inr (.inr k)) fun b : Bool => (.ret (b, u.1) : (tape false lax mal).Wide RG _) := rfl
      simp only [under, e, lawWith]
      erw [answer, PMF.pure_bind, PMF.pure_map]
    rw [this]
    exact ⟨(PMF.pure_map ..).trans ((lawWith_call ..).trans (answer ..)).symm, fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact i⟩
  · by_cases r : (tape false lax mal).rel (z, ()) w
    · have e : (sim (names := false) (lax := lax) (mal := mal) false).host (RG := RG) (.prove z w) u.1 =
          .ret (some false, norm mal z :: u.1.1, u.1.2 ++ [w]) := if_pos r
      have e' : (tape false lax mal).proving (RG := RG) (.prove z w) = .ret (some false) := if_pos r
      simp only [under, e, e', lawWith, PMF.pure_map, PMF.mem_support_pure_iff, true_and]
      rintro _ rfl
      refine List.forall_mem_cons.2 ⟨?_, i⟩
      cases mal <;> exact List.ne_nil_of_mem r.1
    · have e : (sim (names := false) (lax := lax) (mal := mal) false).host (RG := RG) (.prove z w) u.1 = .ret (none, u.1) := if_neg r
      have e' : (tape false lax mal).proving (RG := RG) (.prove z w) = .ret none := if_neg r
      simp only [under, e, e', lawWith, PMF.pure_map, PMF.mem_support_pure_iff, true_and]
      rintro _ rfl; exact i
theorem sound : (sim (names := names) (lax := false) (mal := false) nosy).Sound env fun _ _ _ _ => 0 := fun G RG E B _ _ _ _ _ _ => by
  rw [Told.lies, Env.pr_eq_mean]
  refine le_of_eq ((ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun s _ => ?_))))
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have i := lawWith_leaves (leaves_inv (h := (sim nosy).bare) (Inv := fun u => u.1 = u.2) (by
    rintro (g | z | ⟨z, w⟩) u i
    exacts [Hop.leaves_map _ fun _ => i, Hop.leaves_map _ fun _ => i, congrArg (z :: ·) i]) B ([], []) rfl) s r hr
  refine (congrArg (mean · _) ((congrArg (PMF.bind · _) (answer ..)).trans (PMF.pure_bind ..))).trans_le ((mean_pure ..).trans_le
    (ind_neg fun ⟨a, b, c⟩ => ?_).le)
  rw [← i] at b
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ (show r.1.1.1.root ≠ [] by simpa [truth, norm, b] using a)
  exact c ⟨(x, _), m, rfl⟩
/-- **The premises hold together,** and a player may query the proof system's oracle in superposition. -/
theorem tape_meets : let S := tape false false false; let T : S.Told := sim false
    T.Lifts ∧ S.Plain ∧ Tabled (env : Env S.Z S.RZ) all ∧ (∀ s π, Law.Calls all (S.Γ.verify s π) 1) ∧ T.Hides env (fun _ _ _ _ => 0) ∧
    T.Sound env (fun _ _ _ _ => 0) ∧ (every : S.Listed).Read ∧ (every : S.Listed).One ∧ S.Costs all 0 0 0 0 ∧
    (every : S.Listed).Honest T env (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) 1 ∧
    let A : (every : S.Listed).Player Bool 1 Prop := fun _ => (· = 0) <$> (Quantum.Wit.deutsch.shadow ()).via fun z : Fin 2 =>
      .ask (.inl (.inl (.inr (.inr (decide (z = 0), true))))) fun b : Bool => .ret (if b then 1 else 0)
    Played Sum.isLeft onHash 1 1 1 0 A ∧ Sends Sum.isLeft A 0 := by
  have v : ∀ s π, Law.Calls all ((tape false false false).Γ.verify s π) 1 := fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  refine ⟨lifts, ⟨fun _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩, tabled, v, hides, sound,
    read, read.one, ⟨fun _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ => trivial⟩,
    honestBound _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨[], (), true, true⟩, true⟩ lifts tabled v hides sound, ?_,
    fun _ => Law.calls_map.2 (calls_via_zero fun _ => ⟨le_rfl, fun _ => trivial⟩)⟩
  refine (plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ (Counted.map (Counted.mono (j := 1 * 1) (h := 1 * 0) (Qrom.Witness.oneQuery.1.via fun _ => ?_)
    le_rfl le_rfl le_rfl le_rfl) _)
  exact ⟨rfl, le_rfl, fun _ => trivial⟩

/-! ## Broken schemes lose -/
theorem across_one {φ : World.none.Ω → (Unit × Bool → Bool) → ℝ≥0∞} (h : ∀ ω H, φ ω H = 1) : across .none φ = 1 := by
  rw [across, show φ = fun _ _ => 1 from funext₂ h]; simp
theorem closed_pr {p : (tape names lax mal).Wide (Outs Unit Bool Bool) Prop} {P : Prop}
    (h : ∀ H, fixed (Math.join (Math.join (World.none.g ()) H) truth) p = .pure P) :
    ((tape names lax mal).wide (outerHash Unit Bool Bool) env).Pr p = if P then 1 else 0 := by
  rw [wide_pr]; simp only [across, h, mean_pure, mean_const]; split <;> simp [ind, *]
abbrev one (m : Bool) : St := ⟨[true], (), m, true⟩
abbrev empty (m : Bool) : St := ⟨[], (), m, true⟩
/-- A proof that shows the public key, and a simulator that shows a test, are told from the prover. -/
theorem zk_controls :
    (sim (names := true) (lax := lax) (mal := mal) false).gap (outerHash Unit Bool Bool) env
      (.ask (.prove (one true) (true, true)) fun π => .ret (π = some true)) = 1 ∧
    (sim (names := false) (lax := lax) (mal := mal) true).gap (outerHash Unit Bool Bool) env
      (.ask (.prove (one true) (true, true)) fun _ => .ask (.hash (.inr (true, true))) fun b : Bool => .ret (b = true)) = 1 := by
  have r {names} : (tape names lax mal).rel (one true, ()) (true, true) := ⟨List.mem_cons_self, rfl⟩
  have prov {names} : (tape names lax mal).proving (RG := Outs Unit Bool Bool) (.prove (one true) (true, true)) = pure (some (names && true)) :=
    if_pos r
  have hos {names nosy} (u) : (sim (names := names) (lax := lax) (mal := mal) nosy).host (RG := Outs Unit Bool Bool)
      (.prove (one true) (true, true)) u = pure (some false, norm mal (one true) :: u.1, u.2 ++ [(true, true)]) := if_pos r
  constructor
  · rw [Told.gap, closed_pr (P := some true = some true) fun H => by rw [Prog.via, prov]; rfl,
      closed_pr (P := some false = some true) fun H => by rw [Prog.serve, hos]; rfl]; simp
  · rw [Told.gap, closed_pr (P := false = true) fun H => by rw [Prog.via, prov]; rfl,
      closed_pr (P := true = true) fun H => ?_]
    · simp
    · rw [Prog.serve, hos]
      exact congrArg (fun w : Option (Bool × Bool) => PMF.pure (w.isSome = true)) (Option.filter_some_pos (by simp))
/-- A verifier that accepts all loses, and so does one that ignores the message, after one simulated proof. -/
theorem ss_controls :
    (sim (names := names) (lax := true) (mal := mal) nosy).lies (outerHash Unit Bool Bool) env (.ret (empty true, true)) = 1 ∧
    (sim (names := names) (lax := false) (mal := true) nosy).lies (outerHash Unit Bool Bool) env
      (.ask (.prove (empty false) ()) fun _ => .ret (empty true, true)) = 1 ∧
    (sim (names := names) (lax := false) (mal := true) nosy).lies (outerHash Unit Bool Bool) env (.ret (empty true, true)) = 0 := by
  have e {names lax mal nosy} (H) (u l : List St) : fixed (Math.join (Math.join (World.none.g ()) H) truth) (do
      let x ← (tape names lax mal).full (RG := Outs Unit Bool Bool) (empty true)
      let ok ← own (((tape names lax mal).Γ.verify x true).via ((sim nosy).ask (fun _ => none) u))
      pure (ok = true ∧ empty true ∉ l ∧ ¬ ∃ w, (tape names lax mal).rel x w)) = .pure ((lax || (truth (.inl (norm mal (empty true))) ||
        decide (norm mal (empty true) ∈ u))) = true ∧ empty true ∉ l ∧ ¬ ∃ w : Bool × Bool, w.1 ∈ ([] : List Bool) ∧ w.2 = true) := rfl
  refine ⟨(closed_pr fun H => e H [] []).trans (if_pos ?_), (closed_pr fun H => e H [empty false] [empty false]).trans (if_pos ?_),
    (closed_pr fun H => e H [] []).trans (if_neg ?_)⟩ <;> simp [norm, truth]
/-- The claim on a ring with the value `v`. -/
abbrev claim (l : List Bool) (m v : Bool) : ((every (names := names) (lax := lax) (mal := mal)).vrf Bool).Claim := (l, (), m, some (v, true))
abbrev asks (pk : Fin 1 → Bool) : (every (names := names) (lax := lax) (mal := mal)).Call' Bool 1 := .inr (.act (.prove 0 [pk 0] () false ()))
theorem real_one {A : (every (names := names) (lax := lax) (mal := mal)).Player Bool 1 Prop}
    (h : ∀ H k, yes every (plain every (realP truth () k) () (vals (tape names lax mal) () k) H) (A fun i => (k i).1) ([], [], ()) = 1) :
    ((every.vrf Bool).system 1 false).real ((tape names lax mal).upon env Bool) A = 1 :=
  (real_eq ..).trans (across_one fun _ H => (mean_congr _ fun k _ => h H k).trans (mean_const ..))
/-- The lax verifier is forged on the empty ring. With keys that have openings the sound scheme is forged and framed,
although both errors of the proof system vanish. So the terms in |K|/|V| are needed. -/
theorem forge_controls :
    (((every (names := false) (lax := true) (mal := false)).vrf Bool).system 1 false).chance ((tape _ _ _).upon env Bool) (every.vrf Bool).forges
      (fun _ => .ret (claim [] true true)) = 1 ∧
    (((every (names := false) (lax := false) (mal := false)).vrf Bool).system 1 false).chance ((tape _ _ _).upon env Bool) (every.vrf Bool).forges
      (fun pk => .ret (claim [pk 0] true true)) = 1 ∧
    (((every (names := false) (lax := false) (mal := false)).vrf Bool).system 1 false).chance ((tape _ _ _).upon env Bool) (every.vrf Bool).frames
      (fun pk => .ask (asks pk) fun r => .ret (0, (), claim [pk 0] true (((r.bind (·.1)).bind id).elim true (·.1)))) = 1 := by
  refine ⟨(forges_eq ..).trans (real_one fun H k => ?_), (forges_eq ..).trans (real_one fun H k => ?_), (frames_eq ..).trans (real_one fun H k => ?_)⟩
  · exact (mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans ((mean_pure ..).trans ((mean_pure ..).trans (ind_pos (by
      simp [Core.System.acts]))))))
  · exact (mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans ((mean_pure ..).trans ((mean_pure ..).trans (ind_pos (by
      simp [Core.System.acts]))))))
  · refine (mean_bind ..).trans ((congrArg (mean · _) ((if_pos List.mem_cons_self).trans ((PMF.map_comp ..).trans (PMF.pure_map ..)))).trans ?_)
    exact (mean_pure ..).trans ((mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans ((mean_pure ..).trans ((mean_bind ..).trans
      ((mean_pure ..).trans ((mean_pure ..).trans (ind_pos (by simp [Core.System.acts, vals])))))))))
/-- A proof that names its member loses the game of part 3 by 1/2. -/
theorem blind_control : Core.Ring.Blind.delta ((tape true false false).upon env Bool) (every.told (sim false) Bool 1) (unif Bool)
    (fun pk => .ask (asks pk) fun r => .ret (((r.bind (·.1)).bind id).map (·.2) = some (pk 0))) = 1 / 2 := by
  rw [Core.Ring.Blind.delta, real_one fun H k => ?_, told_eq _ _ _ _ lifts]
  · have key (b : Unit × Bool → Bool) (y : Fin 1 × Unit → Bool) (t : Unit × Bool → Bool) : mean (unif (Fin 1 → Bool)) (fun pk => yes (every (names := true) (lax := false) (mal := false))
        (model every (idealP truth (sim false) ()) () pk (fun e => t (e.2, y e)) y (written (fun e => t (e.2, y e)) y b))
        (.ask (asks pk) fun r => .ret (((r.bind (·.1)).bind id).map (·.2) = some (pk 0))) ([], [], [], [])) = 2⁻¹ := by
      refine (mean_congr _ (g' := fun pk => ind (pk 0 = false)) fun pk _ => ?_).trans ?_
      · refine (mean_bind ..).trans ((congrArg (mean · _) ((if_pos List.mem_cons_self).trans ((PMF.map_comp ..).trans (PMF.pure_map ..)))).trans ?_)
        exact (mean_pure ..).trans ((mean_pure ..).trans (congrArg _ (propext ⟨fun e => (Option.some.inj e).symm, fun e => congrArg some e.symm⟩)))
      · rw [mean_unif_at (0 : Fin 1) fun v => ind (v = false)]; simp only [mean_ind_eq, unif_apply]; simp
    erw [across, funext fun _ => congrArg _ (funext fun b => congrArg _ (funext fun y => congrArg _ (funext (key b y))))]
    simp only [mean_const]; norm_num
  · refine (mean_bind ..).trans ((congrArg (mean · _) ((if_pos List.mem_cons_self).trans ((PMF.map_comp ..).trans (PMF.pure_map ..)))).trans ?_)
    exact (mean_pure ..).trans ((mean_pure ..).trans (ind_pos rfl))
/-- The liar of a forger on the lax verifier wins. A teller whose simulator shows a test at a member's key tells the two worlds apart. -/
theorem wrapper_controls :
    (sim (names := false) (lax := true) (mal := false) false).lies (outerHash Unit Bool Bool) env
      (every.forger (U := 1) (one true, true) id fun _ => .ret (claim [] true true)) = 1 ∧
    tell (tape false false false).F (Core.beside env (outerHash Unit Bool Bool)) ((every (names := false) (lax := false) (mal := false)).teller (U := 1) (sim true) fun pk =>
      .ask (asks pk) fun r => .ask (.inl (.inl (.inr (.inr (pk 0, ((r.bind (·.1)).bind id).elim true (·.1)))))) fun b : Bool => .ret (b = true)) = 1 := by
  constructor
  · refine (lies_eq _ _ _ lifts ..).trans (across_one fun _ H => (mean_congr _ fun f _ => ?_).trans (mean_const ..))
    exact (mean_pure ..).trans ((mean_pure ..).trans (ind_pos ⟨rfl, nofun, fun ⟨_, h, _⟩ => nomatch h⟩))
  · rw [tell, (tellReal_eq _ _ _ _ lifts).trans (across_one fun _ H => (mean_congr _ fun k _ => ?_).trans (mean_const ..)), tellIdeal_eq _ _ _ _ lifts,
      across, funext fun _ => congrArg _ (funext fun H => le_zero_iff.1 (mean_le _ fun f _ => ?_))]
    · simp
    · refine le_of_eq ((mean_bind ..).trans ((congrArg (mean · _) ((if_pos List.mem_cons_self).trans
        ((PMF.map_comp ..).trans (PMF.pure_map ..)))).trans ((mean_pure ..).trans ?_)))
      refine (mean_bind ..).trans ((mean_pure ..).trans ((mean_pure ..).trans (ind_neg ?_)))
      exact Bool.false_ne_true
    · refine (mean_bind ..).trans ((congrArg (mean · _) ((if_pos List.mem_cons_self).trans ((congrArg (PMF.map _) (dif_pos rfl)).trans
        ((PMF.map_comp ..).trans (PMF.pure_map ..))))).trans ((mean_pure ..).trans ?_))
      refine (mean_bind ..).trans ((mean_pure ..).trans ((mean_pure ..).trans (ind_pos ?_)))
      show (Option.filter (fun w => @decide (w = k 0) (propDecidable _)) (some (k 0))).isSome = true
      simp
end Vrf.Ring.QHonest.Witness
