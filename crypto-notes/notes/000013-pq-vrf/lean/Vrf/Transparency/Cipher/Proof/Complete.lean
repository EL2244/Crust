import Vrf.Transparency.Cipher.Statement.More
import Vrf.Transparency.Cipher.Proof.Hides
import Vrf.Transparency.Cipher.Proof.Join
import Vrf.Transparency.Main.Directory
/-! Completeness on the cipher. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Common.Subgaussian Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Function Ctr
open scoped ENNReal
namespace Ctr
variable {G C Z Ω α : Type} {RG : G → Type} {VC : C → Type} {V : Z → Type}
theorem mix_table (μ : PMF Ω) (t : Ω → (c : C) → VC c) (X : Env Z V) : Mix (Core.beside (Core.table μ t) X) μ X fun w => Math.fill (t w) :=
  fun α p φ => by
  rw [Core.Proof.law_swap, Qrom.law_beside, mean_bind]
  refine congrArg _ (funext fun w => congrArg (fun q => mean (X.law q) φ) ?_)
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => rcases x with x | x; exacts [ih _, congrArg (Prog.ask x) (funext ih)]
def held (S : Set Z) (m : (z : Z) → V z) (z : Z) : Prog Z V (V z) := if z ∈ S then call z else pure (m z)
def heldLaw (ν : (z : Z) → PMF (V z)) (S : Set Z) (m : (z : Z) → V z) (z : Z) : PMF (V z) := if z ∈ S then ν z else .pure (m z)
theorem law_held [Fintype Z] (ν : (z : Z) → PMF (V z)) (S : Set Z) (m) (α : Type) (p : Prog Z V α) :
    (Env.random ν).law (p.via (held S m)) = (Env.random (heldLaw ν S m)).law p := by
  have : heldLaw ν S m = fun z => (ν z).map fun v => if z ∈ S then v else m z := funext fun z => by
    unfold heldLaw; split; exacts [(PMF.map_id _).symm, (PMF.map_const ..).symm]
  rw [Env.law_random, Env.law_random, Tape.lazy_eq_pi, Tape.lazy_eq_pi, this, pi_map, PMF.bind_map]
  refine congrArg _ (funext fun g => Math.fixed_via _ _ _ (fun z => ?_) p)
  unfold held; split <;> simp [*]
theorem complete_at {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e : X.Tops ≃ T.Tops}
    {C : X.Chain R} {sa co short} (hT : T.Correct short)
    (qT : ∀ σ a δ, (T.grow σ a δ).Calls (·.digest.isSome) 0) (hC : C.Known) (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {St W K : Type}
    {U : Outer R St W K} (hU : U.Honest) (hK : U.Carries) (F once t) [Fintype (Pt R X)] (A : Set (Pt R X)) (m : (z : Pt R X) → z.Ans) (hA : ∀ z, z.trial.isSome → z ∈ A) :
    ((hashed T e C sa co).system F U once t).Complete (heldLaw Pt.law A m) fun q => (q + 1) *
      (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) ^ X.counters := by
  intro G RG E B q hB
  obtain ⟨hP, hQ, d, n, hd⟩ := hC.facts
  have hO : (hashed T e C sa co).Plain := hashed_plain hP
  set p : ℝ := 1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal) with hp
  have p0 : 0 ≤ p := invalid_nonneg short
  let bad := fun h => allOf (miss R (X := X) short h) (List.finRange _)
  have loc : ∀ h, (bad h).Calls (fun z => z.digest ≠ some h) 0 := fun h =>
    calls_allOf fun i _ => calls_miss (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial])
  have same (h i) : odds (heldLaw Pt.law A m) (miss R short h i) (fun _ => none) = odds Pt.law (miss R short h i) fun _ => none := by
    have o (ν) (q : Run X R Prop) : odds ν q (fun _ => none) = mean ((Env.random ν).law q) ind := by
      rw [Env.mean_law]; exact (mean_pure ..).symm
    rw [o, o, ← law_held]
    simp only [miss, lastCall, at', via_map, via_bind, via_call, via_ite, via_pure, held, hA (.grind h i) rfl, hA (.delta h i) rfl, if_true]
  have rare : ∀ h, odds (heldLaw Pt.law A m) (bad h) (fun _ => none) ≤ .ofReal p ^ X.counters := fun h => by
    rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial]))
      (List.nodup_finRange _)]
    simp only [same, odds_miss, ← hp]
    simp
  have quiet := hashed_quiet (e := e) (sa := sa) (co := co) qT hQ U
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow p0, ← Nat.cast_succ, ENNReal.ofReal_natCast]
  exact (Ops.complete_rom hT hO (accepted _ _ _ _ _ _ hS hR hT hO) hU hK _ loc rare
    (fun h => noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _) d
    (fun g h st => (val_allOf ..).2 fun i _ => by rw [miss, val_map]; exact hd h i ▸ st (i.cast n)) (fun s w => (quiet s w).law) F once t E hB).trans
    (by gcongr; exact min_le_left ..)
theorem complete_grown (F : Ciphered) [Fintype F.Pts] (sh) {St W K P : Type} {rel : St → W → Prop} (Γ : System rel F.Ans P K) {ε}
    (H : ∀ m : (z : F.Pts) → z.Ans, Γ.Complete (heldLaw Pt.law {c | treeAt F c = false} m) ε) (E : Env G RG) (B q)
    (hB : Law.Calls Sum.isRight B q) :
    (bare rel (fun s w => (Γ.prove s w).via (growAt F sh)) fun s π => (Γ.verify s π).via (growAt F sh)).incomplete
      (Core.beside E (Core.beside (Core.idealCipher (F.Seed × F.A) F.Seed) (.random Pt.law))) B ≤ ε q := by
  refine ((mix_table _ _ _).beside E).le fun u => ((mix_mask Pt.law {c | treeAt F c = false}).beside E).le fun g => ?_
  let t : (c : Cp F) → F.Seed := fun x => Core.both (u x.1) x.2
  let m (c : F.Pts) : c.Ans := val (Math.join t g) (growAt F sh c)
  have a (c) : ((growAt F sh c).via (Math.fill t)).via (mask F g) = held {c | treeAt F c = false} m c := by
    cases c with
    | node => exact (if_neg (by simp [treeAt])).symm
    | leaf σ i j s =>
      refine .trans ?_ (if_neg (by simp [treeAt])).symm
      simp only [m, growAt, val_map, val_all]
      simp only [via_map, Vole.all, via_each, encAt, via_call, Math.fill, via_pure, each_pure, map_pure, Equiv.symm_apply_apply]
      rfl
    | _ => exact ((via_call ..).trans (mask_off F (by simp [treeAt]))).trans (if_pos rfl).symm
  have b (c) : (mask F g c).via (held {c | treeAt F c = false} m) = mask F g c := by
    by_cases h : treeAt F c
    · rw [mask_on F h]; rfl
    · rw [mask_off F h, via_call]; exact if_pos (by simpa using h)
  let B' := (B.via (onRight (Math.fill t))).via (onRight (mask F g))
  have c : Law.Calls Sum.isRight B' q := by
    refine calls_via_one (fun x => ?_) (calls_via_one (o' := Sum.isRight) (fun x => ?_) hB)
    · rcases x with x | x; exact ⟨le_rfl, fun _ => trivial⟩
      simp only [onRight, mask]; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · rcases x with x | x | x; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  refine le_of_eq_of_le ?_ (H m G RG E B' q c)
  rw [System.incomplete, Env.Pr, Env.Pr, rom_law, ← Math.law_beside]
  rw [← beside_via (law_held Pt.law {c | treeAt F c = false} m)]
  refine congrArg (fun p => ((Core.beside E (.random Pt.law)).law p True).toReal) (?_ : (Prog.via (onRight (Math.fill t)) _).via (onRight (mask F g)) = _)
  have e : B'.via (onRight (held {c | treeAt F c = false} m)) = B' := by
    refine (via_via ..).trans (congrArg (Prog.via · _) (funext fun x => ?_))
    rcases x with x | x; rfl
    exact (own_onRight ..).trans (congrArg own (b x))
  have a' {β} (p : Prog _ F.Ans β) : ((p.via (growAt F sh)).via (Math.fill t)).via (mask F g) = p.via (held {c | treeAt F c = false} m) := by
    rw [via_via _ _ p, via_via _ _ p]; exact congrArg (Prog.via · p) (funext a)
  simp only [via_bind, own_onRight, via_pure, e, bare, a']
  refine bind_congr fun x => congrArg (· >>= _) (congrArg own (bind_congr fun π => ?_))
  cases π; exacts [rfl, a' _]
end Ctr
theorem Part.complete {S W C I G : Type} {VC : C → Type} {RG : G → Type} {rel : S → W → Prop} [Fintype I] [Nonempty W] (A : I → Part rel VC)
    (X : Env C VC) (E : Env G RG) {q} {ε : I → ℝ}
    (H : ∀ i B, Law.Calls Sum.isRight B q → (A i).Γ.incomplete (Core.beside E ((A i).alone X)) B ≤ ε i) {B}
    (l : Leaves (fun x : S × W => ∃ i t, (A i).claim t = x.1) B) (c : Law.Calls Sum.isRight B q) :
    (Part.system A).incomplete (Core.beside E (Part.env A X)) B ≤ ∑ i, ε i := by
  have ne (i) : Nonempty (A i).St := (A i).ne.map (·.1)
  let out (i) (x : S × W) : (A i).St × W := (((Part.spot A x.1).bind (pick i)).map fun t => (t, (A i).turn t x.2)).getD (Classical.arbitrary _)
  let run (x : S × W) : World RG (Part.Ans A) Bool := own ((Part.system A).prove x.1 x.2 >>= fun π => π.elim (pure false) ((Part.system A).verify x.1))
  let ev (i) : World RG (Part.Ans A) Prop := B >>= fun x => run x >>= fun ok => pure ((rel x.1 x.2 ∧ ok = false) ∧ (Part.spot A x.1).map (·.1) = some i)
  have split : (Part.system A).incomplete (Core.beside E (Part.env A X)) B ≤ ∑ i, (Core.beside E (Part.env A X)).Pr (ev i) := by
    rw [System.incomplete, bind_congr_leaves l (g := fun x => run x >>= fun ok => pure ((rel x.1 x.2 ∧ ok = false) ∧ (Part.spot A x.1).isSome))
      fun x ⟨i, t, e⟩ => by rw [Part.spot, dif_pos ⟨⟨i, t⟩, e⟩]; simp only [run, Option.isSome_some, and_true]]
    simp only [pr_mean]
    have n (p : PMF Prop) : mean p ind ≠ ⊤ := mean_ind_ne_top _ id
    rw [← ENNReal.toReal_sum fun i _ => n _]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => n _) ?_
    simp only [ev, Env.mean_law, bind_eq, lawWith_bind, Common.mean_bind, ← mean_sum]
    refine mean_mono _ fun s _ => mean_mono _ fun x _ => mean_mono _ fun r _ => ?_
    simp only [pure, lawWith, mean_pure]
    cases e : Part.spot A x.1.1 with
    | none => simp
    | some y => exact le_trans (by simp) (Finset.single_le_sum (f := fun i => ind (_ ∧ Option.map (·.1) (some y) = some i))
        (fun _ _ => zero_le) (Finset.mem_univ y.1))
  refine split.trans (Finset.sum_le_sum fun i _ => (Part.mix A i X E).le fun g => ?_)
  refine le_trans ?_ (H i (out i <$> B.via (onRight (Part.dn A i g))) (lawCalls_map _ (calls_via_one (fun x => ?_) c)))
  · rw [System.incomplete, bind_map_left]
    simp only [ev, run, via_bind, own_onRight, via_pure]
    refine Vole.pr_bind_mono _ _ fun ⟨s, w⟩ u => ?_
    by_cases e : (Part.spot A s).map (·.1) = some i
    · obtain ⟨⟨i', t⟩, e', rfl : i' = i⟩ := Option.map_eq_some_iff.1 e
      have r : rel s w ↔ (A i').r t ((A i').turn t w) := Part.claim_spot A e' ▸ ((A i').iff t w).symm
      simp only [out, Part.system, bare, e', pick, dif_pos, Option.elim_some, Option.bind_some, Option.map_some, Option.getD_some, via_map,
        Part.up_self, bind_map_left, and_true, r]
      refine le_of_eq (congrArg (fun p => mean (lawWith _ (own (_ >>= p) >>= _) u) _) (funext fun π => ?_))
      cases π; rfl
      simp only [Option.map_some, Option.elim_some, dif_pos, Part.up_self]
    · simp only [bind_eq, lawWith_bind, Common.mean_bind]
      exact (le_of_eq (by simp [e, lawWith, pure])).trans zero_le
  · rcases x with x | x | ⟨j, z⟩
    iterate 2 exact ⟨le_rfl, fun _ => trivial⟩
    by_cases h : j = i
    · subst h; simp only [onRight, Part.down_self]; exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [onRight, Part.down_other A h]; trivial
theorem cipherComplete : CipherComplete := fun F K Key Pub U Y S I _ C e rel J a G RG E B q p _ l c => by
  refine (Part.complete _ _ E (ε := fun _ => (q + 1) * F.faker.stuck) (fun i B c => ?_) l c).trans_eq (by simp)
  let _ := (a i).fin; let _ := (a i).ne
  let Y := (a i).Y; let u := use F e (J i)
  have := @complete_grown G RG Y.form Y.points (fun σ => ((), σ.2)) _ _ _ _ _ (Y.form.ops.system Y.form.faker u.outer False 0) _
    (fun m => @complete_at _ _ _ _ _ _ _ _ _ (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _)
      (fun _ _ _ => quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ =>
        quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ => trivial) (.inr ⟨_, rfl⟩) p.exact
      ((((J i).live F).fit e p.two).graded p) _ _ _ _ (Use.honest' u) (Use.carries u) _ _ _ Y.points _ m
      fun z h => by cases z <;> first | rfl | cases h) E B q c
  rw [← Y.grow_eq] at this
  refine le_of_eq_of_le ?_ (this.trans_eq (by rw [stuck F]; rfl))
  refine (Prog.Same.right _ fun x => .left (.via (?_ : Prog.Same _ _) _) _).pr _
  refine (Prog.Same.left (Prog.Same.via (Prog.Same.sample_pure ((blank u).str x.1 x.2, (blank u).say x.1 x.2)
    fun y => Y.form.ops.prove (x.1, y.2) y.1).symm _) _).trans (.right _ fun π => .of_eq ?_)
  cases π; rfl
  exact congrArg (Prog.via Y.grow) (if_pos trivial).symm
end Vrf.Transparency.Post
