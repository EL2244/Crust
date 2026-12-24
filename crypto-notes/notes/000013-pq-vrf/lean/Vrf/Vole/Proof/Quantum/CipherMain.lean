import Vrf.Vole.Proof.Quantum.CipherCrowd
import Vrf.Vole.Proof.Quantum.Forms
import Vrf.Vole.Statement.CipherEndings
/-! # Zero knowledge on the cipher holds -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Qrom Late Nizk Fintype
open scoped ENNReal
attribute [local implicit_reducible] hashed hashedFaker
theorem calls_of {Q α : Type} {R : Q → Type} {o o' : Q → Bool} {p : Prog Q R α} {n} (h : Law.Calls o p n) (e : ∀ c, o c = o' c) :
    Law.Calls o' p n := funext e ▸ h
theorem Kit.keyed_fresh {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} (κ : Kit R X ζ) (e : κ.co = .fresh) (w k) :
    κ.keyedBy w k = κ.fresh w := by
  have un : (unif (X.Tops × (S.Mask → Bits S.Spare))).map (Prod.map κ.e id) = unif κ.Coin := unif_map_equiv (κ.e.prodCongr (.refl _))
  simp only [keyedBy, fresh, coinLaw, e, Coins.rekey, ← un]
  refine congrArg _ (funext fun g => funext fun s => funext fun σ => funext fun r => ?_)
  erw [fixed_map, e, Math.fixed_sample]
theorem desk_remember {G Z St P K α : Type} {RG : G → Type} {V : Z → Type} (side : Table RG) (g : Table V) (f : St → PMF (Out V P K))
    (p : Asker RG V St Unit P α) (φ : α → ℝ≥0∞) : mean (lawWith (desk side False g f) (Prod.fst <$> p.serve remember []) []) (fun r => φ r.1) =
      mean (lawWith (desk side True g f) p []) fun r => φ r.1 := by
  rw [mean_lawWith_map, mean_lawWith_serve]
  have step (s v) (l : Book V St P K) : desk side False g f (.prove s v) l = (f s).map fun r => (r.reply, (s, r) :: l) := by
    simp only [desk]; rw [List.find?_eq_none.2 (by simp)]
  refine through Prod.snd (Inv := fun u => u.1 = u.2.map fun y => (y.1, y.2.reply)) (fun x u i r hr => ?_) (fun x u i ψ => ?_) p
    (fun r => φ r.1) ([], []) rfl
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases x with
    | prove s v =>
      simp only [remember] at ha
      cases e : u.1.find? fun y => decide (y.1 = s) <;> rw [e] at ha
      · obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
        rw [lawWith_call, step] at hb
        obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
        exact congrArg _ i
      · obtain rfl := mem_lawWith_pure.1 ha; exact i
    | _ =>
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ((lawWith_call ..) ▸ hb); exact i
  · obtain ⟨c, l⟩ := u
    obtain rfl : c = l.map fun y => (y.1, y.2.reply) := i
    cases x with
    | prove s v =>
      rw [desk]
      simp only [Common.under, remember, List.find?_map, comp_def, true_and, mean_map]
      cases l.find? fun y => decide (y.1 = s)
      · simp only [Option.map_none, Option.elim_none, mean_lawWith_map, lawWith_call, step, mean_map]
      · simp [lawWith_ret]
    | _ => simp [Common.under, remember, desk, mean_map, mean_lawWith_map, lawWith_call]
namespace CipherTree
variable {F : CipherTree} [Fintype F.Pts] {G : Type} {RG : G → Type}
/-- The law of the merged table. -/
def point (sh : F.Salts) (E : F.Cip) : (z : F.Pts) → F.Ans z → F.Ans z
  | .node σ p s, _ => (F.out E (sh σ) s (.inl (p, false)), F.out E (sh σ) s (.inl (p, true)))
  | .leaf σ i j s, _ => F.cut i fun n => F.out E (sh σ) s (.inr (⟨i, j⟩, n))
  | _, v => v
def laws (sh : F.Salts) (E : F.Cip) (z : F.Pts) : PMF (F.Ans z) := z.law.map (point sh E z)
theorem mean_laws (sh E φ) : mean (pi (laws (F := F) sh E)) φ = mean (pi Pt.law) fun g => φ (F.merge sh E g) := by
  rw [show pi (laws sh E) = _ from pi_map _ _, mean_map]
  exact congrArg _ (funext fun g => congrArg φ (funext fun z => by cases z <;> rfl))
omit [Fintype F.Pts] in
theorem laws_off (sh E) (z : F.Pts) (h : ¬ ∃ σ, z.isTree σ) : laws sh E z = z.law := by
  cases z <;> first | exact PMF.map_id _ | exact (h ⟨_, rfl⟩).elim
variable [F.Way]
omit [Fintype F.Pts] in
theorem lost_once {G : Type} {RG : G → Type} (side : Table RG) (τ) {p : Asker RG F.Ans F.R.St Unit (Proof F.kit.O) Prop} {n : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hn : Law.Calls proves p n) {wit f} (key : ∀ g s σ r, ∀ y ∈ (f g s σ r).support, Out.key y = some σ)
    (flag : ∀ g s σ r, mean (f g s σ r) (fun y => ind y.flag) ≤ .ofReal η) : lost (play side True τ (F.kit.serving wit f) p) ≤ n * η := by
  simpa using spoils _ _ _ _ _ _ RG _ side True τ (F.kit.serving wit f) p n η 0 hη le_rfl (by convert hn using 2 with c)
    (fun g s => by
      rw [Kit.serving, mean_bind]
      refine mean_le _ fun y _ => ?_
      rcases y with _ | y
      exacts [by simp [ind], flag ..]) fun g s l new old => mean_le _ fun y hy => (ind_neg fun ⟨σ, a, y', m, b⟩ => by
      obtain ⟨r, e⟩ := Kit.serving_key key hy a
      obtain ⟨r', e'⟩ := Kit.serving_key key (old y' m) b
      rw [salt_eq] at e e'
      exact new trivial y' m (Prod.mk.inj (F.name.injective (e'.trans e.symm))).1).trans_le zero_le
variable (fine : F.Fine) (side : Table RG) (wit : Wits (S := F.S) F.R RG) (hw : wit.Valid) {p : F.Pl RG (Proof F.kit.O) Prop} {j q d h n : ℕ}
  (hp : Vole.Plays j q d h n p) (D : F.Salts) (E : F.Cip)
omit [F.Way] in
abbrev game {P : Type} {p : F.Pl RG P Prop} (f : F.Tb → F.R.St → PMF (F.Out' P)) := play (Math.join side (F.extra D E)) True (pi (laws (F.sh D) E)) f (p.via F.split)
include fine hp in
theorem first_step {slot cm} (ru : F.kit.Runs slot cm) (w0) : |won (game side D E (p := p) (F.kit.fresh w0)) - won (game side D E (p := p) (F.kit.mid w0))| ≤
    2 * (√(Core.work (j * q) d h * (16 / card F.Seed ^ 2)) + (ind (¬ F.Good E)).toReal) := by
  have ps := plays_split side hp
  have a := Kit.slice_step (κ := F.kit) (K := F.marks.keys) (wit := w0) Fix.ok ru (tag_inj fine.2.2.2.2) (laws_off (F.sh D) E)
    (Math.join side (F.extra D E)) True (by positivity) ps.1
  have b := lost_once (Math.join side (F.extra D E)) (pi (laws (F.sh D) E)) le_rfl (n := n) (p := p.via F.split) (calls_of ps.2 fun c => by cases c <;> rfl) (wit := w0) (f := fun g s σ r => (unif F.kit.T.Tops).bind fun a =>
    ((F.kit.slices F.marks.keys w0 slot cm).anew (laws (F.sh D) E) F.kit.plainK σ r s a g).map fun y => ⟨y.1, some σ, y.2, False⟩)
    (fun g s σ r y hy => by
      obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl) fun _ _ _ _ => by simp [mean_map]
  have c : mean (pi (laws (F.sh D) E)) (fun g => ind (¬ F.marks.keys.good g)) ≤ ind (¬ F.Good E) := by
    rw [mean_laws]; exact mean_le _ fun g _ => ind_mono fun n h => n fun σ => h _
  have c' := ENNReal.toReal_mono (ind_ne_top _) c
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [mul_zero] at b
  exact (add_le_add (add_le_add le_rfl c') b).trans_eq (add_zero _)
omit [Fintype F.Pts] [F.Way] in
include hw in
theorem wit_ok : Wits.Valid (S := F.S) (fun s => (Core.left (wit s) : Prog _ (Two RG F.MoreAns) _)) ∧ ∀ s,
    val (Math.join side (F.extra D E)) (Core.left (wit s)) = val side (wit s) :=
  ⟨fun s => ⟨noDraw_via (fun _ => noDraw_call _) (hw s).1, leaves_via (hw s).2 _⟩, fun s => val_via ..⟩
include hw hp in
theorem sim_step : |(mean (pi Pt.law) fun g => mean (fixed (Math.join (Math.join side (F.extra D E)) g) ((((hashedTells F.kit.F
    ⟨fun _ _ => none, fun _ _ _ => none⟩).simulate True (p.via F.split)).via (Wits.answer fun s => Core.left (wit s))).via F.route)) ind).toReal -
      won (game side D E (p := p) (F.kit.simulated fun s => val side (wit s)))| ≤ n * F.kit.F.stuck := by
  have a := Kit.sim_desk (κ := F.kit) Fix.ok (Whole.paths_afterAny _ _) True (pi (laws (F.sh D) E)) (Math.join side (F.extra D E)) _
    (wit_ok side wit hw D E).1 (p.via F.split)
  simp only [(wit_ok side wit hw D E).2, mean_laws] at a
  simp only [fixed_route]
  refine a.trans (lost_once (η := F.kit.F.stuck) _ _ ENNReal.toReal_nonneg (calls_of (plays_split side hp).2 fun c => by cases c <;> rfl) (fun g s σ r y hy => ?_) fun g s σ r => ?_)
  · obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  · rw [← show _ = ENNReal.ofReal F.kit.F.stuck from F.kit.stuck_eq, Kit.mean_drawn, mean_map, Kit.keepLaw_eq, mean_bind]
    refine mean_mono _ fun P _ => ?_
    cases F.kit.found P <;> simp [Kit.outOf, mean_map]
include fine hw hp in
theorem real_step {U : Type} [Fintype U] (owner : F.R.St → U) (keep : Bool)
    (hk : (keep = false ∧ F.co matches .keyed ..) ∨ keep = true ∧ F.co = .fresh) :
    |(mean (pi Pt.law) fun g => mean (fixed (Math.join (Math.join side (F.extra D E)) g) ((do
        let κ ← sample (unif (U → F.z.Key))
        (if keep then Prod.fst <$> (p.via F.split).serve remember [] else p.via F.split).via
          (proving (fun s => Core.left (wit s)) fun x => (Way.ζ (F := F)).rekeyed (κ (owner x.1)) x)).via F.route)) ind).toReal -
      won (game side D E (p := p) (F.kit.fresh fun s => val side (wit s)))| ≤ √(Core.work (j * q) d h * F.co.load) := by
  have r (g) (k : U → F.z.Key) (P) := Kit.real_desk (κ := F.kit) Fix.ok (Math.join side (F.extra D E)) _ (wit_ok side wit hw D E).1 (fun s => k (owner s)) g P
  simp only [(wit_ok side wit hw D E).2] at r
  simp only [fixed_route, fixed_bind, Math.fixed_sample, mean_bind]
  rw [← mean_laws (F.sh D) E fun g => mean (unif (U → F.z.Key)) fun κ => mean (fixed (Math.join (Math.join side (F.extra D E)) g)
    ((if keep then Prod.fst <$> (p.via F.split).serve remember [] else p.via F.split).via
      (proving (fun s => Core.left (wit s)) fun x => (Way.ζ (F := F)).rekeyed (κ (owner x.1)) x))) ind, mean_comm]
  obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := hk
  · have o : F.co.once = True := by revert e; cases F.co <;> simp [Coins.once]
    have := Kit.key_step (κ := F.kit) Fix.ok keyed fine.2.2.2.1 (ν := laws (F.sh D) E)
      (fun _ _ => laws_off _ _ _ nofun) owner (Math.join side (F.extra D E)) (fun s => val side (wit s)) _ (plays_split side hp).1
    erw [o] at this r
    refine le_of_eq_of_le (congrArg (|· - _|) ?_) this
    simp only [won, play, mean_bind]
    exact congrArg _ (congrArg _ (funext fun k => congrArg _ (funext fun g => r g k _)))
  · have o : F.co.once = False := by rw [e]; rfl
    erw [o] at r
    refine le_of_eq_of_le (abs_eq_zero.2 (sub_eq_zero.2 (congrArg _ ((congrArg _ (funext fun κ => ?_)).trans (mean_const ..)))))
      (Real.sqrt_nonneg _)
    refine Eq.trans ?_ (mean_bind ..).symm
    exact congrArg _ (funext fun g => (r g κ _).trans ((desk_remember _ _ _ _ ind).trans (by rw [F.kit.keyed_fresh e])))
theorem second_step [Fintype F.P] {P : Type} {p : F.Pl RG P Prop} (hp : Vole.Plays j q d h n p) (μ) (k : F.Tb → F.Kers P) (ag : ∀ g, (k g).Agree)
    {mid sim} (hm : ∀ D E g s, Fix.mids ⟨μ, D, g, k g⟩ E s = mid (F.merge (F.sh D) E g) s)
    (hs : ∀ D E g s, Fix.sims ⟨μ, D, g, k g⟩ E s = sim (F.merge (F.sh D) E g) s) {crowd : ℝ} (h0 : 0 ≤ crowd)
    (hc : ∀ E g, (mean (unif F.Salts) fun D => mean (lawWith (counter side True (·.1.reply) (Fix.look ⟨μ, D, g, k g⟩ E)
      (Fix.fresh ⟨μ, D, g, k g⟩ E)) p []) fun r => ind (Fix.Crowd _ r.2)) ≤ .ofReal crowd) :
    let μ' (f) := (unif F.Salts).bind fun D => (unif F.Cip).bind fun E => game side D E (p := p) f
    |won (μ' mid) - won (μ' sim)| ≤
      √(Core.work (j * q) d h * F.load μ) + n * (F.clash μ + F.kit.F.stuck) + (F.h * n).choose (μ + 1) / card F.Seed ^ μ + crowd := by
  intro μ'
  let x (D g) : Fix F P := ⟨μ, D, g, k g⟩
  have e (f) (out : Prop → Prop) : mean (μ' f) (fun r => ind (out r.1)) = mean (unif F.Salts) fun D => mean (pi Pt.law) fun g => mean (unif F.Cip) fun E =>
      mean ((x D g).seen side p (fun E => f (F.merge (F.sh D) E g)) E) fun r => ind (out r.1) := by
    simp only [μ', game, play, mean_bind, mean_laws]
    refine congrArg _ (funext fun D => (mean_comm ..).trans (congrArg _ (funext fun g => congrArg _ (funext fun E => ?_))))
    erw [desk_split]; rfl
  have c0 : 0 ≤ F.clash μ := by unfold clash load; positivity
  have s0 : 0 ≤ F.kit.F.stuck := ENNReal.toReal_nonneg
  have N : (0 : ℝ) < card F.Seed := by exact_mod_cast card_pos
  refine (gap_le _ _ (e := .ofReal _) ENNReal.ofReal_ne_top fun out => ?_).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [e, e, ENNReal.ofReal_add (by positivity) h0, ← add_assoc]
  simp only [← funext (hm _ _ _), ← funext (hs _ _ _)]
  refine (mean_mono _ fun D _ => mean_mono _ fun g _ => by
    simpa only [mean_unif_any _ inferInstance] using Fix.step_le (x := x D g) side (ag g) hp out).trans ?_
  simp only [mean_add, show ∀ D g, (x D g).μ = μ from fun _ _ => rfl, mean_const]
  refine add_le_add (add_le_add le_rfl (le_of_eq ?_)) ?_
  · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add c0 s0, ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow N.le, ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.inv_pow]
  · rw [mean_comm]
    refine mean_le _ fun g _ => ?_
    simp only [Fix.crowd]
    rw [mean_comm]
    exact mean_le _ fun E _ => hc E g
end CipherTree
theorem mix_le {Ω : Type} (μ : PMF Ω) {f g b : Ω → ℝ≥0∞} (hf : ∀ ω, f ω ≤ 1) (hg : ∀ ω, g ω ≤ 1) (hb : ∀ ω, b ω ≤ 1) {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (h : ∀ ω, |(f ω).toReal - (g ω).toReal| ≤ c + k * (b ω).toReal) : |(mean μ f).toReal - (mean μ g).toReal| ≤ c + k * (mean μ b).toReal := by
  have ne {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have one {f g : Ω → ℝ≥0∞} (hf : ∀ ω, f ω ≤ 1) (hg : ∀ ω, g ω ≤ 1) (h : ∀ ω, (f ω).toReal - (g ω).toReal ≤ c + k * (b ω).toReal) :
      mean μ f ≤ mean μ g + (.ofReal c + .ofReal k * mean μ b) := by
    rw [← mean_mul, ← mean_const μ (ENNReal.ofReal c), ← mean_add, ← mean_add]
    refine mean_mono _ fun ω _ => ?_
    rw [← ENNReal.ofReal_toReal (ne (hf ω)), ← ENNReal.ofReal_toReal (ne (hg ω)), ← ENNReal.ofReal_toReal (ne (hb ω)), ← ENNReal.ofReal_mul hk,
      ← ENNReal.ofReal_add hc (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [h ω])
  have nb := ne (mean_le μ fun ω _ => hb ω)
  refine (abs_le_of (ne (mean_le μ fun ω _ => hf ω)) (ne (mean_le μ fun ω _ => hg ω)) (by finiteness)
    (one hf hg fun ω => (abs_sub_le_iff.1 (h ω)).1) (one hg hf fun ω => (abs_sub_le_iff.1 (h ω)).2)).trans_eq ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hk]
namespace CipherTree
theorem mix_two {F : CipherTree} [Fintype F.P] (big : F.blocks < card F.Seed) (f g : F.Salts → F.Cip → ℝ≥0∞) (hf : ∀ D E, f D E ≤ 1) (hg : ∀ D E, g D E ≤ 1) {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (h : ∀ D E, |(f D E).toReal - (g D E).toReal| ≤ c + k * (ind (¬ F.Good E)).toReal) :
    |(mean (unif _) fun D => mean (unif _) (f D)).toReal - (mean (unif _) fun D => mean (unif _) (g D)).toReal| ≤ c + k * F.classes := by
  have cl := ENNReal.toReal_le_of_le_ofReal (by
    have : (0 : ℝ) < card F.Seed - F.blocks := by have : (F.blocks : ℝ) < card F.Seed := by exact_mod_cast big
                                                  linarith
    unfold classes; positivity) (good_rare big)
  simpa using mix_le (unif _) (b := fun _ => 0) (fun D => mean_le _ fun E _ => hf D E) (fun D => mean_le _ fun E _ => hg D E) (fun _ => zero_le)
    (c := c + k * F.classes) (k := 0) (by have := ENNReal.toReal_nonneg.trans cl; positivity) le_rfl fun D => by
      simpa using (mix_le (unif _) (hf D) (hg D) (fun _ => ind_le_one _) hc hk (h D)).trans (by gcongr)
/-- Step 1 costs its two terms and the term more. -/
def First (F : CipherTree) [F.Way] (more : ℝ → ℝ → ℝ) : Prop := ∀ [Fintype F.Pts] (G : Type) (RG : G → Type) (side : Table RG)
  (p : F.Pl RG (Proof F.kit.O) Prop) j q d h n D E w, Vole.Plays j q d h n p → 0 ≤ more (Core.work (j * q) d h) n ∧
  |won (game side D E (p := p) (F.kit.fresh w)) - won (game side D E (p := p) (F.kit.mid w))| ≤
    2 * (√(Core.work (j * q) d h * (16 / card F.Seed ^ 2)) + (ind (¬ F.Good E)).toReal) + more (Core.work (j * q) d h) n
theorem first_runs {F : CipherTree} [F.Way] (fine : F.Fine) {slot cm} (ru : F.kit.Runs slot cm) : F.First fun _ _ => 0 :=
  fun _ _ side _ _ _ _ _ _ D E w hp => ⟨le_rfl, (first_step fine side hp D E ru w).trans_eq (add_zero _).symm⟩
theorem hides {F : CipherTree} [F.Way] (fine : F.Fine) (big : F.blocks < card F.Seed) {more} (one : F.First more) (keep : Bool) {j μ crowd}
    (hk : (keep = false ∧ F.co matches .keyed ..) ∨ keep = true ∧ F.co = .fresh) (h0 : ∀ q d h n, 0 ≤ crowd q d h n)
    (hc : ∀ [Fintype F.P] [Fintype F.Pts] (G : Type) (RG : G → Type) (side : Table RG) w (p : F.Pl RG (Proof F.kit.O) Prop) q d h n E g, Vole.Plays j q d h n p →
      (mean (unif F.Salts) fun D => mean (lawWith (counter side True (·.1.reply) (Fix.look ⟨μ, D, g, F.kers fine.1 w g⟩ E)
        (Fix.fresh ⟨μ, D, g, F.kers fine.1 w g⟩ E)) p []) fun r => ind (Fix.Crowd _ r.2)) ≤ .ofReal (crowd q d h n)) :
    F.HidesAt (Way.ζ (F := F)) F.kit.F keep j μ crowd more := by
  intro G U _ RG E wit owner p q d h n hE hw hp p' wit'
  have := fine.2.2.1
  letI : Fintype F.Pts := .ofFinite _
  have : Finite F.P := .of_injective (fun a => (.node (Classical.arbitrary _) a default : F.Pts)) fun _ _ e => by injection e
  letI : Fintype F.P := .ofFinite _
  rw [world_pr, world_pr]
  have key (side : Table RG) := by
    have a := mix_two big _ _ (fun _ _ => mean_le _ fun _ _ => mean_ind_le_one ..) (fun _ _ => mean_ind_le_one ..) (Real.sqrt_nonneg _) le_rfl fun D E => by
      simpa only [zero_mul, add_zero, won] using real_step fine side wit hw hp D E owner keep hk
    have b := mix_two big _ _ (fun _ _ => mean_ind_le_one ..) (fun _ _ => mean_ind_le_one ..) (k := 2)
      (c := 2 * √(Core.work (j * q) d h * (16 / card F.Seed ^ 2)) + more (Core.work (j * q) d h) n)
      (add_nonneg (by positivity) (one G RG side p j q d h n (Classical.arbitrary _) 1 (fun _ => none) hp).1) (by norm_num) fun D E =>
      (one G RG side p j q d h n D E (fun s => val side (wit s)) hp).2.trans_eq (by ring)
    have c := second_step side hp μ (F.kers fine.1 fun s => val side (wit s)) (fun _ => Fix.kers_agree fine.2.1 fun s => val_leaves _ (hw s).2)
      (fun _ _ _ => Fix.mid_law _) (fun _ _ _ => Fix.both_law _) (h0 q d h n) fun E g => hc G RG side _ p q d h n E g hp
    have e := mix_two big _ _ (fun _ _ => mean_le _ fun _ _ => mean_ind_le_one ..) (fun _ _ => mean_ind_le_one ..)
      (c := n * F.kit.F.stuck) (mul_nonneg n.cast_nonneg ENNReal.toReal_nonneg) le_rfl fun D E => by simpa only [zero_mul, add_zero, won] using sim_step side wit hw hp D E
    simp only [won, mean_bind] at c
    rw [← inside_pr] at a e
    rw [abs_sub_comm] at e
    exact (abs_sub_le _ _ _).trans (add_le_add a ((abs_sub_le _ _ _).trans (add_le_add b ((abs_sub_le _ _ _).trans (add_le_add c e)))))
  have fin (side) := (key side).trans_eq (show _ = F.boundAt F.kit.F.stuck μ n (Core.work (j * q) d h) (crowd q d h n) + more (Core.work (j * q) d h) n by
    unfold boundAt; ring)
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> rw [sub_le_iff_le_add]
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (fin g)).1).trans_eq (congrArg _ (one_mul _))
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (fin g)).2).trans_eq (congrArg _ (one_mul _))
theorem hashed_at {F : CipherTree} [F.Way] (fine : F.Fine) (big : F.blocks < card F.Seed) {more} (one : F.First more) (μ)
    (hk : F.co matches .keyed ..) (hs : F.sent = none) : F.HidesAt (Way.ζ (F := F)) F.kit.F false 1 μ
      (fun q d h n => Core.work q d (h + n + 1) ^ (μ + 1) / card (F.A × F.B) ^ μ) more := hides fine big one false (.inl ⟨rfl, hk⟩)
  (fun _ _ _ _ => by unfold Core.work; positivity) fun _ _ side w _ _ _ _ _ E g hp =>
    (crowd_hashed side E g _ hs (fun _ _ _ h => ⟨_, (Kit.picked h).2.trans (F.salt_eq ..)⟩) μ hp).trans_eq (by rw [mul_one_div])
theorem sent_at {F : CipherTree} [F.Way] (fine : F.Fine) (big : F.blocks < card F.Seed) {more} (one : F.First more) (j μ)
    (hk : F.co = .fresh) (hs : F.sent.isSome) : F.HidesAt (Way.ζ (F := F)) F.kit.F true j μ
      (fun _ _ _ n => n.choose (μ + 1) / card (F.A × F.B) ^ μ) more := hides fine big one true (.inr ⟨rfl, hk⟩)
  (fun _ _ _ _ => by positivity) fun _ _ side w _ _ _ _ _ E g hp => by
    obtain ⟨ι, hι⟩ := Option.isSome_iff_exists.1 hs
    refine mean_le _ fun D _ => (Fix.crowd_sent side (plays hp).2 hk hι E).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by have := card_pos (α := F.A × F.B); positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.inv_pow]
end CipherTree
theorem Ciphered.plain : CipherPlain := fun F _ _ _ _ => by
  simp only [CipherTree.HidesAt, add_zero]; rfl
theorem Ciphered.first (F : Ciphered) (fine : F.Fine) : F.First fun _ _ => 0 :=
  CipherTree.first_runs fine (runKit_runs (S := F.S) (X := F.X) F.script (.refl _) F.sa F.co F.paths _ _)
theorem Ciphered.hashed_hides : CipherHides := fun F μ fine big hk hs =>
  (Ciphered.plain F ..).1 (CipherTree.hashed_at fine big (F.first fine) μ (by revert hk; cases F.co <;> exact id) hs)
theorem Ciphered.sent_hides : SentHides := fun F j μ fine big hk hs =>
  (Ciphered.plain F ..).1 (CipherTree.sent_at fine big (F.first fine) j μ hk hs)
end Vrf.Vole
