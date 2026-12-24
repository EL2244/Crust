import Vrf.Vole.Proof.Quantum.DigestMiddle
/-! # Step 1 with digests -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
theorem digestKitAt_digests (fine : ζ.Ok R) {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path A) :
    (digestKitAt fine t sa co H path A).Digests :=
  ⟨rfl, fun _ _ _ _ h a => (Chat.talk_at ζ a).2 h, fun _ g _ a => (Chat.talk_at (g' := g) ζ a).1⟩
theorem digestKit_digests {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} (t : X.Tops ≃ T.Tops) (sa co) (H : Paths T) (path A) :
    (digestKit t sa co H path A).Digests := digestKitAt_digests (ζ := .plain) trivial t sa co H path A
theorem grading_gap {c : ℝ} : Grading fun i a b => |a - b| ≤ i * c :=
  ⟨fun a => by simp, fun _ _ _ h => by rwa [abs_sub_comm], fun i j a b d h h' => by push_cast; linarith [abs_sub_le a b d]⟩
namespace Kit
variable (κ : Kit R X ζ) {η : ℝ} (K : Keys κ.T η) (wit : Wit0 R)
/-- The slice of a salt and a key: labels and first points whose commitments have that key. -/
def firstSlice (σ : X.Salt) (a : κ.T.Tops) (g : Tab X R) (z : Pt R X) : Prop :=
  (∃ C k l, z = .label σ (X.tag C) k l ∧ K.mark C = K.key σ a g) ∨ ∃ s f m, z = .first s σ f m ∧ K.mark f.1 = K.key σ a g
@[reducible] def firsts : Slices (Pt.Ans (R := R) (X := X)) R.St X.Salt where
  N := Note R X
  X := κ.T.Tops
  slot := digestSlot
  pick := κ.pick wit
  coins _ := unif _
  A z := ¬ ∃ σ, z.isTree σ
  slice := κ.firstSlice K
variable [Fintype (Pt R X)]
/-- A request draws its coins and a new slice. -/
def opening (g : Tab X R) (s : R.St) : PMF (Option (X.Salt × Note R X × κ.Coin) × Ov X R) := (κ.pick wit g s).bind fun y =>
  y.elim (.pure (none, fun _ => none)) fun y => (unif _).bind fun a => (pi Pt.law).bind fun B => (unif _).map fun k =>
    (some (y.1, y.2, a, k), Late.cover (κ.firstSlice K y.1 a g) B fun _ => none)
variable {κ K wit}
theorem topped_led (n b μ) : κ.topped wit ((κ.firsts K wit).anew Pt.law (κ.coreK n b μ)) = led (κ.opening K wit) (κ.coreC n b μ) := by
  funext g s
  refine ext_mean fun φ => ?_
  simp only [topped, serving, led, opening, mean_bind]
  refine congrArg _ (funext fun y => ?_)
  have (A : Pt R X → Prop) (B) : Late.fill (Late.cover A B fun _ => none) g = patch A B g := funext fun z => by
    by_cases a : A z <;> simp [Late.fill, Late.cover, patch, a]
  cases y with
  | none => simp only [Option.elim_none, mean_pure]
  | some y => simp only [Option.elim_some, Slices.anew, coreK, mean_bind, mean_map, this]; rfl
omit [Fintype (Pt R X)] in
theorem slice_congr {σ g g'} (h : ∀ z, z.isTree σ → g z = g' z) (a) : κ.firstSlice K σ a g = κ.firstSlice K σ a g' := by
  funext z; simp only [firstSlice, K.near σ a g g' h]
omit [Fintype (Pt R X)] in
theorem firsts_ok (inj : Injective X.tag) : (κ.firsts K wit).Ok K.good η := by
  refine ⟨fun g g' h => pick_congr (fun z n => h z (by cases z <;> first | rfl | exact n.elim)) wit, fun σ a g z h => ?_,
    fun σ a g g' h => slice_congr (fun z n => h z (by cases z <;> first | exact congrArg some n | exact n.elim) fun c => c ⟨σ, n⟩) a,
    fun σ g z hg => ?_⟩
  · rcases h with ⟨C, k, l, rfl, -⟩ | ⟨s, f, m, rfl, -⟩ <;> exact ⟨rfl, nofun⟩
  · by_cases e : ∃ a, κ.firstSlice K σ a g z
    · obtain ⟨a₀, e⟩ := e
      refine le_trans (mean_mono _ fun a _ => ind_mono fun h => ?_) (K.spread g σ (K.key σ a₀ g) hg)
      rcases h with ⟨C, k, l, rfl, h⟩ | ⟨s, f, m, rfl, h⟩ <;> rcases e with ⟨C', k', l', e, h'⟩ | ⟨s', f', m', e, h'⟩ <;>
        first | (injection e with _ e; rw [← h, ← h', inj e]) | (cases e; rw [← h, ← h']) | cases e
    · exact ((mean_ind_eq_zero ..).2 fun a _ n => e ⟨a, n⟩).trans_le zero_le
variable (dg : κ.Digests) {ε : ℝ} (ok : κ.H.Ok ε)
include dg
omit [Fintype (Pt R X)] in
theorem mine_slot {σ} {z : Pt R X} (h : κ.Mine σ z) : digestSlot z = some σ ∨ digestSlot z = none := by
  rw [Mine, dg.mine] at h
  rcases h with h | h | h <;> cases z <;> first | exact .inr rfl | exact .inl (congrArg some h) | exact h.elim
include ok
theorem firsts_fit : (κ.firsts K wit).Fits κ.plainK ∧ (κ.firsts K wit).Fits κ.midK := by
  refine ⟨⟨fun σ r s a g g' h => congrArg (PMF.map · _) (funext fun k => congrArg (·, _) ?_), fun σ r s a g y hy z _ _ _ => ?_⟩,
    fun σ r s a g g' h => ?_, fun σ r s a g y hy z k' e ne => by_contra fun n => ne ?_⟩
  · exact rest_congr ok (fun z n => h z (mine_slot dg n)) (fun j => ⟨h _ (.inr rfl), h _ (.inr rfl)⟩) _
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  · unfold midK
    refine congrArg _ (funext fun P => congrArg _ (funext fun k => congrArg (PMF.map · _) (funext fun y => ?_)))
    exact midAt_congr ok (fun z n => h z (mine_slot dg n)) (fun d i I => ⟨h _ (.inr rfl), h _ (.inr rfl)⟩) ..
  · obtain ⟨P, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨k, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    by_cases c : κ.labs g σ r.2.1 a P y z = none
    · obtain ⟨i, rfl | rfl⟩ := planOv_ne (h := κ.lastOf (Late.fill (κ.labs g σ r.2.1 a P y) g) s σ r (a, k)) (P := P) (z := z) fun m => n (by
        show (planOv _ P z).or (κ.labs g σ r.2.1 a P y z) = none
        rw [m, c]; rfl) <;> cases e
    · obtain ⟨_, _, rfl⟩ := labs_ne c; exact (Option.some.inj e).symm
theorem anew_first (b) : (κ.firsts K wit).anew Pt.law (κ.coreK 1 b (draws X 1)) = (κ.firsts K wit).anew Pt.law (κ.coreK 0 b (draws X 0)) := by
  funext σ r s a g
  refine (onNew_bind ..).trans (Eq.trans (congrArg _ (funext fun k => step_digest dg ok fun hs _ B => .inr ⟨_, _, _, rfl, ?_⟩)) (onNew_bind ..).symm)
  refine Eq.trans ?_ ((K.eq σ a (r.2.1 ∘ .inl) _).trans (K.near σ a (patch (κ.firstSlice K σ a g) B g) g fun z n => if_neg ?_))
  · simp only [talkOf, Ops.commit, val_bind, val_pure, val_allD]
    rfl
  · rintro (⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩) <;> exact n
omit dg in
theorem anew_mid : (κ.firsts K wit).anew Pt.law κ.midK = (κ.firsts K wit).anew Pt.law (κ.coreK 0 true (draws X 0)) := by
  funext σ r s a g
  refine step_mid ok (fun z n => ?_) fun k l => .inl ⟨_, k, l, rfl, K.eq ..⟩
  rintro (⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩) <;> exact n
variable {side : Table RG} {p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop} {j q d h n : ℕ} (hp : Vole.Plays j q d h n p)
include hp
theorem lost_core (hj : j ≤ 1) (b) : lost (play side κ.co.once (pi Pt.law) (κ.topped wit ((κ.firsts K wit).anew Pt.law (κ.coreK 0 b (draws X 0)))) p) ≤
    meet κ.sa κ.co n (Core.work q d (h + n + 1)) := by
  refine lost_topped ok hp hj (fun g g' e σ r s a => ?_) fun σ r s a g y hy z hz => ?_
  · simp only [Slices.anew, ← slice_congr (K := K) (fun z n => e z (mine_salt (κ := κ) (.inl n))) a]
    refine congrArg _ (funext fun B => congrArg (PMF.map _) (congrArg (PMF.bind _) (funext fun k => congrArg (PMF.bind _) (funext fun hs =>
      coreAt_congr dg ok (Nat.zero_le _) fun z m _ => ?_))))
    rw [patch, patch, e z (m.elim mine_salt fun m => by cases z <;> first | exact id | exact m.elim)]
  · obtain ⟨B, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨k, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨hs, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    show Late.cover _ _ _ _ = _
    rw [Late.cover, show x.2 z = none from by_contra fun c => by
      have := (coreAt_own dg ok (by omega) hx c).1; cases z <;> first | exact hz | exact this.elim id id, if_neg]
    · rfl
    · rintro (⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩) <;> exact hz
omit dg ok in
theorem to_anew (inj : Injective X.tag) (hη : 0 ≤ η) {f} (fit : (κ.firsts K wit).Fits f) :
    |won (play side κ.co.once (pi Pt.law) (κ.topped wit f) p) - won (play side κ.co.once (pi Pt.law) (κ.topped wit ((κ.firsts K wit).anew Pt.law f)) p)| ≤
      √(Core.work (j * q) d h * η) + lost (play side κ.co.once (pi Pt.law) (κ.topped wit ((κ.firsts K wit).anew Pt.law f)) p) +
        (mean (pi Pt.law) fun g => ind (¬ K.good g)).toReal := by
  have a := plants _ _ _ _ _ _ _ side κ.co.once _ _ _ p j q d h η hη (Slices.slots_ok (ν := Pt.law) (firsts_ok inj) fit) (plays hp).1
  rwa [Slices.right_eq] at a
theorem digest_gap (inj : Injective X.tag) (hj : j ≤ 1) {β} (M : Marks κ.T η β) (hη : 0 ≤ η) (hβ : 0 ≤ β) : let W := Core.work (j * q) d h
    |won (play side κ.co.once (pi Pt.law) (κ.fresh wit) p) - won (play side κ.co.once (pi Pt.law) (κ.mid wit) p)| ≤
      2 * (√(W * η) + β + meet κ.sa κ.co n (Core.work q d (h + n + 1))) + (2 * R.more + 5 : ℕ) * (2 * (√(W * (n / card X.D)) + n ^ 2 / 2 / card X.D)) := by
  have f := firsts_fit (K := M.keys) (wit := wit) dg ok
  have a := to_anew (side := side) hp inj hη f.1
  have b := to_anew (side := side) hp inj hη f.2
  rw [topped_plain, show κ.plainK = κ.coreK 0 false (draws X 0) from plain_eq] at a
  rw [anew_mid ok, ← mid] at b
  have la := lost_core (K := M.keys) (wit := wit) (side := side) dg ok hp hj
  have c := middle dg ok (π := κ.opening M.keys wit) (game := fun f => won (play side κ.co.once (pi Pt.law) f p)) (fun g g' e => ?_)
    (fun g s y hy z hz => ?_) (grading_gap (c := 2 * (√(Core.work (j * q) d h * (n / card X.D)) + n ^ 2 / 2 / card X.D)))
    fun pre f f' x y z => by simpa only [Nat.cast_one, one_mul] using refresh side _ _ pre f f' (plays hp).1 (plays hp).2 x y z
  · simp only [← topped_led, anew_first dg ok] at c
    have e : (mean (pi Pt.law) fun g => ind (¬ M.keys.good g)).toReal ≤ β := ENNReal.toReal_le_of_le_ofReal hβ M.rare
    have l0 := la false
    have l1 := la true
    rw [abs_le] at a b c
    intro W
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  · funext s
    simp only [opening, pick_congr (κ := κ) (fun z n => e z (by cases z <;> first | rfl | exact n.elim)) wit,
      fun σ => slice_congr (K := M.keys) (σ := σ) fun z n => e z (by cases z <;> first | rfl | exact n.elim)]
  · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    cases x with
    | none => cases (PMF.mem_support_pure_iff ..).1 hy; rfl
    | some x =>
      obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨B, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨k, -, hy⟩ := (PMF.mem_support_map_iff ..).1 hy
      cases hy
      refine if_neg ?_
      rintro (⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩) <;> exact hz rfl
end Kit
theorem digestStep : DigestStep := by
  intro S R X _ ζ fine T t sa co H path A ε η β M G RG side wit p j q d h n ok inj hη hβ κ hp hj W
  refine (Kit.digest_gap (κ := κ) (digestKitAt_digests ..) ok hp inj hj M hη hβ).trans (add_le_add le_rfl ?_)
  · rw [chained, mul_div_assoc W, mul_div_assoc 4, div_right_comm]
    have : 0 ≤ √(W * (n / card X.D)) := by positivity
    have : (0 : ℝ) ≤ n ^ 2 / card X.D := by positivity
    have : (0 : ℝ) ≤ R.more := by positivity
    push_cast
    nlinarith
end Vrf.Vole
