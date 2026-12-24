import Vrf.Vole.Proof.Quantum.Sim
import Vrf.Math.SteadyLaws
/-! # From desks to the claim -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G α : Type} {RG : G → Type}
theorem plays {Z St P : Type} {V : Z → Type} {p : Asker RG V St Unit P α} {j q d h n} (hp : Vole.Plays j q d h n p) :
    Late.Plays j q d h p ∧ Law.Calls (fun c => match c with | .prove .. => true | _ => false) p n := by
  obtain ⟨a, b⟩ := hp
  unfold Late.Plays
  constructor
  · convert a using 2 with c c <;> cases c <;> rfl
  · convert b using 2 with c <;> cases c <;> rfl
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable {κ : Kit R X ζ}
def Valid (wit : Wit0 R) : Prop := ∀ s, ∀ x ∈ wit s, R.Holds (s, x.2) x.1 ∧ (Nonempty S.E → S.cut x.1 ≠ 0)
def Pt.isSalt : Pt R X → Prop | .salt .. => True | _ => False
theorem salt_congr {g g' : Tab X R} (h : ∀ z, Pt.isSalt z → g z = g' z) (s r) : κ.salt g s r = κ.salt g' s r := by
  unfold salt O hashed
  cases κ.sa <;> first | rfl | exact h (.salt ..) trivial
theorem pick_congr {g g' : Tab X R} (h : ∀ z, Pt.isSalt z → g z = g' z) (wit) : κ.pick wit g = κ.pick wit g' := by
  funext s; simp only [pick, salt_congr h]
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
theorem given_congr {g g' : Tab X R} {σ} (h : ∀ z, κ.Mine σ z ∨ z.isLast → g z = g' z) (s r k) : κ.given g s σ r k = κ.given g' s σ r k := by
  rw [given, given, rest_congr ok (fun z m => h z (.inl m)) fun i => ⟨h _ (.inr trivial), h _ (.inr trivial)⟩]
theorem key_step (K : Late.Keyed) (und : κ.co.Underived) {ν : (z : Pt R X) → PMF z.Ans} (hν : ∀ k s, ν (.keyed k s) = unif _)
    {U : Type} [Fintype U] (owner : R.St → U) (side : Table RG) (wit : Wit0 R)
    (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) {j q d h} (hp : Late.Plays j q d h p) :
    |won ((unif (U → X.Key)).bind fun k => play side κ.co.once (pi ν) (κ.keyedBy wit fun s => k (owner s)) p) -
      won (play side κ.co.once (pi ν) (κ.fresh wit) p)| ≤ √(Core.work (j * q) d h * κ.co.load) := by
  have un : (unif (X.Tops × (S.Mask → Bits S.Spare))).map (Prod.map κ.e id) = unif κ.Coin :=
    unif_map_equiv (κ.e.prodCongr (.refl _))
  have cases : (∃ r k, κ.co = .keyed r k) ∨ κ.co = .fresh := by
    revert und; cases κ.co <;> simp [Coins.Underived]
  obtain ⟨r, k, e⟩ | e := cases
  · have := K G _ R.St (Proof κ.O) X.Salt U X.Key _ RG _ side ν (unif _) Pt.keyed (fun _ _ v => v) owner
      (fun g s x => κ.serving wit (fun g s σ r => .pure (κ.given g s σ r (Prod.map κ.e id x))) g s) p j q d h hp
      (fun _ _ _ _ e => by injection e; exact ⟨‹_›, ‹_›⟩) (fun _ _ => (PMF.map_id _).trans (hν ..)) fun g g' s x h => by
        simp only [serving, pick_congr (κ := κ) (g := g) (g' := g') (fun z n => h z fun _ _ e => by subst e; exact n)]
        refine congrArg _ (funext fun y => ?_)
        rcases y with _ | y
        · rfl
        · refine congrArg PMF.pure (given_congr ok (fun z n => h z fun _ _ e => ?_) ..)
          subst e
          rcases n with (n | n | n) | n
          exacts [n, n, κ.chain.sub _ _ n, n]
    have ck (g k' s σ w) : κ.coinLaw g k' s σ w = .pure (Prod.map κ.e id (g (.keyed k' s))) := by unfold coinLaw; rw [e]; rfl
    have o : κ.co.once = True := by rw [e]; rfl
    have l : κ.co.load = 1 / card X.Key := by rw [e]; rfl
    rw [o, l]
    convert this using 4
    · refine congrArg _ (funext fun k => congrArg (play side True (pi ν) · p) (funext₂ fun g s => ?_))
      simp only [keyedBy, serving, ck]
      refine congrArg _ (funext fun y => ?_)
      rcases y with _ | y
      · rfl
      exact PMF.pure_map ..
    · refine congrArg (play side True (pi ν) · p) (funext₂ fun g s => ?_)
      simp only [fresh, serving, ← un]
      exact ext_mean fun φ => by
        simp only [mean_bind]
        rw [mean_comm]
        refine congrArg _ (funext fun y => ?_)
        cases y <;> simp [mean_map]
  · have : ∀ k, κ.keyedBy wit k = κ.fresh wit := fun k => by
      have ck (g k' s σ w) : κ.coinLaw g k' s σ w = unif κ.Coin := by
        unfold coinLaw; rw [e, ← un]; exact (fixed_map ..).trans (congrArg _ (Math.fixed_sample ..))
      simp only [keyedBy, fresh, ck]
    simp only [this, PMF.bind_const, sub_self, abs_zero, Real.sqrt_nonneg]
theorem qhides_of (K : Late.Keyed) (af : κ.H.After κ.F κ.A ε) (und : κ.co.Underived) (one : Bool) (b : (W n W' : ℝ) → ℝ)
    (mid : ∀ (G : Type) (RG : G → Type) (side : Table RG) (wit : Wit0 R) (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) (j q d h n : ℕ),
      Valid wit → Vole.Plays j q d h n p → (one → j ≤ 1) → let μ := play side κ.co.once (pi Pt.law) (κ.simulated wit) p
      |won (play side κ.co.once (pi Pt.law) (κ.fresh wit) p) - won μ| + lost μ ≤ b (Core.work (j * q) d h) n (Core.work q d (h + n + 1))) :
    ζ.QHides κ.F κ.A one fun _ W n W' => b W n W' + √(W * κ.co.load) := by
  intro G U _ RG E wit owner p j q d h n hE hw hp hj
  rw [rom_pr, rom_pr]
  have key (side : Table RG) : |(Env.fixed side).Pr (aside Pt.law (do
        let k ← sample (unif (U → X.Key)); p.via (proving wit fun x => ζ.rekeyed (k (owner x.1)) x))) -
      (Env.fixed side).Pr (aside Pt.law ((κ.tells.simulate κ.co.once p).via wit.answer))| ≤
      b (Core.work (j * q) d h) n (Core.work q d (h + n + 1)) + √(Core.work (j * q) d h * κ.co.load) := by
    have a := key_step ok K und (ν := Pt.law) (fun _ _ => rfl) owner side (fun s => val side (wit s)) p (plays hp).1
    have c := mid G RG side (fun s => val side (wit s)) p j q d h n (fun s => val_leaves _ (hw s).2) hp hj
    have e := sim_desk ok af κ.co.once (pi Pt.law) side wit hw p
    have r : (Env.fixed side).Pr (aside Pt.law (do
        let k ← sample (unif (U → X.Key)); p.via (proving wit fun x => ζ.rekeyed (k (owner x.1)) x))) = won ((unif (U → X.Key)).bind fun k =>
        play side κ.co.once (pi Pt.law) (κ.keyedBy (fun s => val side (wit s)) fun s => k (owner s)) p) := by
      rw [pr_side, won]
      simp only [fixed_bind, Math.fixed_sample, mean_bind, play]
      rw [mean_comm]
      exact congrArg _ (congrArg _ (funext fun k => congrArg _ (funext fun g => real_desk ok side wit hw (fun s => k (owner s)) g p)))
    rw [r, pr_side]
    simp only [abs_le] at a e ⊢
    have := abs_le.1 (le_refl |won (play side κ.co.once (pi Pt.law) (κ.fresh fun s => val side (wit s)) p) -
      won (play side κ.co.once (pi Pt.law) (κ.simulated fun s => val side (wit s)) p)|)
    constructor <;> linarith [a.1, a.2, e.1, e.2, this.1, this.2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> rw [sub_le_iff_le_add]
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (key g)).1).trans_eq (by rw [one_mul])
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (key g)).2).trans_eq (by rw [one_mul])
end Kit
end Vrf.Vole
