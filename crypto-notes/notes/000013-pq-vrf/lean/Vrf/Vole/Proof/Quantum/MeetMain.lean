import Vrf.Vole.Proof.Quantum.Meet
import Vrf.Vole.Proof.Quantum.MeetPoints
/-! # The bound on a shared salt holds -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {κ : Kit R X ζ}
namespace Kit
/-- The chance that two requests may have for one sent part. -/
def twice (κ : Kit R X ζ) : ℝ := match κ.co with | .fresh => 1 / card X.Sent | _ => 0
theorem twice_nonneg : 0 ≤ κ.twice := by unfold twice; split <;> positivity
/-- An event that fixes the sent part, and that needs fresh coins. -/
theorem nonce_le {E : X.Sent → Prop} (one : ∀ r r', E r → E r' → r = r') (no : κ.co.once → ∀ r, ¬ E r) :
    mean κ.nonce (fun r => ind (E r)) ≤ .ofReal κ.twice := by
  unfold nonce twice
  revert no
  cases κ.co with
  | fresh =>
    refine fun _ => (mean_unif_set {r | E r} 1 (Set.encard_le_one_iff.2 one)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos)]; simp
  | _ => exact fun no => by simp [ind_neg (no trivial _)]
theorem meet_eq (n W : ℝ) : meet κ.sa κ.co n W = n ^ 2 / 2 * κ.twice +
    match κ.sa, κ.co with | .hashed, _ => W ^ 2 / card X.Salt | .bare _, .fresh | .direct _, _ => 0 | .bare _, _ => 1 := by
  unfold meet twice
  cases κ.co <;> cases κ.sa <;> simp [div_eq_mul_inv]
variable {wit : Wit0 R} {f : Tab X R → R.St → X.Salt → Note R X → PMF κ.Out'} {η : ℝ}
theorem serving_key (key : ∀ g s σ r, ∀ y ∈ (f g s σ r).support, y.key = some σ) {g s y} (hy : y ∈ (κ.serving wit f g s).support)
    {σ} (e : σ ∈ y.key) : ∃ r, κ.salt g s r = σ := by
  obtain ⟨_ | a, ha, b⟩ := (PMF.mem_support_bind_iff ..).1 hy
  · rw [(PMF.mem_support_pure_iff ..).1 b] at e; cases e
  · obtain rfl : a.1 = σ := by simpa [key _ _ _ _ y b] using e
    unfold pick at ha
    cases w : wit s <;> rw [w] at ha
    · cases (PMF.mem_support_pure_iff ..).1 ha
    · obtain ⟨r, -, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 ha; exact ⟨r, rfl⟩
/-- Salts that name their sent part, and that name the statement unless coins are fresh. -/
theorem plain_le {G α : Type} {RG : G → Type} (side : Table RG) (τ) {p : Asker RG Pt.Ans R.St Unit (Proof κ.O) α} {n : ℕ} (hη : 0 ≤ η)
    (hn : Law.Calls (fun c => match c with | .prove .. => true | _ => false) p n) (key : ∀ g s σ r, ∀ y ∈ (f g s σ r).support, y.key = some σ)
    (flag : ∀ g s σ r, mean (f g s σ r) (fun y => ind y.flag) ≤ .ofReal η)
    (inj : ∀ g s r s' r', κ.salt g s r = κ.salt g s' r' → r = r' ∧ (κ.co.once → s = s')) :
    lost (play side κ.co.once τ (κ.serving wit f) p) ≤ n * η + n ^ 2 / 2 * κ.twice := by
  refine spoils _ _ _ _ _ _ RG _ side _ τ _ p n η _ hη twice_nonneg (by convert hn using 2 with c; cases c <;> rfl)
    (fun g s => ?_) fun g s l new old => Meet.clash_le _ _ _ fun y hy σ e => ?_
  · rw [serving, mean_bind]
    refine mean_le _ fun y _ => ?_
    rcases y with _ | y
    · simp [ind]
    · exact flag ..
  · obtain ⟨r', rfl⟩ := serving_key key (old y hy) e
    rw [serving, mean_bind, pick]
    cases wit s with
    | none => simp [ind]
    | some w =>
      refine (mean_map ..).trans_le (le_trans (mean_mono _ fun r _ => ?_) (nonce_le (E := fun r => κ.salt g s r = κ.salt g y.1 r')
        (fun a b ha hb => (inj _ _ _ _ _ (ha.trans hb.symm)).1) fun o r e => new o y hy ((inj _ _ _ _ _ e).2 o).symm))
      exact mean_le _ fun c hc => ind_mono fun m => by simpa [key _ _ _ _ c hc] using m
/-- The desk of a hashed salt. -/
def saltDesk (wit : Wit0 R) (f : Tab X R → R.St → X.Salt → Note R X → PMF κ.Out') :
    Meet.Desk (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt (Note R X) where
  I := Pt.isSalt
  read | .salt .., v => v | _, _ => Classical.arbitrary _
  pick s := (wit s).elim (.pure none) fun y => κ.nonce.map fun r => some (.salt s r, r, y)
  f := f
theorem saltDesk_serve (e : κ.sa = .hashed) : (saltDesk wit f).serve = κ.serving wit f := by
  funext g s
  have this (r) : κ.salt g s r = g (.salt s r) := by unfold salt O hashed; simp only [e]; rfl
  simp only [Meet.Desk.serve, serving, pick, saltDesk, this]
  cases wit s with
  | none => simp only [Option.elim_none, PMF.pure_bind]
  | some w => simp only [Option.elim_some, PMF.bind_map]; rfl
theorem saltDesk_pick {s z r} (h : some (z, r) ∈ ((saltDesk wit f).pick s).support) : z = .salt s r.1 := by
  simp only [saltDesk] at h
  cases w : wit s <;> rw [w] at h
  · cases (PMF.mem_support_pure_iff ..).1 h
  · obtain ⟨r, -, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
end Kit
open Kit

theorem meets : Meets := by
  intro S R X _ ζ κ G α RG side wit f p j q d h n η hη hp hj far out
  have key := fun g s σ r y hy => ((out g s σ r).1 y hy).1
  have flag := fun g s σ r => (out g s σ r).2
  have := κ.twice_nonneg
  rw [meet_eq, ← add_assoc]
  cases e : κ.sa with
  | hashed =>
    have : Nonempty (Pt R X) := ⟨.one (Classical.arbitrary _)⟩
    have ok : (saltDesk wit f).Ok Pt.law := ⟨far, fun s y hy x hx => by
      obtain rfl : y = some x := hx
      rw [saltDesk_pick hy]; trivial, key, fun z hz => by cases z <;> first | exact hz.elim | exact PMF.map_id _⟩
    dsimp only
    rw [← saltDesk_serve e, div_eq_mul_one_div _ (card X.Salt : ℝ)]
    refine (saltDesk wit f).lost_le ok side _ (((closed _ _ _ _ _ _).2 _ _ _ _ (plays hp).1).1 _ _ _ _ (hj (by rw [e])) le_rfl le_rfl le_rfl)
      (plays hp).2 hη twice_nonneg flag fun s s' z r new hr => ?_
    rw [saltDesk_pick hr]
    simp only [saltDesk]
    cases wit s with
    | none => simp [ind]
    | some w =>
      refine (mean_map ..).trans_le (le_trans (mean_mono _ fun a _ => ind_mono ?_) (nonce_le (E := fun a => s = s' ∧ a = r.1)
        (fun a b ha hb => ha.2.trans hb.2.symm) fun o a e => new o e.1.symm))
      rintro ⟨_, ⟨⟩, m⟩
      injection m with m m'
      exact ⟨m, m'⟩
  | direct i =>
    refine (plain_le side _ hη (by convert hp.2 using 2 with c; cases c <;> rfl) key flag fun g s r s' r' m => ?_).trans_eq (add_zero _).symm
    have this (s r) : κ.salt g s r = i (s, r) := by unfold salt O hashed; simp only [e]; rfl
    obtain ⟨a, b⟩ := Prod.mk.inj (i.injective (by simpa only [this] using m))
    exact ⟨b, fun _ => a⟩
  | bare i =>
    by_cases o : κ.co.once
    · have one : lost (play side κ.co.once (pi Pt.law) (κ.serving wit f) p) ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one _ _)
      revert o one
      cases κ.co <;> intro o one <;> first | exact o.elim | exact one.trans (le_add_of_nonneg_left (by positivity))
    · refine (plain_le side _ hη (by convert hp.2 using 2 with c; cases c <;> rfl) key flag fun g s r s' r' m => ⟨?_, fun a => (o a).elim⟩).trans (le_add_of_nonneg_right ?_)
      · have this (s r) : κ.salt g s r = i r := by unfold salt O hashed; simp only [e]; rfl
        exact i.injective (by simpa only [this] using m)
      · cases κ.co <;> norm_num
end Vrf.Vole
