import Vrf.Vole.Proof.Quantum.DigestSteps
/-! # From the first digest to the plan and back, after any prologue -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
attribute [local implicit_reducible] hashed hashedFaker
/-- The digest that starts a point, if it has the number j. -/
def Pt.pre (j : ℕ) (z : Pt R X) (top : ℕ := R.more + 2) : Option X.D := (z.after top).bind fun x => if x.1 = j then some x.2 else none
theorem Pt.pre_iff {j y top} {z : Pt R X} : z.pre j top = some y ↔ z.after top = some (j, y) := by
  unfold Pt.pre
  rcases z.after top with _ | ⟨i, x⟩ <;> simp
namespace Kit
/-- The law of n uniform digests. -/
def draws (X : Space (S := S)) : ℕ → PMF (ℕ → X.D)
  | 0 => .pure fun _ => Classical.arbitrary _
  | n + 1 => more (draws X n) n
section
variable [Fintype (Pt R X)] {St K N P : Type} (core : ℕ → Bool → St → K → N → (ℕ → X.D) → Kern (Pt.Ans (R := R) (X := X)) P)
def dealt (n : ℕ) (b : Bool) (μ : PMF (ℕ → X.D)) (s : St) (σ : K) (x : N) : Kern (Pt.Ans (R := R) (X := X)) P :=
  fun g => μ.bind fun hs => core n b s σ x hs g
/-- A prover that writes the digests hs at its first n calls, and with b the plan at the last digest. -/
structure Cores (top : ℕ := R.more + 2) : Prop where
  near : ∀ n b s σ x hs g g', n ≤ top + 1 → (∀ z, (∀ i < n, ∀ y, z.after top = some (i, y) → y = hs i) → g z = g' z) →
    core n b s σ x hs g = core n b s σ x hs g'
  own : ∀ n b s σ x hs g, n ≤ top + 1 → ∀ w ∈ (core n b s σ x hs g).support, ∀ z, w.2 z ≠ none → ∀ i < n, ∀ y, z.after top = some (i, y) → y = hs i
  digest : ∀ j b μ y s σ x g, j < top → (∀ hs ∈ μ.support, hs j = y) → onNew Pt.law (Pt.pre j · top = some y)
    (dealt core (j + 2) b (more μ (j + 1)) s σ x) g = onNew Pt.law (Pt.pre j · top = some y) (dealt core (j + 1) b μ s σ x) g
  plan : ∀ μ y s σ x g, (∀ hs ∈ μ.support, hs (top) = y) → onNew Pt.law (Pt.pre top · top = some y)
    (dealt core (top + 1) true μ s σ x) g = onNew Pt.law (Pt.pre top · top = some y) (dealt core (top + 1) false μ s σ x) g
variable {core} {top : ℕ} (co : Cores core top) {π : Tab X R → St → PMF (Option (K × N) × Ov X R)} {game : Srv (Pt.Ans (R := R) (X := X)) St P K → ℝ}
  (reads : ∀ g g', (∀ z, z.after = none → g z = g' z) → π g = π g')
  (writes : ∀ g s, ∀ y ∈ (π g s).support, ∀ z, z.after ≠ none → y.2 z = none)
include co reads writes
theorem Cores.renews {rel} (rule : Renews Pt.law game X.D rel) {j n n' b b'} {μ μ' : X.D → PMF (ℕ → X.D)} (l : j < n ∧ n ≤ top + 1)
    (l' : j < n' ∧ n' ≤ top + 1) (hμ : ∀ y, ∀ hs ∈ (μ y).support, hs j = y) (hμ' : ∀ y, ∀ hs ∈ (μ' y).support, hs j = y)
    (same : ∀ y s σ x g, onNew Pt.law (Pt.pre j · top = some y) (dealt core n b (μ y) s σ x) g =
      onNew Pt.law (Pt.pre j · top = some y) (dealt core n' b' (μ' y) s σ x) g) :
    rel (game (led π (dealt core n b ((unif _).bind μ)))) (game (led π (dealt core n' b' ((unif _).bind μ')))) := by
  have near {n b μ y} (l : j < n ∧ n ≤ top + 1) (hμ : ∀ hs ∈ PMF.support μ, hs j = y) (g g' : Tab X R)
      (e : ∀ z, z.pre j top = some y ∨ z.pre j top = none → g z = g' z) (s σ x) : dealt core n b μ s σ x g = dealt core n b μ s σ x g' :=
    bind_congr_support _ fun hs m => co.near _ _ _ _ _ _ _ _ l.2 fun z c => e z (or_iff_not_imp_right.2 fun a => by
      obtain ⟨y', a⟩ := Option.ne_none_iff_exists'.1 a
      rw [a, c j l.1 y' (Pt.pre_iff.1 a), hμ hs m])
  have own {n b μ y} (l : j < n ∧ n ≤ top + 1) (hμ : ∀ hs ∈ PMF.support μ, hs j = y) (s σ x g) (w) (hw : w ∈ (dealt core n b μ s σ x g).support)
      (z y') (a : Pt.pre j z top = some y') (c : w.2 z ≠ none) : y' = y := by
    obtain ⟨hs, m, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
    rw [co.own _ _ _ _ _ _ _ l.2 w hw z c j l.1 y' (Pt.pre_iff.1 a), hμ hs m]
  have e (n b μ) : dealt core n b ((unif X.D).bind μ) = fun s σ x g => (unif X.D).bind fun y => dealt core n b (μ y) s σ x g := by
    funext s σ x g; exact PMF.bind_bind ..
  rw [e, e]
  exact led_renews rule (Pt.pre j · top) (fun g g' h => reads g g' fun z a => h z (by rw [Pt.pre, Pt.after_none.2 a]; rfl))
    (fun g s y m z a => writes g s y m z fun c => a (by rw [Pt.pre, Pt.after_none.2 c]; rfl)) (fun y => dealt core n b (μ y)) (fun y => dealt core n' b' (μ' y))
    (fun g g' y h s σ x => ⟨near l (hμ y) g g' h s σ x, near l' (hμ' y) g g' h s σ x⟩)
    (fun y s σ x g w hw => hw.elim (own l (hμ y) s σ x g w) (own l' (hμ' y) s σ x g w)) same
/-- 2r - 1 uses of the rule for r digests, and idle uses up to the number for the longest chain. -/
theorem Cores.middle {rel : ℕ → ℝ → ℝ → Prop} (gr : Grading rel) (rule : Renews Pt.law game X.D (rel 1))
    (le : top ≤ R.more + 2 := by omega) : rel (2 * R.more + 5) (game (led π (dealt core 1 false (draws X 1)))) (game (led π (dealt core 1 true (draws X 1)))) := by
  let μ (j) (y : X.D) := (draws X j).map (update · j y)
  have e (j) : draws X (j + 1) = (unif _).bind (μ j) := PMF.bind_comm ..
  have hμ (j y) : ∀ hs ∈ (μ j y).support, hs j = y := fun hs m => by
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact update_self ..
  have up (b j) (l : j < top) :
      rel 1 (game (led π (dealt core (j + 2) b (draws X (j + 2))))) (game (led π (dealt core (j + 1) b (draws X (j + 1))))) := by
    have : draws X (j + 2) = (unif _).bind fun y => more (μ j y) (j + 1) := by rw [draws, e]; exact PMF.bind_bind ..
    rw [this, e]
    refine co.renews reads writes rule (j := j) (by omega) (by omega) (fun y hs m => ?_) (hμ j) fun y s σ x g =>
      co.digest _ _ _ _ _ _ _ _ l (hμ j y)
    obtain ⟨x, hx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [update_of_ne (by omega), hμ j y x hx]
  have all (b j) (l : j ≤ top) :
      rel j (game (led π (dealt core (j + 1) b (draws X (j + 1))))) (game (led π (dealt core 1 b (draws X 1)))) := by
    induction j with
    | zero => exact gr.refl _
    | succ j ih => have := gr.trans _ _ _ _ _ (up b j l) (ih (by omega)); rwa [add_comm 1 j] at this
  have last : rel 1 (game (led π (dealt core (top + 1) true (draws X (top + 1)))))
      (game (led π (dealt core (top + 1) false (draws X (top + 1))))) := by
    rw [e]
    exact co.renews reads writes rule (j := top) (by omega) (by omega) (hμ _) (hμ _) fun y s σ x g => co.plan _ _ _ _ _ _ (hμ _ y)
  have := gr.trans _ _ _ _ _ (gr.trans _ _ _ _ _ (gr.symm _ _ _ (all false _ le_rfl)) (gr.symm _ _ _ last)) (all true _ le_rfl)
  have idle : rel 1 (game (led π (dealt core 1 true (draws X 1)))) (game (led π (dealt core 1 true (draws X 1)))) := by
    rw [e]; exact co.renews reads writes rule (j := 0) (by omega) (by omega) (hμ _) (hμ _) fun _ _ _ _ _ => rfl
  have pad (k) : rel (top + 1 + top + k) (game (led π (dealt core 1 false (draws X 1)))) (game (led π (dealt core 1 true (draws X 1)))) := by
    induction k with
    | zero => exact this
    | succ k ih => exact gr.trans _ 1 _ _ _ ih idle
  have := pad (2 * (R.more + 2 - top))
  rwa [show top + 1 + top + 2 * (R.more + 2 - top) = 2 * R.more + 5 by omega] at this
end
variable {κ : Kit R X ζ} (dg : κ.Digests) [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
  {π : Tab X R → R.St → PMF (Option (X.Salt × Note R X × κ.Coin) × Ov X R)} {game : Srv (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt → ℝ}
  (reads : ∀ g g', (∀ z, z.after = none → g z = g' z) → π g = π g')
  (writes : ∀ g s, ∀ y ∈ (π g s).support, ∀ z, z.after ≠ none → y.2 z = none)
include dg ok
theorem cores : Cores (fun n b s σ (x : Note R X × κ.Coin) => κ.coreAt n b s σ x.1 x.2) (ζ.top R) :=
  ⟨fun _ _ _ _ _ _ _ _ m h => coreAt_congr dg ok m fun z _ => h z, fun _ _ _ _ _ _ _ m _ hw _ c => (coreAt_own dg ok m hw c).2,
    fun _ _ _ _ _ _ _ _ l h => step_digest dg ok fun hs m _ => Pt.pre_iff.2 (by rw [Chat.link_after (l.trans_le ζ.top_le.2), h hs m]),
    fun _ _ _ _ _ _ h => step_plan dg ok h fun _ => ⟨Pt.pre_iff.2 rfl, Pt.pre_iff.2 rfl⟩⟩
include reads writes
theorem middle {rel : ℕ → ℝ → ℝ → Prop} (gr : Grading rel) (rule : Renews Pt.law game X.D (rel 1)) :
    rel (2 * R.more + 5) (game (led π (κ.coreC 1 false (draws X 1)))) (game (led π (κ.coreC 1 true (draws X 1)))) :=
  (cores dg ok).middle reads writes gr rule ζ.top_le.2
end Kit
end Vrf.Vole
