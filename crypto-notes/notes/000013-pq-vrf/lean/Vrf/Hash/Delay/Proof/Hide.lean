import Vrf.Hash.Delay.Proof.Full
import Vrf.Hash.Delay.Proof.Unseen
import Vrf.Qrom.Statement.Hide
import Common.OracleGames.Proof.Chains
import Quantum.Lift.Proof.Mixture
/-! # From the programmed game to the ideal game, by the hiding lemma -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum Quantum.Textbook Function Family
open scoped ENNReal
variable {X ι κ Y α : Type}

theorem close_add {p t p' x e ε : ℝ} (h : Close t p' x e) (n : |p - t| ≤ ε) (t0 : 0 ≤ t) (p0 : 0 ≤ p') (e0 : 0 ≤ e) (x0 : 0 ≤ x) :
    Close p p' x (e + ε) := by
  obtain ⟨a, b⟩ := abs_sub_le_iff.1 n
  obtain ⟨c, d⟩ := abs_sub_le_iff.1 h.1
  refine ⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩, ?_, h.2.2.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _)⟩
  have := chains.2.1 p t p' 0 x ε e t0 (by linarith) ((abs_nonneg _).trans n) x0 (chains.1 _ _ _ (by linarith)) h.2.1
  rwa [zero_add, add_comm ε] at this
variable [Fintype ι] [Fintype Y] [Nonempty Y] (F : Family X ι κ Y) (c : (ι → Y) → Prop)
def hit (s : Set ι × (ι → Y)) : Call X ι κ → Prop
  | .ask x => c s.2 ∧ ∃ n, F.Live n ∧ ¬ F.Open s.1 n ∧ F.point n s.2 = x
  | _ => False
def games : Qrom.Games (fun _ : Call X ι κ => Y) fun _ : X ⊕ κ => Y where
  σ := Set ι × (ι → Y)
  start := (∅, ·) <$> sample (unif (ι → Y))
  host b a s := (fun r => (r.1, r.2, s.2)) <$> F.full (fun w => b = true ∧ c w) s.2 a s.1
  hit s a := pure (hit F c s a)
theorem serve_games (b) (p : Program (Call X ι κ) Y α) (S w) : p.serve ((games F c).host b) (S, w) =
    (fun r => (r.1, r.2, w)) <$> p.serve (F.full (fun w => b = true ∧ c w) w) S := by
  induction p generalizing S with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b S)
  | ask a k ih =>
    refine (Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem chance_games (b) (p : Program (Call X ι κ) Y α) (E : End ι Y α → Prop) :
    (games F c).chance (.random fun _ => unif Y) b p (fun a s => pure (E (a, s))) = pr (F.mixed (fun w => b = true ∧ c w) p) E := by
  rw [Qrom.Games.chance, Env.Pr, Env.law_random, pr_true', ← show _ = pr _ E from pr_map _ E id, mixed, random, ← lazy_map]
  congr 2
  refine congrArg (Prog.draw _) (funext fun w => ?_)
  show (p.serve ((games F c).host b) (∅, w)).bind _ = E <$> _
  rw [serve_games]; rfl
omit [Fintype ι] [Fintype Y] [Nonempty Y] in
theorem full_false (w) : F.full (fun w => false = true ∧ c w) w = F.delayed w := by
  funext a S; cases a <;> simp [full, delayed]
theorem mixed_false (p : Program (Call X ι κ) Y α) : F.mixed (fun w => false = true ∧ c w) p = F.ideal p := by
  simp only [mixed, ideal, full_false]
omit [Fintype ι] [Fintype Y] [Nonempty Y] in
theorem noDraw_read (w : ι → Y) (S x) : NoDraw (F.read w S x) := by
  unfold Family.read; split
  · cases Exists.choose _
    exacts [trivial, fun _ => trivial]
  · exact fun _ => trivial
theorem games_ok : (games F c).Ok Call.still Call.asks := by
  refine ⟨fun b a s ha => ?_, fun _ _ => trivial, fun g a s h => ?_⟩
  · cases a with
    | ask x =>
      refine ⟨_, ?_, Law.map_bind ..⟩
      split
      · unfold Family.readAll; cases F.route s.2 x
        exacts [trivial, fun _ => trivial]
      · exact noDraw_read ..
    | «show» i => cases ha
    | tip k => exact ⟨call (.inr k), fun _ => trivial, rfl⟩
  · cases a with
    | ask x =>
      have n : ¬ hit F c s (.ask x) := fun a => by
        have := congrArg PMF.support (h.resolve_left (by simp))
        exact (Set.singleton_injective ((PMF.support_pure _).symm.trans (this.trans (PMF.support_pure _))) ▸ a :)
      simp only [games, full, true_and, Bool.false_eq_true, false_and, if_false]
      split_ifs with a
      · rw [F.readAll_eq _ s.1 x fun b => n ⟨a, b⟩]
      · rfl
    | «show» i => rfl
    | tip k => rfl
theorem serve_watch (p : Program (Call X ι κ) Y α) (s) : p.serve ((games F c).watch Call.still) (s, False) =
    (fun r => (r.1, r.2, False)) <$> p.serve ((games F c).host false) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask a k ih =>
    have : (games F c).watch Call.still a (s, False) = (fun r => (r.1, r.2, False)) <$> (games F c).host false a s := by
      cases a <;> simp [Qrom.Games.watch, games, hit]
    rw [Prog.serve, this]
    refine (Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem pr_watch (p : Program (Call X ι κ) Y α) (out : α × (games F c).σ × Prop → Prop) :
    (Env.random fun _ => unif Y).Pr (do let r ← p.serve ((games F c).watch Call.still) (← (games F c).start, False); pure (out r)) =
      pr (F.ideal p) fun r => out (r.1, r.2, False) := by
  rw [← mixed_false F c, ← chance_games]
  simp only [serve_watch, Qrom.Games.chance, bind_map_left]
variable {F} {ε δ : ℝ}
theorem delaysOn_of (H : Qrom.Hide) : DelaysOn := fun X ι κ Y _ _ _ F ε δ₀ ok calm δ hid α p j q d h E hE cnt => by
  let c := fun w => F.good w ∧ calm w
  have key := (H _ _ _ _ _ (games F c) (.random fun _ => unif Y) p (fun a s => pure (E (a, s))) _ _ j q d h δ hid.1
    ((Quantum.Lifting.mixtures.1 _ _ _).2 _) (games_ok F c) (fun P => ?_) cnt).1
  · have ev : (games F c).event (.random fun _ => unif Y) Call.still p = 0 :=
      (pr_watch F c p fun r => r.2.2).trans (by simp [pr])
    rw [ev, add_zero, chance_games, chance_games, mixed_false,
      mixed_on (c' := F.good) p fun r e => by simp [c, hE r e]] at key
    have := hid.1
    exact close_add key (near ok p E) ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by positivity) (by positivity)
  · have e := pr_watch F c P fun r => Call.still r.1 ∧ Call.asks r.1 ∧ ¬ r.2.2 ∧ hit F c r.2.1 r.1
    refine le_trans (le_of_eq (congrArg _ rfl)) (e.trans_le ?_)
    refine unseen _ _ _ _ F ε δ₀ ok _ P _ δ fun a S w => ?_
    cases a with
    | ask x => exact le_trans (pr_mono _ fun u a => by exact ⟨a.2.2.2.1.1, a.2.2.2.1.2, a.2.2.2.2⟩) (hid.2 S w x)
    | «show» i => simpa [pr] using hid.1
    | tip k => simpa [pr] using hid.1
theorem delays_of (H : Qrom.Hide) : Delays := fun _ _ _ _ _ _ _ F ε δ ok α p j q d h E =>
  delaysOn_of H _ _ _ _ F ε δ ok (fun _ => True) δ ⟨ok.nonneg, fun S w x => by simpa using ok.hidden S w x⟩ α p j q d h E
    fun _ _ => trivial
end Vrf.Hash.Delay
