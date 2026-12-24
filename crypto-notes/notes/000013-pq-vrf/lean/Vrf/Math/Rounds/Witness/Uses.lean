import Vrf.Math.Rounds.Witness.Games
import Vrf.Math.Rounds.Proof.Systems
/-! # Witnesses and controls for chains and proof systems -/
noncomputable section
namespace Vrf.Rounds.Wit
open Classical Common Nizk Function
open scoped ENNReal
abbrev Pair := Fin 32 × Fin 32
/-- A state holds a digest and a challenge. A transcript is doomed until a challenge equals the statement. -/
def aim : Chain (Fin 32) Unit (Fin 32) Pair (Fin 32) := ⟨Prod.fst, fun y => some y.2, fun s t => ∀ e ∈ t, e.2 ≠ s⟩
def oracle : Env (Empty ⊕ (Fin 32 ⊕ Fin 32 × Unit)) (Two (fun _ => Unit) fun _ => Pair) := rom Env.closed fun _ => unif Pair
/-- It reads the challenge after the digest 0, and names it as the statement. -/
def late : World (G := Empty) (fun _ => Unit) (fun _ : Fin 32 ⊕ Fin 32 × Unit => Pair) (Fin 32 × List Unit) :=
  (fun y : Pair => (y.2, [()])) <$> call (Sum.inr (Sum.inr (0, ())))
/-- aim meets the premises at ε = γ = 1/32, and one message escapes with chance 1/32. With a doomed set that each challenge
ends, or with a constant digest, a player escapes surely. -/
def Chains : Prop := (∀ d, chance (unif Pair) (aim.digest · = d) ≤ 1 / 32) ∧
  (∀ s t m, aim.doomed s t → chance (unif Pair) (fun y => ∃ c ∈ aim.pick y, ¬ aim.doomed s ((m, c) :: t)) ≤ 1 / 32) ∧
  oracle.Pr (aim.escapes (pure (0, [()]))) = 1 / 32 ∧ bound (1 / 32) (1 / 32) 1 1 (1 + 1 + 1) < 1 ∧
  oracle.Pr (Chain.escapes { aim with doomed := fun _ t => t = [] } (pure (0, [()]))) = 1 ∧
  oracle.Pr (Chain.escapes { aim with digest := fun _ => 0 } late) = 1

/-- Only the statement false has a witness. A proof is a point, which passes if its answer is zero or the statement is
false. If sets holds, the simulator programs zero at the point 0, which serves both statements. -/
def lottery (sets : Bool) : System (fun (s : Bool) (_ : Unit) => s = false) (Val (Z := ℕ)) ℕ Unit where
  prove _ _ := pure (some 0)
  verify s π := (fun v => !s || v = 0) <$> call π
  once := False
  σ := Bool
  start := false
  set | true, 0 => some 0 | _, _ => none
  simulate _ u := pure (some 0, u || sets)
  secret _ := ()
  guess _ _ := []
  extract _ _ _ := some ()
def zero : Luck (Val (Z := ℕ)) Unit := ⟨loose, fun _ => [], fun _ _ v => v = 0⟩
/-- Both forms meet all premises but Apart. A false statement passes with the chance of the bound. The form that programs
is not apart, and one simulated proof then makes the false statement pass surely. -/
def Proofs : Prop := zero.game.Ok ν (1 / 32) 0 0 1 ∧
  (∀ b, (lottery b).Lawful 0 0 1 0 ∧ zero.game.Ends (lottery b) ∧ zero.game.Yields (lottery b) ∧
    (lottery b).sound (rom Env.closed ν) (pure (true, 0)) = bound (1 / 32) 0 0 1 (0 + 1)) ∧ Apart (lottery false) ∧
  (lottery true).simExt (rom Env.closed ν) (call (Try.simulate false) >>= fun _ => call (Try.check true 0)) = 1 ∧
  (lottery true).simSound (rom Env.closed ν) (call (Try.simulate false) >>= fun _ => call (Try.check true 0)) = 1
/-- The types in the claims have members, the newest entry of a log counts, and the bound has its stated form. -/
def Pins : Prop := (∀ (Z D S M C Y : Type) (V : Z → Type), Nonempty (Links V D) ∧ Nonempty (Game V D) ∧ Nonempty (Luck V D) ∧
    (Nonempty D → Nonempty (Chain S M C Y D))) ∧
  table (V := Val (Z := Unit)) [⟨(), 1⟩, ⟨(), 2⟩] () = some 1 ∧
  (∀ v, look (V := Val (Z := Unit)) (fun _ => v) (call ()) = v) ∧
  ∀ q : ℕ, bound (1 / 2 ^ 128) (1 / 2 ^ 256) 2 1 q ≤ q / 2 ^ 128 + 3 * q ^ 2 / 2 ^ 256

theorem snd_hit (a : Fin 32) : mean (unif Pair) (fun y => ind (y.2 = a)) = 32⁻¹ := by
  rw [mean_unif_prod]; simp only [hit, mean_const]
theorem pr_closed {Z : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) (p : World (G := Empty) (fun _ => Unit) V Prop) :
    (rom Env.closed μ).Pr p = (mean (lawWith (rom Env.closed μ).answer p ((), fun _ => none)) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean]; exact congrArg _ ((mean_map _ _ _).trans (mean_pure _ _))
theorem ask_new {Z α : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) {z : Z} {T : Table V} (h : T z = none)
    (k : V z → World (G := Empty) (fun _ => Unit) V α) (F) :
    mean (lawWith (rom Env.closed μ).answer (.ask (.inr z) k) ((), T)) F =
      mean (μ z) fun v => mean (lawWith (rom Env.closed μ).answer (k v) ((), update T z (some v))) F :=
  (mean_bind _ _ _).trans ((mean_rom_inr Env.closed z () T _).trans (by rw [ro_none μ h, mean_map]))
theorem ask_old {Z α : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) {z : Z} {T : Table V} {v : V z} (h : T z = some v)
    (k : V z → World (G := Empty) (fun _ => Unit) V α) (F) :
    mean (lawWith (rom Env.closed μ).answer (.ask (.inr z) k) ((), T)) F =
      mean (lawWith (rom Env.closed μ).answer (k v) ((), T)) F :=
  (mean_bind _ _ _).trans ((mean_rom_inr Env.closed z () T _).trans (by rw [ro_some μ h, mean_pure]))

theorem chains : Chains := by
  refine ⟨fun d => ?_, fun s t m h => ?_, ?_, by norm_num [bound], ?_, ?_⟩
  · rw [chance_eq, mean_unif_prod]
    simp only [aim, mean_const, hit]; simp
  · rw [chance_eq, (congrArg _ (funext fun y => ind_congr (by
      simp only [aim, Option.mem_def, Option.some.injEq, exists_eq_left', List.forall_mem_cons, not_and_or, not_not]
      exact or_iff_left (not_not.2 h)))).trans (snd_hit s)]
    simp
  · refine (pr_closed _ _).trans ((congrArg _ ((ask_new _ rfl _ _).trans (c := 32⁻¹) ?_)).trans (by simp))
    refine (mean_congr _ (g' := fun _ => _) fun a _ => (ask_new _ (by simp) _ _).trans ?_).trans (mean_const _ _)
    refine Eq.trans (mean_congr _ fun y _ => ?_) (snd_hit 0)
    refine (mean_pure _ _).trans ?_
    exact ind_congr (by simp [aim, eq_comm])
  · refine (pr_closed _ _).trans ((congrArg _ ((ask_new _ rfl _ _).trans (c := 1) ?_)).trans (by simp))
    refine (mean_congr _ (g' := fun _ => _) fun a _ => (ask_new _ (by simp) _ _).trans ?_).trans (mean_const _ _)
    refine Eq.trans (mean_congr _ fun y _ => ?_) (mean_const _ _)
    refine (mean_pure _ _).trans ?_
    exact ind_pos (by simp)
  · refine (pr_closed _ _).trans ((congrArg _ ((ask_new _ rfl _ _).trans (c := 1) ?_)).trans (by simp))
    refine (mean_congr _ (g' := fun _ => _) fun a _ => (ask_new _ (by simp) _ _).trans ?_).trans (mean_const _ _)
    refine (mean_congr _ (g' := fun _ => _) fun b _ => (ask_old _ (v := a) (by simp) _ _).trans ?_).trans (mean_const _ _)
    exact (mean_pure _ _).trans (ind_pos (by simp [aim]))

theorem proofs : Proofs := by
  have acc : ∀ b s π T, ¬ zero.game.Won T → look T ((lottery b).verify s π) = some true → s = false := fun b s π T nw h => by
    rw [show (lottery b).verify s π = _ <$> call π from rfl, look_map, look_call] at h
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 h
    cases s
    · rfl
    · exact (nw ⟨π, v, hv, show v = 0 by simpa using e⟩).elim
  refine ⟨single _ _ _ zero ν _ 0 0 (by norm_num) ⟨fun _ _ => (chance_none _ fun _ _ => by simp [zero, loose]).le,
      fun _ => by simp [zero, loose], by simp [zero], fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ => (chance_hit 0).le⟩,
    fun b => ⟨?_, fun s π T _ _ nw h => ⟨(), acc b s π T nw h⟩,
      fun s π T L _ _ nw l h => ⟨(), rfl, acc b s π T nw (look_mono l.1 h)⟩, ?_⟩,
    ⟨fun _ _ => false, fun s u z => .inl ?_, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩
  · exact { start := fun _ => rfl, plain := fun _ _ _ => trivial, guesses := fun _ _ => le_rfl, prove := fun _ _ => trivial,
            verify := fun _ _ => ⟨le_rfl, fun _ => trivial⟩, simulate := fun _ _ => trivial, refl := fun _ => rfl }
  · refine (pr_closed _ _).trans ((congrArg _ ((ask_new _ rfl _ _).trans (c := 32⁻¹) ?_)).trans (by simp [bound]))
    refine Eq.trans (mean_congr _ fun y _ => ?_) (hit 0)
    refine (mean_pure _ _).trans ?_
    exact ind_congr (by simp)
  · cases u <;> rfl
  · refine (pr_closed _ _).trans ((congrArg _ ?_).trans ENNReal.toReal_one)
    refine (mean_pure _ _).trans ?_
    exact ind_pos (.inr ⟨⟨rfl, by simp [lottery]⟩, by simp⟩)
  · refine (pr_closed _ _).trans ((congrArg _ ?_).trans ENNReal.toReal_one)
    refine (mean_pure _ _).trans ?_
    exact ind_pos (.inr ⟨⟨rfl, by simp [lottery]⟩, by simp⟩)

theorem pins : Pins :=
  ⟨fun _ _ _ _ _ _ _ => ⟨⟨⟨fun _ _ => none, fun _ => ∅⟩⟩, ⟨⟨⟨fun _ _ => none, fun _ => ∅⟩, fun z => [z], fun _ => False⟩⟩,
    ⟨⟨⟨fun _ _ => none, fun _ => ∅⟩, fun _ => [], fun _ _ _ => False⟩⟩, fun ⟨d⟩ => ⟨⟨fun _ => d, fun _ => none, fun _ _ => True⟩⟩⟩,
    by simp, fun v => look_call (), fun q => by unfold bound; push_cast; nlinarith [sq_nonneg (q : ℝ)]⟩
end Vrf.Rounds.Wit
