import Vrf.Qrom.Witness.Until
import Vrf.Qrom.Witness.Given
import Vrf.Qrom.Witness.Played
import Vrf.Qrom.Witness.Plant
import Vrf.Qrom.Until
/-! # The planting and hiding lemmas, reprogramming and budgets on small games, for every counted program

Each clause is one of the listed claims at a game that meets its premises, so it fixes that claim's bound and counts. -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open scoped ENNReal

/-- The bound of the planting lemma at ε = ε'. -/
def rooted (j q d h : ℕ) (ε : ℝ) : ℝ := (√(ε + h * ε) + 2 * √(j * q * d * ε)) ^ 2
/-- Plant, Lucky and PlantFrom on four points with the share 1/16. The first vector may have any norm. -/
def PlantPlain : Prop := ∀ j q d h : ℕ, (∀ p, Counted all all j q d h p → wins whole id p needle ≤ rooted j q d h (1 / 16) ∧
    wins whole id p needle ≤ Core.work (j * q) d (h + 1) * (1 / 16) ∧ finds p ≤ Core.work (j * q) d (h + 1) * (1 / 16) ∧
    (Core.table whole id).Pr (p >>= verify) ≤ wins whole id p needle) ∧
  ∀ (S : Regs) (t : Tree S (Fin 4) Hay (Fin 4)) ψ, t.Caps all (Reads all all · j) q d h →
    mean whole (fun w => mean (fixed w (t.shadow ψ)) (fun y => ind (needle w y)) * .ofReal (mass ψ)) ≤
      .ofReal (rooted j q d h (1 / 16 * mass ψ))
/-- Family on the eight hosts of Hosts, and LuckyBeside on the game of Beside, where the second oracle is free. -/
def FamilyPlain : Prop := ∀ j q d h : ℕ, (∀ p : Prog (Fin 8) (fun _ => Bool) (Fin 8), Counted all all j q d h p →
    ∑' i, unif (Fin 8) i * mean (lawWith (fun x (s : Unit) => .pure (decide (x = i), s)) p ()) (fun y => ind (y.1 = i)) ≤
      .ofReal (rooted j q d h (1 / 8))) ∧
  ∀ p : Prog (Fin 4 ⊕ Unit) (Two Hay fun _ => Fin 16) (Fin 4), Counted all (Sum.elim all fun _ => false) j q d h p →
    (Core.beside (.random hay) (Core.table (unif (Fin 16)) fun w _ => w)).Pr
      (p >>= fun y => .ask (.inl y) fun u => .ask (.inr ()) fun v => .ret (u = v)) ≤ Core.work (j * q) d (h + 1) * (1 / 16)
/-- Both clauses of Hide and of HideTables at ε = 1/8. -/
def Eighth (P P' : ℝ) (j q d h : ℕ) : Prop :=
  Textbook.Close P P' (2 * √(j * q * d * (1 / 8))) (h * (1 / 8)) ∧ |P - P'| ≤ √(Core.work (j * q) d h * (1 / 8))
/-- Hide, HideTables and CloseSamples on one marked point among eight, and on bits that are true with chance 1/8. -/
def HidePlain : Prop := ∀ j q d h : ℕ,
  (∀ (α : Type) (p : Prog (Fin 8) (fun _ => Bool) α), Counted all all j q d h p →
    (∀ out, Eighth (spot.chance .closed true p out) (spot.chance .closed false p out) j q d h) ∧
    ∀ win, Eighth (wins (unif (Fin 8)) (fun w x => decide (x = w)) p win) (wins (unif _) (fun _ _ => false) p win) j q d h) ∧
  ∀ (X : Type) (p : Prog X (fun _ => Bool) Prop), Counted all all j q d h p →
    let tilt := (Env.random fun _ => (unif (Fin 8)).map fun v => decide (v = 0)).Pr p; let flat := (Env.random fun _ => .pure false).Pr p
    |tilt - flat| ≤ min (h * (1 / 8) + 2 * √(j * q * d * (1 / 8))) √(Core.work (j * q) d h * (1 / 8)) ∧
    |flat - tilt| ≤ min (2 * (h * (1 / 8) + 2 * √(j * q * d * (1 / 8)))) (2 * √(Core.work (j * q) d h * (1 / 8)))
/-- The draw is a bit and a point. The second game tells the bit. -/
def halves : Games (fun _ : Fin 8 => Bool) Nothing := ⟨(Bool × Fin 8) × Unit, do let w ← sample (unif _); pure (w, ← pure ()),
  fun b x u => if b then pure (xor u.1.1 (x = u.1.2), u) else (fun r => (r.1, u.1, r.2)) <$> pure (u.1.1, u.2), fun u x => pure (x = u.1.2)⟩
/-- Given with a view that the second game reads, Cells on any set of points, and Until at the host that tells nothing. The last
test reads the state at the end of the run. -/
def HiddenPlain : Prop := halves.Hidden .closed all all (1 / 8) ∧
  (∀ X : Type, (shows X).Hidden (.random fun _ => unif _) (!·.1) (!·.1) (1 / 8) ∧
    ∀ b x, (shows X).chance (.random fun _ => unif _) b (call (true, x)) (fun _ (s : List X) => pure (s = [x])) = 1) ∧
  let G := swapped warned fun _ s => pure (0, s)
  (∀ o ε, G.Hidden .closed (·.isSome) o ε → warned.Hidden .closed (·.isSome) o ε) ∧
    ∀ (α : Type) (p : Prog _ _ α), warned.event .closed (·.isSome) p = G.event .closed (·.isSome) p
/-- Reprograms at the counts of Reprogrammed, where s = 2, and Adds and Larger for two oracles. -/
def PlayedPlain : Prop :=
  (∀ D : Reprogram.Player (Fin 101) Unit (ZMod 2) Bool, Counted (· matches .ask _) (· matches .ask _) 1 2 2 0 D →
    Law.Calls (· matches .set _) D 1 → Reprogram.masses D (fun _ => none) ≤ .ofReal (1 / 101) ∨ Reprogram.Sets (.ofReal (1 / 101)) D 1 →
    Reprogram.gap D ≤ √(2 / 101) + 1 / 101) ∧
  (∀ (D : ReprogramMany.Player (Fin 101) Unit (ZMod 2) Bool) b, Counted (· matches .ask _) (· matches .ask _) 1 2 2 0 D →
    ReprogramMany.Sets (.ofReal (1 / 101)) D 1 →
    √(ReprogramMany.chance b D) ≤ √(ReprogramMany.chance (!b) D + 2 / 101) + √(2 / 101)) ∧
  ∀ (q q' d h h' : ℕ) (ε ε' : ℝ), 0 ≤ ε → 0 ≤ ε' → let W := Core.work (q + q' : ℕ) d (h + h' : ℕ)
    Core.work q d h * ε + Core.work q' d h' * ε' ≤ W * max ε ε' ∧ √(Core.work q d h * ε) + √(Core.work q' d h' * ε') ≤ √(W * (ε + ε'))
def RuleClaim : Prop := PlantPlain ∧ FamilyPlain ∧ HidePlain ∧ HiddenPlain ∧ PlayedPlain

theorem plantPlain : PlantPlain := fun j q d h => by
  obtain ⟨r, c, l, cov, ld, hp, -⟩ := premises
  refine ⟨fun p u => ?_, fun S t ψ u => ?_⟩
  · obtain ⟨a, b, e⟩ := planting.1 _ _ _ _ whole id planted needle p all j q d h (1 / 16) (1 / 16) (by norm_num) (by norm_num) u cov
      (fun _ _ v => absurd rfl v) ((mean_mono _ fun w _ => ld w).trans (mean_const ..).le) ((mean_mono _ fun w _ => hp w).trans (mean_const ..).le)
    refine ⟨a, by simpa using b 1 (by norm_num), by
      simpa [finds] using luckyAnswers.1 _ _ _ hay needle p verify all j q d h 1 (1 / 16) (by norm_num) r u c fun g _ y _ => l g y,
      e verify fun w _ y _ v => ?_⟩
    exact of_eq_true ((PMF.mem_support_pure_iff _ _).1 v).symm
  · have m : 0 ≤ mass ψ := mass_nonneg ψ
    have k {f : Table Hay → ℝ≥0∞} (e : ∀ w, f w ≤ .ofReal (1 / 16)) : mean whole (fun w => f w * .ofReal (mass ψ)) ≤ .ofReal (1 / 16 * mass ψ) :=
      (mean_mono _ fun w _ => mul_le_mul_left (e w) _).trans (by rw [mean_const, ENNReal.ofReal_mul (by norm_num)])
    exact planting.2.1 _ _ _ _ whole id planted needle S t (fun _ => ψ) all j q d h _ _ (by positivity) (by positivity) u cov
      (fun _ _ v => absurd rfl v) (fun _ _ _ => rfl) (k ld) (k hp)
theorem familyPlain : FamilyPlain := fun j q d h => by
  have e : ENNReal.ofReal (1 / 8) = 8⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  obtain ⟨-, s, l, o, -⟩ := hosts
  refine ⟨fun p u => ?_, fun p u => ?_⟩
  · exact planting.2.2.1 _ _ _ _ _ (fun _ s => .pure (false, s)) (fun i x (s : Unit) => .pure (decide (x = i), s)) (unif (Fin 8))
      (fun i y => ind (y.1 = i)) p () all all j q d h (1 / 8) (1 / 8) (by norm_num) (by norm_num) u (fun _ _ _ => ⟨_, rfl⟩) s
      (fun _ _ _ v => absurd rfl v) (fun x s => e ▸ l x s) (fun _ _ => ind_le_one _) fun y => e ▸ o y.1
  · simpa using luckyAnswers.2.1 _ _ _ _ _ (fun _ : Unit => Fin 16) hay (unif (Fin 16)) (fun w _ => w) (fun w g z => g z = w) p
      (fun y => .ask (.inl y) fun u => .ask (.inr ()) fun v => .ret (u = v)) all j q d h 1 (fun _ => 1 / 16) (1 / 16) (by norm_num)
      (fun w => ⟨by norm_num, rare w⟩) (mean_const ..).le u beside.2.1 fun g _ w _ y _ r hr v => by
        cases (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨y, by simp, v⟩
theorem hidePlain : HidePlain := fun j q d h => by
  refine ⟨fun α p u => ⟨fun out => ?_, fun win => ?_⟩, fun X p u => ⟨le_min_iff.2 ?_, le_min_iff.2 ?_⟩⟩
  · simpa only [Eighth, event_all, add_zero] using
      hides.1 _ _ _ _ _ spot .closed p out all all j q d h (1 / 8) (by norm_num) spotted.1 spotted.2.1 spotted.2.2.1 u
  · exact hides.2.1 _ _ Unit _ _ (unif (Fin 8)) (fun _ => ()) (fun w x => decide (x = w)) (fun _ _ => false) p win all j q d h (1 / 8)
      (by norm_num) u (fun _ _ v => absurd rfl v) viewed.1
  · exact (closeSamples _ _ _ _ p all j q d h (1 / 8) (by norm_num) u fun _ v => absurd rfl v).1 fun _ => closeBits.1 ()
  · rw [abs_sub_comm]
    exact (closeSamples _ _ _ _ p all j q d h (1 / 8) (by norm_num) u fun _ v => absurd rfl v).2 fun _ => closeBits.2.1 ()
theorem hiddenPlain : HiddenPlain := by
  refine ⟨hidden.2.1 _ _ _ Bool _ _ _ _ (unif (Bool × Fin 8)) Prod.fst (fun _ => pure ()) (fun k _ s => pure (k, s)) _ _ all all
    (fun _ => .ofReal (1 / 8)) _ (by norm_num) spotted.1 (mean_const ..).le fun k g s x _ _ => le_of_eq ?_,
    fun X => ⟨?_, fun b x => ?_⟩, untilShown _ _ _ _ warned _ _ _ spotted.1 (fun _ _ => trivial) untilEvent.2.2.1⟩
  · have (P : Prop) : fixed g (pure P : Prog Empty Nothing Prop) True = ind P := (mean_ind_true _).symm.trans (mean_pure _ ind)
    simp only [this, mean_unif_prod, mean_mul, mean_const, eighth']
    simp only [mul_comm _ (ENNReal.ofReal (1 / 8)), mean_mul]
  · obtain ⟨o, a, b, c, e, -⟩ := shown X
    exact hidden.2.2 _ _ _ _ _ (shows X) Prod.snd (fun (s : List X) x => x ∈ s) _ _ _ (by norm_num) o.2.1 a b (fun g s x _ _ => c g s x)
      fun g s x _ _ => e g s x
  · unfold Games.chance
    rw [Env.Pr, Env.law_random, ← mean_ind_true]
    refine (congrArg _ ((congrArg (mean · ind) (lazy_ask_none (z := x) _ rfl)).trans ((mean_bind ..).trans
      ((congrArg _ (funext fun v => (mean_pure _ ind).trans (ind_pos rfl))).trans (mean_const _ 1))))).trans rfl
theorem playedPlain : PlayedPlain := by
  refine ⟨fun D u c m => ?_, fun D b u s => ?_, fun q q' d h h' ε ε' e e' => ⟨?_, ?_⟩⟩
  · obtain ⟨x, y⟩ := (reprogramming _ _ _ 1 2 2 0 1).1 D (by convert u using 1 <;> (funext x; cases x <;> rfl))
      (by convert c using 1; funext x; cases x <;> rfl)
    rcases m with m | m
    · exact ((x _ (by norm_num) m).trans (min_le_left ..)).trans_eq (by norm_num)
    · exact ((y _ (by norm_num) m).trans (min_le_left ..)).trans_eq (by norm_num)
  · have := (reprogramming _ _ _ 1 2 2 0 1).2 D _ (by norm_num) (by convert u using 1 <;> (funext x; cases x <;> rfl)) s b
    norm_num [Near] at this ⊢; exact this
  · simpa using larger (Fin 2) ![q, q'] ![d, d] ![h, h'] ![ε, ε'] (q + q') d (h + h') (max ε ε') (by simp) (by simp [Fin.forall_fin_two])
      (by simp) (e.trans (le_max_left ..)) (by simp [Fin.forall_fin_two])
  · simpa using (counting.2.2.2 (Fin 2) ![q, q'] ![d, d] ![h, h'] ![ε, ε'] (q + q') d (h + h') (by simp) (by simp [Fin.forall_fin_two])
      (by simp) (by simp [Fin.forall_fin_two, e, e'])).2
theorem ruleClaim : RuleClaim := ⟨plantPlain, familyPlain, hidePlain, hiddenPlain, playedPlain⟩
end Vrf.Qrom.Witness
