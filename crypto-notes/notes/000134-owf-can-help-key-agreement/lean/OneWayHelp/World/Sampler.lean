import OneWayHelp.World.Simulation
import OneWayHelp.World.Sessions
import OneWayHelp.World.Preimages

/-!
# The inverter samples preimages

Proposition 11.1. An algorithm that is run by the ground rules leaves a record in each large session, so the inverter
samples its preimages. By Lemma 11.2 these are almost always the preimages under the algorithm itself.
-/

noncomputable section
namespace OneWayHelp
open Cryptography Function

/-! ## The records of a run -/

namespace Layer
variable {κ : Param} (Z : Layer κ) (l : List (Visit κ))

/-- The record that the visits `l` leave in the session `σ`. -/
def record (σ : Session κ) : Record κ :=
  ((pickOne fun a => .inl (Z.alice σ a, σ.2) ∈ l).map fun a => (a, (Z.session σ).answerA a),
    (pickOne fun b => .inr (Z.bob σ b, σ.1) ∈ l).map fun b => (b, (Z.session σ).answerB b))

theorem record_available (σ : Session κ) : Z.record l σ ∈ (Z.session σ).records := by
  constructor <;> intro a x h <;> obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h <;> cases e <;> rfl

variable {Z l} {D : Session κ → SessionData κ}

theorem record_congr {σ : Session κ} (h : Z.record l σ ∈ (D σ).records) :
    { Z with session := D }.record l σ = Z.record l σ :=
  Prod.ext (Option.map_congr fun a ha => congrArg _ (h.1 a _ (congrArg (Option.map _) ha)).symm)
    (Option.map_congr fun b hb => congrArg _ (h.2 b _ (congrArg (Option.map _) hb)).symm)

/-- If no two keys collide, the records hold everything that the visits have seen. -/
theorem Distinct.agreeOn (distinct : Z.Distinct l) (h : ∀ σ, Z.record l σ ∈ (D σ).records) :
    ∀ v ∈ l, { Z with session := D }.AgreeOn Z v := by
  rintro (q | q) seen
  · have only : pickOne (fun a => .inl (Z.alice ((Z.keyA q.1).1, q.2) a, q.2) ∈ l) = some (Z.keyA q.1).2 :=
      pickOne_eq_some (by simpa [Layer.alice] using seen) fun a ha => congrArg Prod.snd <|
        Z.keyA.symm_apply_eq.1 (distinct.alice (mem_usedA ha) (mem_usedA seen) (by simp [Layer.alice]))
    exact ⟨rfl, ((h ((Z.keyA q.1).1, q.2)).1 _ _ (congrArg (Option.map _) only)).symm⟩
  · have only : pickOne (fun b => .inr (Z.bob (q.2, (Z.keyB q.1).1) b, q.2) ∈ l) = some (Z.keyB q.1).2 :=
      pickOne_eq_some (by simpa [Layer.bob] using seen) fun b hb => congrArg Prod.snd <|
        Z.keyB.symm_apply_eq.1 (distinct.bob (mem_usedB hb) (mem_usedB seen) (by simp [Layer.bob]))
    exact ⟨rfl, ((h (q.2, (Z.keyB q.1).1)).2 _ _ (congrArg (Option.map _) only)).symm⟩

end Layer

namespace Simulation
variable {α Y K : Type} (B : Finset Param) (s : ℕ)

/-- The run of `a` for `s` queries, as a function of the large sessions. The rest of the world is that of `Z`. -/
def recorded [Nonempty α] (Z : World) (a : QueryAlg (Σ κ, Query (Helper κ)) (Σ κ, Answer (Helper κ)) α) :
    Recorded (paramOf B) α where
  record D σ := (Z.withSessions D σ.1.val).record ((after B (Z.withSessions D) a s).log σ.1.val) σ.2
  output D := (after B (Z.withSessions D) a s).output
  available D σ := congrFun (Z.sessions_withSessions D) σ ▸ Layer.record_available ..
  determined D D' h := by
    have available (κ : Param) (large : κ ∈ B) (σ : Session κ) :
        (Z.withSessions D κ).record ((after B (Z.withSessions D) a s).log κ) σ ∈
          ((Z.withSessions D').sessions B ⟨⟨κ, large⟩, σ⟩).records := by
      rw [World.sessions_withSessions]
      exact h ⟨⟨κ, large⟩, σ⟩
    have alike : LooksAlike B (Z.withSessions D) (Z.withSessions D') (after B (Z.withSessions D) a s) :=
      ⟨fun κ small => (Z.withSessions_of_notMem D' small).trans (Z.withSessions_of_notMem D small).symm,
        fun κ large => (log_after ..).2.agreeOn (available κ large), fun _ _ _ _ h => ⟨h.alice, h.bob⟩⟩
    rw [alike.after_eq]
    exact ⟨funext fun σ => Layer.record_congr (D := (Z.withSessions D' σ.1.val).session) (available _ σ.1.2 σ.2), rfl⟩

theorem recorded_congr [Nonempty α] {Z Z' : World}
    (h : ∀ D : Sessions (paramOf B), Z'.withSessions D = Z.withSessions D) :
    recorded (α := α) B s Z' = recorded B s Z := funext fun a => by simp only [recorded, h]

/-! ## The sampler -/

variable [Nonempty Y] [Nonempty K] (A : Law (QueryAlg (Σ κ, Query (Helper κ)) (Σ κ, Answer (Helper κ)) (Y × K))) (r : ℕ)

/-- Given `y`, sample the rest of the output of `A`, with `r` calls of the inverter. -/
def sampler (Z : World) : Y → Law K := Recorded.sample (A.map (recorded B s Z)) r (Z.sessions B)

theorem sampler_stable {κ : Param} (large : κ ∈ B) (y : Y) :
    StableAt κ (r * (200 / 2 ^ κ.val)) fun Z => sampler B s A r Z y := by
  intro Z L σ act fresh
  let τ : LargeSession B := ⟨⟨κ, large⟩, σ⟩
  have here : World.sessions B (update Z κ L) τ = L.session σ := congrArg (Layer.session · σ) (update_self κ L Z)
  have changed (o : Outcome κ) :
      update Z κ (L.replace σ act o) = World.withSession (update Z κ L) τ ((L.session σ).replace act o) := by
    simp only [World.withSession, τ, update_self, update_idem, Layer.replace]
  have stable :=
    Recorded.sample_stable (A.map (recorded B s (update Z κ L))) r (World.sessions B (update Z κ L)) y τ act
  rw [here] at stable
  refine le_of_eq_of_le (Law.ex_congr _ fun o => ?_) (stable fresh)
  dsimp only
  rw [changed, sampler, sampler, World.sessions_withSession, recorded_congr B s (World.withSessions_withSession _ _ _)]

theorem ex_samplingError_le {ν : Law World} (uniform : ∀ κ ∈ B, UniformAt κ ν)
    (few : ∀ a ∈ A.support, ∀ Z, (a.asked (oracle Z)).length ≤ s) {ε : ℝ} (large : ∑ κ ∈ B, (1 / 2 ^ κ.val : ℝ) ≤ ε)
    (small : ε ≤ 1 / 4) :
    (ν.ex fun Z => samplingError (A.map fun a => a.run (oracle Z)) (sampler B s A r Z)) ≤
      2 * (s * (2 * s + 1) * ε) + ((3 / 4) ^ r + ε) := by
  let simulated (Z : World) : Law (Y × K) := Recorded.outputs (A.map (recorded B s Z)) (Z.sessions B)
  have faithful : (ν.ex fun Z => statDist (A.map fun a => a.run (oracle Z)) (simulated Z)) ≤ s * (2 * s + 1) * ε := by
    simp only [simulated, Recorded.outputs, Law.map_map, recorded, World.withSessions_sessions]
    refine (ν.ex_mono fun Z => (close_map_map _ _ _).statDist_le).trans ((Law.ex_comm ..).trans_le ?_)
    refine A.ex_le_const_support fun a ha => (pr_output_ne B a uniform (few a ha)).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left large (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ => by ring
  have accurate : (ν.ex fun Z => samplingError (simulated Z) (sampler B s A r Z)) ≤ (3 / 4) ^ r + ε := by
    refine (World.ex_withSessions uniform _).trans_le (ν.ex_le_const fun Z => ?_)
    simp only [simulated, sampler, World.sessions_withSessions, recorded_congr B s (Z.withSessions_withSessions _)]
    exact Recorded.ex_samplingError_le _ r ((sum_largeSession_le B).trans large) small
  refine (ν.ex_mono fun Z => samplingError_le_add _ (simulated Z) _).trans ?_
  rw [Law.ex_add, Law.ex_const_mul]
  linarith

end Simulation

/-! ## Forgetting the layers that the algorithm cannot reach -/

/-- The layers above `s` are replaced by fixed ones. -/
def World.truncate (s : ℕ) (Z : World) : World := fun κ => if κ.val ≤ s then Z κ else Classical.arbitrary _

theorem World.truncate_update (s : ℕ) (Z : World) (κ : Param) (L : Layer κ) :
    truncate s (update Z κ L) = if κ.val ≤ s then update (Z.truncate s) κ L else Z.truncate s := by
  funext κ'
  by_cases e : κ' = κ
  · subst e
    by_cases h : κ'.val ≤ s <;> simp [truncate, h]
  · by_cases h : κ.val ≤ s <;> simp [truncate, h, e]

/-! ## The proposition -/

/-- A geometric sum. -/
theorem sum_one_div_two_pow_le {B : Finset Param} {s t : ℕ} (between : ∀ κ ∈ B, κ.val ≤ s ∧ t ≤ κ.val) :
    ∑ κ ∈ B, (1 / 2 ^ κ.val : ℝ) ≤ 2 / 2 ^ t :=
  calc _ = ∑ n ∈ B.map (.subtype _), (1 / 2 : ℝ) ^ n := by simp
    _ ≤ ∑ n ∈ .Ico t (s + 1), (1 / 2 : ℝ) ^ n := by
        gcongr
        exact Finset.forall_mem_map.2 fun κ h => Finset.mem_Ico.2 ⟨(between κ h).2, Nat.lt_succ_of_le (between κ h).1⟩
    _ ≤ (1 / 2) ^ t / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by rw [one_div_pow]; ring

/-- **Proposition 11.1.** A randomized algorithm makes at most `s` queries, at parameters up to `s`, and outputs a pair.
With `r` calls of the inverter for the parameters from `t` on, the second component can be sampled given the first. The
sampler depends only on the layers up to `s`, it is stable in all the layers from `t` on, and it is almost exact. -/
theorem exists_sampler {Y K : Type} (A : Law (QueryAlg (Query (∀ κ, Helper κ)) (Answer (∀ κ, Helper κ)) (Y × K)))
    (s t r : ℕ) (few : ∀ a ∈ A.support, ∀ Z : World, (a.asked (ask Z.toHelper)).length ≤ s)
    (short : ∀ a ∈ A.support, ∀ Z : World, ∀ x ∈ a.asked (ask Z.toHelper), x.1.val ≤ s) :
    ∃ samp : World → Y → Law K,
      (∀ Z Z' : World, (∀ κ : Param, κ.val ≤ s → Z κ = Z' κ) → samp Z = samp Z') ∧
      (∀ κ : Param, t ≤ κ.val → ∀ y, StableAt κ (r * (200 / 2 ^ κ.val)) fun Z => samp Z y) ∧
      ∀ ν : Law World, (∀ κ : Param, κ.val ≤ s → UniformAt κ ν) →
        ν.ex (fun Z => samplingError (A.map fun a => a.run (ask Z.toHelper)) (samp Z)) ≤
          (6 * (s : ℝ) ^ 3 + 1) / 2 ^ t + (3 / 4) ^ r := by
  obtain ⟨y, k⟩ : Y × K := A.nonempty.some.run (ask (World.toHelper (Classical.arbitrary World)))
  have : Nonempty Y := ⟨y⟩
  have : Nonempty K := ⟨k⟩
  obtain ⟨B, mem⟩ : ∃ B : Finset Param, ∀ κ, κ ∈ B ↔ κ.val ≤ s ∧ t ≤ κ.val :=
    ⟨(Param.upTo s).filter (t ≤ ·.val), fun κ => by rw [Finset.mem_filter, Param.mem_upTo]⟩
  refine ⟨fun Z => Simulation.sampler B s A r (Z.truncate s),
    fun Z Z' h => congrArg _ (funext fun κ => ite_congr rfl (h κ) fun _ => rfl),
    fun κ large y => ?_, fun ν uniform => ?_⟩
  · by_cases reached : κ.val ≤ s
    · intro Z
      simp only [World.truncate_update, ite_eq_left reached]
      exact Simulation.sampler_stable B s A r ((mem κ).2 ⟨reached, large⟩) y (Z.truncate s)
    · exact .of_eq (by positivity) fun Z L => by simp only [World.truncate_update, ite_eq_right reached]
  have uniform' (κ : Param) (h : κ ∈ B) : UniformAt κ (ν.map (World.truncate s)) := fun φ => by
    simpa only [Law.ex_map, World.truncate_update, ite_eq_left ((mem κ).1 h).1] using
      uniform κ ((mem κ).1 h).1 fun Z => φ (Z.truncate s)
  have same (Z : World) :
      (A.map fun a => a.run (ask Z.toHelper)) = A.map fun a => a.run (Simulation.oracle (Z.truncate s)) :=
    A.map_congr_support fun a ha => (QueryAlg.run_congr fun x hx =>
      congrArg (fun L : Layer x.1 => (⟨x.1, ask L.toHelper x.2⟩ : Σ κ, Answer (Helper κ)))
        (ite_eq_left (short a ha Z x hx))).symm
  -- The total error is a multiple of this sum.
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ∑ κ ∈ B, (1 / 2 ^ κ.val : ℝ) = ε := ⟨_, rfl⟩
  have nonneg : 0 ≤ ε := hε ▸ Finset.sum_nonneg fun _ _ => by positivity
  have total : (2 * (s * (2 * s + 1)) + 4) * ε ≤ (6 * (s : ℝ) ^ 3 + 1) / 2 ^ t := by
    obtain rfl | ⟨κ, h⟩ := B.eq_empty_or_nonempty
    · rw [← hε, Finset.sum_empty, mul_zero]
      positivity
    have big : (1024 : ℝ) ≤ s := by exact_mod_cast κ.large.trans ((mem κ).1 h).1
    grw [← hε, sum_one_div_two_pow_le fun κ => (mem κ).1, ← mul_div_assoc]
    gcongr ?_ / _
    nlinarith [sq_nonneg (s : ℝ)]
  have tries : (0 : ℝ) ≤ (3 / 4) ^ r := by positivity
  have queries : 0 ≤ s * (2 * s + 1) * ε := by positivity
  obtain small | big := le_total ε (1 / 4)
  · simp only [same]
    exact (Simulation.ex_samplingError_le B s A r uniform' few hε.le small).trans (by linarith)
  · exact (ν.ex_le_const fun _ => statDist_le_one ..).trans (by linarith)

end OneWayHelp
