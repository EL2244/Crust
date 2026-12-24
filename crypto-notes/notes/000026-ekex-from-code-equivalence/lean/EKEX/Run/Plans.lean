import EKEX.Run.Ending
import EKEX.Run.Openings
import EKEX.Run.Values

/-! # Plans

A *plan* holds the parties' secrets and all their choices in the final phase that do not depend on a code. It settles in
advance whether the run will be kept. An ideal run has a plan of the same kind. -/

noncomputable section
namespace EKEX.Parameters
open Complexity Matrix Run Schedule
variable (P : Parameters)

/-- The signs of the short members of both cosets, and Alice's noise vectors. -/
abbrev Noise : Type := (Bool → Fin (P.n P.last) → Bool) × (Fin P.samples → Fin (P.n P.last) → F)

def noiseLaw : Law P.Noise := (unif _).prod ((noise 37 _ P.ℓ₁ P.ℓ₂).iid _)

/-- Bob's threshold test. -/
abbrev Passes (r : Fin P.samples → F) : Prop := ∑ i, lee (r i / 2) ≤ P.threshold

/-- The noise under coset `j` passes the test. This is the paper's event K j. -/
abbrev Quiet (d : P.Noise) (j : Bool) : Prop := P.Passes fun i => d.2 i ⬝ᵥ fun k => sign (d.1 j k)

structure Plan : Type where
  ideal : Bool
  /-- In an ideal run, Alice's numbers are the values of her commitments. -/
  alice : Secrets P.last
  bob : Secrets P.last
  noise : P.Noise
  /-- The entries of the two short members on the third pair of marked coordinates. -/
  third : Bool → Fin 2 → F
  μ : Fin P.samples → Fin 2 → F
  /-- In an ideal run, the samples have the syndromes of these uniform vectors. -/
  blind : Fin P.samples → Final (P.n P.last) → F

instance : Bits P.Plan := writtenAs fun x => (x.ideal, x.alice, x.bob, x.noise, x.third, x.μ, x.blind)

def realScripts (alice bob : Secrets P.last) : P.schedule.Scripts 37 := (alice.aliceScript, bob.bobScript)

/-- Alice commits to the numbers `N`, and Bob adds what he would change them by in either story. -/
def idealScripts (N : Fin (P.last + 3) → Value) : P.schedule.Scripts 37 :=
  (⟨fun _ => false, fun r => told N (P.last - r : ℕ)⟩,
    ⟨fun _ => 1, fun r => told N ((P.last - r : ℕ) - 1) + Λbefore (told N) (P.last - r)⟩)

variable {P}

/-- All messages of a run, from its rounds and the data of its final phase. -/
def viewOf (s : P.schedule.Stage P.last 37) (X : Code 37 (Final (P.n P.last))) (z : Bool → Final (P.n P.last) → F)
    (samples : Fin P.samples → Sample (P.n P.last)) (keep : Bool) : P.View :=
  (s.1.1, (s.1.2, commit s.2.1 s.2.2), cosetsOf X z, fun i => sampleOf z (samples i), keep)

def signsOf {K : Type} {n : ℕ} (z : K ⊕ Fin n → F) (i : Fin n) : Bool := z (.inr i) = -1

theorem signsOf_opening {K : Type} {n : ℕ} (v : K → F) (w : Fin n → Bool) : signsOf (opening v w) = w :=
  funext fun i => (by decide : ∀ b, decide ((if b = true then -1 else 1 : F) = -1) = b) (w i)

namespace Plan
variable (x : P.Plan)

def scripts : P.schedule.Scripts 37 := if x.ideal then P.idealScripts x.alice.2 else P.realScripts x.alice x.bob

/-- The two final numbers. -/
def final : Bool → Fin 2 → F :=
  if x.ideal then fun j => claim (j, x.alice.2) else finalNumbers x.bob (valueIn x.scripts P.last)

/-- What sample `i` decrypts to under coset `j`. -/
def decrypted (i : Fin P.samples) : Bool → F :=
  plain x.alice.1 (x.final x.alice.1 - claim x.alice) x.noise.1 (x.μ i) (x.noise.2 i)

def vector (i : Fin P.samples) : Final (P.n P.last) → F := if x.ideal then x.blind i else short x.alice.1 (x.μ i) (x.noise.2 i)

def keep : Bool := P.Passes fun i => x.decrypted i !x.bob.1

def code (s : P.schedule.Stage P.last 37) : Law (Code 37 (Final (P.n P.last))) :=
  if x.ideal then randomCode 37 _ (P.schedule.hullDim P.last + 2) else finalCode x.bob.1 (signsOf s.2.2) (x.noise.1 x.bob.1) s.2.1

def finish (s : P.schedule.Stage P.last 37) : Law P.View :=
  (x.code s).map fun X => viewOf s X (member x.final x.third x.noise.1) (fun i => (echelon X *ᵥ x.vector i, x.decrypted i)) x.keep

/-- The view of a run on its own. -/
def alone : Law P.View := (P.schedule.alone x.scripts P.last).bind x.finish

theorem kept_finish {s v} (h : v ∈ (x.finish s).support) : v.kept = x.keep := by
  obtain ⟨X, -, rfl⟩ := Law.mem_support_map.1 h
  rfl

end Plan

variable (P)

/-- The choices of a real final phase. -/
def choices : Law (P.Noise × (Bool → Fin 2 → F) × (Fin P.samples → Fin 2 → F)) := P.noiseLaw.prod (unif _)

def realPlan (alice bob : Secrets P.last) (c : P.Noise × (Bool → Fin 2 → F) × (Fin P.samples → Fin 2 → F)) : P.Plan :=
  ⟨false, alice, bob, c.1, c.2.1, c.2.2, 0⟩

/-- The plan of a real run in which Alice has the coin `a`. -/
def planLaw (a : Bool) : Law P.Plan := (unif _).bind fun A => (unif _).bind fun bob => P.choices.map (P.realPlan (a, A) bob)

/-- The same, given also Bob's coin and the noise. -/
def planGiven (a b : Bool) (d : P.Noise) : Law P.Plan :=
  (unif _).bind fun A => (unif _).bind fun B => law fun c => P.realPlan (a, A) (b, B) (d, c)

def idealGiven (d : P.Noise) : Law P.Plan :=
  (unif _).bind fun N => (unif _).bind fun u => law fun blind => ⟨true, (false, N), (false, 0), d, u, 0, blind⟩

/-- Noise that passes the test under both cosets, so that keeping the run does not show which of them Bob used. -/
def quietLaw : Law P.Noise := P.noiseLaw.cond fun d => ∀ j, P.Quiet d j

theorem planLaw_eq (a : Bool) : P.planLaw a = ((unif Bool).prod P.noiseLaw).bind fun y => P.planGiven a y.1 y.2 := by
  refine Law.ext' fun φ => ?_
  simp only [planLaw, planGiven, choices, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, ex_unif_pair]
  rw [Law.ex_comm]
  simp only [Law.ex_comm (unif (Fin (P.last + 3) → Value)) P.noiseLaw]

/-- The choices of the final phase may be made in advance. -/
theorem finalPhase_eq (alice bob : Secrets P.last) (s : P.schedule.Stage P.last 37) {w}
    (opens : s.2.2 = opening (valueIn (P.realScripts alice bob) P.last) w) :
    ((P.finalPhase alice bob (commit s.2.1 s.2.2)).map fun ending => (s.1.1, (s.1.2, commit s.2.1 s.2.2), ending)) =
      P.choices.bind fun c => (P.realPlan alice bob c).finish s := by
  obtain ⟨m, C, z⟩ := s
  obtain rfl : z = _ := opens
  refine Law.ext' fun φ => ?_
  rw [finalPhase, show bobCosets bob (commit C (opening (valueIn (P.realScripts alice bob) P.last) w)) = _ from bobCosets_commit bob C _ w]
  simp only [aliceSample_cosetsOf, Law.iid, Law.pi_map, Law.pi_prod, ← unif_pi, choices, noiseLaw,
    Plan.finish, Plan.code, realPlan, signsOf_opening, Bool.false_eq_true, ite_false, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_unif_pair]
  refine Law.ex_congr _ fun w' => ?_
  rw [Law.ex_comm (Law.pi _)]
  refine Law.ex_congr _ fun u => (Law.ex_comm ..).trans <| Law.ex_congr _ fun e => (Law.ex_comm ..).trans <|
    Law.ex_congr _ fun μ => Law.ex_congr _ fun X => congrArg φ ?_
  have this (z : Bool → Final (P.n P.last) → F) (t j) : (sampleOf z t).decrypt j (z j) = t.2 j := sub_add_cancel ..
  simp only [this]; rfl

/-- The messages of a half-batch, from a plan or a fixed view for each run. -/
def assembleHalf (d : Fin P.V → P.Plan ⊕ P.View) : Law (Fin P.V → P.View) :=
  (P.schedule.assemble P.degree P.last fun i => (d i).map Plan.scripts fun v => (v.1, v.2.1.1)).bind fun s =>
    Law.pi fun i => (d i).elim (·.finish (s i)) .pure

theorem relays_iff (alice : Secrets P.last) (r : ℕ) : alice.aliceScript.relays r ↔ (P.last - r) % 2 ≠ alice.1.toNat :=
  decide_eq_true_iff

variable {P} in
/-- Alice never relays twice running. -/
theorem alternates (alice : Secrets P.last) {r : ℕ} (lt : r < P.last) : alice.aliceScript.relays (r + 1) → ¬alice.aliceScript.relays r := by
  have := alice.1.toNat_le
  simp only [relays_iff]; omega

theorem play_eq (pos : 0 < P.last) (alice bob : Fin P.V → Secrets P.last) :
    P.play alice bob = (P.choices.iid _).bind fun c => P.assembleHalf fun i => .inl (P.realPlan (alice i) (bob i) (c i)) := by
  have scripts (i c) : (P.realPlan (alice i) (bob i) c).scripts = P.realScripts (alice i) (bob i) := rfl
  rw [play, show P.schedule.rounds P.degree (fun i => (alice i).aliceScript) (fun i => (bob i).bobScript) P.last = _ from
    P.schedule.rounds_eq P.degree (fun i => P.realScripts (alice i) (bob i)) P.last
      fun i t lt h => Bool.eq_false_of_ne_true (alternates (alice i) lt h)]
  simp only [assembleHalf, Law.map_bind, Sum.map_inl, Sum.elim_inl, scripts, stateOf]
  rw [Law.bind_comm (P.choices.iid _)]
  refine Law.bind_congr_support _ fun s hs => ?_
  rw [← Law.pi_bind _ fun i c => (P.realPlan (alice i) (bob i) c).finish (s i)]
  refine congrArg Law.pi (funext fun i => ?_)
  obtain ⟨w, opens⟩ := assemble_opens (fun i => P.realScripts (alice i) (bob i)) i P.last
    (fun h => alternates (alice i) (r := P.last - 1) (by omega) (by rwa [Nat.sub_add_cancel pos])) s hs
  exact P.finalPhase_eq (alice i) (bob i) (s i) opens

/-- **A half-batch is assembled from independent plans.** -/
theorem halfBatch_eq (pos : 0 < P.last) (balanced : ∃ a, P.AlmostBalanced a) :
    P.halfBatch = (uniformOn P.AlmostBalanced).bind fun a => (Law.pi fun i => P.planLaw (a i)).bind fun x =>
      (P.assembleHalf fun i => .inl (x i)).map fun v i => (v i, (x i).alice.1, (x i).bob.1) := by
  have coins : (uniformOn fun alice : Fin P.V → Secrets P.last => P.AlmostBalanced fun i => (alice i).1) =
      ((uniformOn P.AlmostBalanced).prod (unif (Fin P.V → Fin (P.last + 3) → Value))).map fun y i => (y.1 i, y.2 i) := by
    rw [← uniformOn_of_all (P := fun _ => True) fun _ => trivial, uniformOn_prod balanced ⟨0, trivial⟩]
    refine (uniformOn_map ⟨(_, 0), balanced.choose_spec, trivial⟩ (fun alice => ⟨fun h => ?_, ?_⟩) fun y y' _ _ e => ?_).symm
    · exact ⟨(_, fun i => (alice i).2), ⟨h, trivial⟩, rfl⟩
    · rintro ⟨y, h, rfl⟩; exact h.1
    · exact Prod.ext (funext fun i => congrArg (·.1) (congrFun e i)) (funext fun i => congrArg (·.2) (congrFun e i))
  simp only [halfBatch, coins, P.play_eq pos, planLaw, Law.pi_bind, Law.pi_map, ← unif_pi, Law.bind_bind, Law.map_bind,
    Law.bind_map, Law.prod_bind]
  rfl

/-- If the others leave room, a run of a half-batch may be drawn alone and then given as a fixed view. -/
theorem assembleHalf_update (hV : P.V ≤ 37 * 37) (d : Fin P.V → P.Plan ⊕ P.View) (i : Fin P.V) (x : P.Plan)
    (room : ∀ r, ∃ busy : Finset (Fin P.V), busy.card < P.degree r ∧
      ∀ j, j ≠ i → j ∉ busy → ∃ y, d j = .inl y ∧ (r = 0 ∨ y.scripts.1.relays r = false)) :
    P.assembleHalf (Function.update d i (.inl x)) = x.alone.bind fun v => P.assembleHalf (Function.update d i (.inr v)) := by
  rw [assembleHalf, assemble_isolate (i := i) (σ := x.scripts) hV _ _ (by rw [Function.update_self]; rfl) fun r _ =>
    (room r).imp fun busy ⟨few, idle⟩ => ⟨few, fun j ne free =>
      have ⟨y, e, quiet⟩ := idle j ne free
      ⟨y.scripts, by simp only [Function.update_of_ne ne, e, Sum.map_inl], quiet⟩⟩]
  refine Law.ext' fun φ => ?_
  simp only [Plan.alone, assembleHalf, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun s => ?_
  have split (c c' : Fin P.V → P.schedule.Stage P.last 37) (y) (same : ∀ j, j ≠ i → c' j = c j) :=
    ex_pi_off (μ := fun j => (d j).elim (·.finish (c j)) .pure) (ν := fun j => (Function.update d i y j).elim (·.finish (c' j)) .pure)
      i (fun j ne => by simp only [Function.update_of_ne ne, same j ne]) φ
  rw [Law.ex_congr _ fun c => split c _ (.inl x) fun j ne => Function.update_of_ne ne ..]
  simp only [fun c y => split c c y fun _ _ => rfl, Function.update_self, Sum.elim_inl, Sum.elim_inr, Law.ex_pure]
  rw [Law.ex_comm]
  refine Law.ex_congr_support _ fun v hv => congrArg (Law.ex · _) (congrArg _ (funext fun j => ?_))
  obtain ⟨X, -, rfl⟩ := Law.mem_support_map.1 hv
  by_cases h : j = i
  · rw [h, Function.update_self, Function.update_self]; rfl
  · simp only [Function.update_of_ne h]

end EKEX.Parameters
