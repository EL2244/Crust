import TensorIsomorphism.Definitions.Assumptions
import TensorIsomorphism.Walk.Cancellation

/-!
# One run on a ladder

The transcript of a run is written here as a function of the parties' coins, with Bob's requests in the form in which
Construction 7.2 gives them. The arguments that follow draw one coin afresh and hold all the others fixed.
-/

noncomputable section
namespace TensorIsomorphism.Ladder
open Complexity Cryptography Function

/-- The request and the reply of every round. -/
abbrev Transcript (𝓛 : Ladder) : Type := ∀ j : 𝓛.Round, 𝓛.X j × 𝓛.Reply j

/-- One entry of a table of independent samples can be drawn afresh. -/
theorem ex_redraw_entry {ι : Type} [Finite ι] [DecidableEq ι] {κ X : ι → Type} [∀ i, Finite (κ i)] (μ : ∀ i, Law (X i))
    (i : ι) [DecidableEq (κ i)] (u : κ i) (φ : (∀ i, κ i → X i) → ℝ) : (Law.pi fun i => (μ i).iid (κ i)).ex φ =
      (Law.pi fun i => (μ i).iid (κ i)).ex fun z => (μ i).ex fun x => φ (update z i (update (z i) u x)) := by
  rw [Law.ex_pi_update _ i, Law.ex_pi_update _ i fun z => (μ i).ex _]
  simp only [update_self, update_idem]
  exact Law.ex_congr _ fun z => Law.ex_pi_update _ u _

variable {𝓛 : Ladder}

/-! ## Bob's route -/

namespace Bob
variable (B : 𝓛.Bob) (ρ : ∀ j : 𝓛.Round, 𝓛.Coins j)

/-- The object of the route at level `j`. -/
def object (j : 𝓛.Round) : 𝓛.X j := (B.route ρ j j.2).1

/-- Its correct child, without a mask. -/
def correctChild (j : 𝓛.Round) : 𝓛.X (j + 1) := (𝓛.move j).child (B.choice ρ j) (B.object ρ j) (ρ j)

/-- The requests of `Stop_i`. -/
def stopAt (i : ℕ) (j : 𝓛.Round) : 𝓛.X j := if j.val ≤ i then B.object ρ j else B.fresh j

theorem stopAt_succ (i : 𝓛.Round) (h : i + 1 < 𝓛.L) : B.stopAt ρ (i + 1) =
    update (B.stopAt ρ i) ⟨i + 1, h⟩ (𝓛.mask (i + 1) (B.mask ⟨i + 1, h⟩) (B.correctChild ρ i)) :=
  eq_update_iff.2 ⟨ite_eq_left le_rfl,
    fun j ne => if_congr (by have := Fin.val_ne_of_ne ne; dsimp only at this; omega) rfl rfl⟩

variable {B ρ} in
/-- Down to level `j`, the route depends only on what has been drawn by then. -/
theorem route_congr {B' : 𝓛.Bob} {ρ' : ∀ j : 𝓛.Round, 𝓛.Coins j} {j : ℕ} (h : j < 𝓛.L) (start : B.start = B'.start)
    (masks : ∀ i : 𝓛.Round, i ≤ j → B.mask i = B'.mask i) (coins : ∀ i : 𝓛.Round, i < j → ρ i = ρ' i) :
    B.route ρ j h = B'.route ρ' j h := by
  induction j with
  | zero => exact start
  | succ j ih =>
    simp only [route, ih (by omega) (fun i _ => masks i (by omega)) fun i _ => coins i (by omega),
      masks ⟨j + 1, h⟩ le_rfl, coins ⟨j, by omega⟩ j.lt_succ_self]

/-! ## Drawing one coin afresh -/

/-- Bob's coins, with one of them replaced. -/
def withMask (j : 𝓛.Round) (g : 𝓛.G j) : 𝓛.Bob := { B with mask := update B.mask j g }
def withFresh (j : 𝓛.Round) (x : 𝓛.X j) : 𝓛.Bob := { B with fresh := update B.fresh j x }

theorem route_withMask {i : ℕ} {j : 𝓛.Round} (lt : i < j) (g) (h) : (B.withMask j g).route ρ i h = B.route ρ i h :=
  route_congr h rfl (fun _ _ => update_of_ne (Fin.ne_of_val_ne (by omega)) ..) fun _ _ => rfl

theorem route_withFresh (j x i h) : (B.withFresh j x).route ρ i h = B.route ρ i h :=
  route_congr h rfl (fun _ _ => rfl) fun _ _ => rfl

theorem stopAt_withMask {i : ℕ} {j : 𝓛.Round} (lt : i < j) (g) : (B.withMask j g).stopAt ρ i = B.stopAt ρ i :=
  funext fun _ => ite_congr rfl (fun le => congrArg Prod.fst (B.route_withMask ρ (le.trans_lt lt) g _)) fun _ => rfl

theorem stopAt_withFresh {i : ℕ} {j : 𝓛.Round} (lt : i < j) (x) :
    (B.withFresh j x).stopAt ρ i = update (B.stopAt ρ i) j x :=
  eq_update_iff.2 ⟨(ite_eq_right lt.not_ge).trans (update_self ..), fun _ ne =>
    if_congr .rfl (congrArg Prod.fst (B.route_withFresh ..)) (update_of_ne ne ..)⟩

end Bob

open Classical in
/-- Alice's coins, with one of her fresh samples replaced. -/
def Alice.withAnswer (A : 𝓛.Alice) (j : 𝓛.Round) (u : 𝓛.Child j) (x : 𝓛.X (j + 1)) : 𝓛.Alice :=
  { A with fresh := update A.fresh j (update (A.fresh j) u x) }

@[simp] theorem Alice.withAnswer_ρ (A : 𝓛.Alice) (j u x) : (A.withAnswer j u x).ρ = A.ρ := rfl
@[simp] theorem Alice.withAnswer_fresh (A : 𝓛.Alice) (j u x) : (A.withAnswer j u x).fresh j u = x := by
  simp [withAnswer]

theorem Alice.reply_zero (A : 𝓛.Alice) (j y) : A.reply 0 j y = (A.ρ j, A.fresh j) := by simp [reply]

theorem Alice.reply_one (A : 𝓛.Alice) (j y) :
    A.reply 1 j y = (A.ρ j, fun u => 𝓛.mask (j + 1) (A.mask j u) ((𝓛.move j).child u y (A.ρ j))) := by simp [reply]

theorem redraw_mask (j : 𝓛.Round) (φ : 𝓛.Bob → ℝ) :
    𝓛.bob.ex φ = 𝓛.bob.ex fun B => (unif (𝓛.G j)).ex fun g => φ (B.withMask j g) := by
  simp only [bob, Law.ex_bind, Law.ex_map]
  exact Law.ex_congr _ fun _ => (Law.ex_pi_update _ j _).trans (Law.ex_congr _ fun _ => Law.ex_comm ..)

theorem redraw_fresh (j : 𝓛.Round) (φ : 𝓛.Bob → ℝ) :
    𝓛.bob.ex φ = 𝓛.bob.ex fun B => (𝓛.μ j).ex fun x => φ (B.withFresh j x) := by
  simp only [bob, Law.ex_bind, Law.ex_map]
  exact Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => Law.ex_pi_update _ j _

/-- The answer that is drawn afresh may be chosen by looking at the public coins. -/
theorem redraw_answer (j : 𝓛.Round) (u : (∀ i : 𝓛.Round, 𝓛.Coins i) → 𝓛.Child j) (φ : 𝓛.Alice → ℝ) :
    𝓛.alice.ex φ = 𝓛.alice.ex fun A => (𝓛.μ (j + 1)).ex fun x => φ (A.withAnswer j (u A.ρ) x) := by
  classical
  simp only [alice, Law.ex_bind, Law.ex_map]
  exact Law.ex_congr _ fun ρ => Law.ex_congr _ fun _ =>
    ex_redraw_entry (κ := fun j : 𝓛.Round => 𝓛.Child j) (fun j => 𝓛.μ (j + 1)) j (u ρ) _

/-! ## The transcript -/

/-- The transcript in which Alice replies to the requests `y`. -/
def dialogue (a : F2) (A : 𝓛.Alice) (y : ∀ j : 𝓛.Round, 𝓛.X j) : 𝓛.Transcript := fun j => (y j, A.reply a j (y j))

section
variable (a : F2) (s : Strategy) (A : 𝓛.Alice) (B : 𝓛.Bob)

/-- Bob's requests. He uses Alice's answers only in a round in which he has sent the object of his route. -/
def requests : ∀ j : 𝓛.Round, 𝓛.X j := B.request s fun j => A.reply a j (B.object A.ρ j)

/-- The transcript and Bob's guess. -/
def talk : 𝓛.Transcript × F2 :=
  (dialogue a A (requests a s A B), B.guess s fun j => A.reply a j (requests a s A B j))

theorem requests_onRoute : ∀ j : 𝓛.Round, s.onRoute j → requests a s A B j = B.object A.ρ j
  | ⟨0, _⟩, _ => rfl
  | ⟨_ + 1, _⟩, h => ite_eq_left h

theorem requests_stop (i : ℕ) : requests a (.stop i) A B = B.stopAt A.ρ i :=
  funext fun
    | ⟨0, _⟩ => (ite_eq_left i.zero_le).symm
    | ⟨_ + 1, _⟩ => if_congr decide_eq_true_iff rfl (ite_eq_right nofun)

theorem requests_read : requests a .read A B = B.stopAt A.ρ (𝓛.L - 1) :=
  funext fun j => (requests_onRoute a .read A B j rfl).trans (ite_eq_left (by omega)).symm

theorem requests_relay (i : 𝓛.Round) (h : i + 1 < 𝓛.L) : requests a (.relay (i + 1)) A B =
    update (B.stopAt A.ρ i) ⟨i + 1, h⟩
      (𝓛.mask (i + 1) (B.mask ⟨i + 1, h⟩) ((A.reply a i (B.object A.ρ i)).2 (B.choice A.ρ i))) :=
  eq_update_iff.2 ⟨(ite_eq_right (by simp [Strategy.onRoute])).trans (ite_eq_left rfl), fun
    | ⟨0, _⟩, _ => (ite_eq_left i.val.zero_le).symm
    | ⟨j + 1, _⟩, ne => if_congr (by simp [Strategy.onRoute, Nat.succ_le_iff]) rfl (ite_eq_right (by simpa using ne.symm))⟩

end

variable (𝓛)

/-- The joint law of the transcript and the guess, given Alice's bit and Bob's strategy. -/
def talks (a : F2) (s : Strategy) : Law (𝓛.Transcript × F2) := 𝓛.alice.bind fun A => 𝓛.bob.map (talk a s A)

/-- A run of the walk, in the form that Lemma 7.3 asks for. -/
def run : Run 𝓛.Transcript where
  L := 𝓛.L
  stop a j := (𝓛.talks a (.stop j)).map Prod.fst
  relay a j := (𝓛.talks a (.relay j)).map Prod.fst
  read a := 𝓛.talks a .read

theorem play_eq (a : F2) (s : Strategy) : 𝓛.run.play a s = 𝓛.talks a s := by cases s <;> rfl

variable {𝓛} (a : F2) (φ : 𝓛.Transcript → ℝ)

theorem ex_stop (i : ℕ) :
    (𝓛.run.stop a i).ex φ = 𝓛.alice.ex fun A => 𝓛.bob.ex fun B => φ (dialogue a A (B.stopAt A.ρ i)) := by
  simp only [run, talks, talk, Law.ex_map, Law.ex_bind, requests_stop]

/-- `Relay_(i+1)` is `Stop_i`, except that the next request is the correct answer under a fresh mask. -/
theorem ex_relay (i : 𝓛.Round) (h : i + 1 < 𝓛.L) : (𝓛.run.relay a (i + 1)).ex φ =
    𝓛.alice.ex fun A => 𝓛.bob.ex fun B =>
      (law (𝓛.mask (i + 1) · ((A.reply a i (B.object A.ρ i)).2 (B.choice A.ρ i)))).ex
      fun y => φ (dialogue a A (update (B.stopAt A.ρ i) ⟨i + 1, h⟩ y)) := by
  simp only [run, talks, talk, Law.ex_map, Law.ex_bind, requests_relay _ _ _ i h]
  refine Law.ex_congr _ fun A => (redraw_mask ⟨i + 1, h⟩ _).trans (Law.ex_congr _ fun B => ?_)
  simp only [B.stopAt_withMask A.ρ (j := ⟨i + 1, h⟩) i.val.lt_succ_self, Bob.object, Bob.choice,
    B.route_withMask A.ρ (j := ⟨i + 1, h⟩) i.val.lt_succ_self]
  simp only [Bob.withMask, update_self, ex_law]

/-- `Stop_(i+1)` is `Stop_i`, except that the next request is the correct child under a fresh mask. -/
theorem ex_stop_succ (i : 𝓛.Round) (h : i + 1 < 𝓛.L) : (𝓛.run.stop a (i + 1)).ex φ =
    𝓛.alice.ex fun A => 𝓛.bob.ex fun B => (law (𝓛.mask (i + 1) · (B.correctChild A.ρ i))).ex
      fun y => φ (dialogue a A (update (B.stopAt A.ρ i) ⟨i + 1, h⟩ y)) := by
  simp only [ex_stop, Bob.stopAt_succ _ _ i h]
  refine Law.ex_congr _ fun A => (redraw_mask ⟨i + 1, h⟩ _).trans (Law.ex_congr _ fun B => ?_)
  simp only [B.stopAt_withMask A.ρ (j := ⟨i + 1, h⟩) i.val.lt_succ_self, Bob.correctChild, Bob.object, Bob.choice,
    B.route_withMask A.ρ (j := ⟨i + 1, h⟩) i.val.lt_succ_self]
  simp only [Bob.withMask, update_self, ex_law]

end TensorIsomorphism.Ladder
