import Vrf.Transparency.Main.Planted
import Vrf.Transparency.Main.Labels
import Vrf.Transparency.Witness.PrivacySpec
/-! # Planted labels: an honest run, and attacks that win if the gate is weaker -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Vrf.Transparency.Witness.Planting
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Fintype
variable {Key S F : Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (E : Key → Equiv.Perm F)

abbrev In (Key S F : Type) [Field F] := Intruder (KeyHash S F) Bool F F Key (Pub S F) (fun _ : Empty => Unit) Bool 2
abbrev At (Key S F : Type) [Field F] := Attacker (KeyHash S F) (Bool ⊕ F) F F Key (Pub S F) (fun _ : Empty => Unit) Bool 2
/-- The game with two inputs, two generations and one shard. -/
def chance (A : At Key S F) (b : Bool) : ℝ :=
  (sown fun _ => .pure ()).Pr ((labelling E).real (Toy.mute (labelling E).rel _) (Prod.fst <$> run (fun l => [l]) b A))
/-- Steals the key, plants the label `y`, and rotates. The label is carried, and the rotation's statement is true. -/
def honest (y : F) : In Key S F := do
  let a : Option (Pub S F × List F × Option Bool) ← call (Sum.inl (Call.lookup []))
  let k : Option Key ← call (Sum.inl (Call.steal 0))
  let v : Option F ← call (Sum.inr ((a.bind fun a => k.map fun k => Function.invFun ((labelling E).label k a.1) y).getD 0))
  let r : Option (Pub S F × List (F × F) × List (Option Bool)) ← call (Sum.inl Call.rotate)
  pure (v = some y ∧ ∃ p p' y', a = some (p, [], some false) ∧ r = some (p', [(y, y')], [some false]) ∧
    ∃ w, (labelling E).rel (.rotate p p' [(y, y')]) w)
/-- Plants a value next to the hash of an input, with `α` known and no key. -/
def beside (δ : F) : In Key S F := do
  let a : Option (Pub S F × List F × Option Bool) ← call (Sum.inl (Call.lookup []))
  let u : F ← call (Sum.inl (Call.pass (Sum.inl (Sum.inr true))))
  let v : Option F ← call (Sum.inr (u + (a.map fun a => δ / a.1.α).getD 0))
  let y : Option F ← call (Sum.inl (Call.challenge false true))
  pure (v = y.map (· + δ))
/-- Steals the key, plants the hash of an input, and challenges that input after a rotation. -/
def twin : In Key S F := do
  let _ ← call (Sum.inl (Call.steal 0))
  let u : F ← call (Sum.inl (Call.pass (Sum.inl (Sum.inr true))))
  let _ ← call (Sum.inr u)
  let r : Option (Pub S F × List (F × F) × List (Option Bool)) ← call (Sum.inl Call.rotate)
  let y : Option F ← call (Sum.inl (Call.challenge false true))
  pure (∃ r' ∈ r, ∃ v ∈ y, r'.2.1.map (·.2) = [v])
/-- The gate with no memory of hashes. -/
def forgetful (A : In Key S F) : At Key S F := Prod.fst <$> A.serve (fun c s => gate True c { s with known := [] }) ⟨0, False, []⟩

theorem onto (k : Key) (p : Pub S F) (y : F) : (labelling E).label k p (Function.invFun ((labelling E).label k p) y) = y :=
  Function.invFun_eq (Finite.surjective_of_injective (distinct.1 _ _ E ⟨p.odd, k, p.α, p.β⟩) y)
theorem same (g : Gen Key F) (u u' : F) : label E g u = label E g u' ↔ u = u' := (distinct.1 _ _ E g).eq_iff
theorem mean_hash {G X U Z : Type} {R : G → Type} {V : Z → Type} (ρ νX ν) (x : X) (K : Tab R) (T : Tab fun _ : X => U) (W : Tab V) (ψ) :
    @mean (U × (Tab R × Tab fun _ : X => U) × Tab V) (Random.hashes ρ νX ν (.inl (.inr x)) ((K, T), W)) ψ =
      (T x).elim (mean (νX x) fun v => ψ (v, (K, Function.update T x (some v)), W)) fun v => ψ (v, (K, T), W) := by
  rcases e : T x with _ | v
  · simp [Random.hashes, ro_none _ e]
  · simp [Random.hashes, ro_some _ e]
theorem mean_keygen (j : ℕ) (K : Tab (KeyHash S F)) (ψ) : mean (lawWith (ro keyLaw) ((labelling E).keygen j) K) ψ =
    mean (unif Key) fun k => mean (unif S) fun s => mean (ro keyLaw (.inl (j.bodd, s)) K) fun h =>
      mean (ro keyLaw (.inr ((j.bodd, s), E k h.1)) h.2) fun a => ψ ((k, ⟨j.bodd, s, E k h.1, h.1, a.1.1, a.1.2⟩), a.2) := by
  simp only [labelling, mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_pure]
attribute [local simp] chance sown Random.pr_world Intruder.gated gate run front Labelling.real Labelling.realBack Labelling.key
  Toy.mute out_seq lawWith_call mean_hash Random.mean_left Function.update_apply serve_ite map_eq_pure_bind
attribute [-simp] bind_pure_comp map_pure

set_option maxHeartbeats 800000 in
/-- The honest run meets the premises of the theorem and is served. -/
theorem served (y : F) (b : Bool) : let game := run (fun l => [l]) b ((honest (S := S) E y).gated True)
    game.Fits 0 2 ∧ Law.Calls (· matches .pass (.inl (.inl _))) game 0 ∧
    Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) game 2 ∧
    chance E ((honest (S := S) E y).gated True) b = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 4
    simp [honest]
    simp [Law.Calls, call, bind, Prog.bind, pure]
    intro _ _ k; cases k <;> simp [Law.Calls, call, bind, Prog.bind, pure, List.mapM_cons]
  simp [honest, onto, mean_keygen]
  rw [mean_congr (g' := fun _ => 1), mean_const, ENNReal.toReal_one]
  intro k _; iterate 3 refine (mean_congr _ fun _ _ => ?_).trans (mean_const ..)
  refine (mean_congr _ fun k' _ => ?_).trans (mean_const ..); iterate 3 refine (mean_congr _ fun _ _ => ?_).trans (mean_const ..)
  exact ind_pos ⟨k, k', rfl, rfl, ⟨0, rfl, rfl⟩, List.forall_mem_singleton.2 ⟨_, onto .., rfl⟩⟩
/-- Let `E` commute with a shift, which uniform arguments do not show. If planting needs no key, one value tells the bit. -/
theorem unstolen_loses (δ : F) (h : δ ≠ 0) (hE : ∀ k x, E k (x + δ) = E k x + δ) :
    (∀ b, chance E ((beside (S := S) δ).gated True) b = 0) ∧ chance E ((beside (S := S) δ).gated False) true = 1 ∧
    chance E ((beside (S := S) δ).gated False) false = 1 / card F := by
  have e (k : Key) (a : Fˣ) (b u : F) : E k (a * (u + δ / a) + b) = E k (a * u + b) + δ := by rw [← hE]; congr 1; field_simp; ring
  refine ⟨fun b => by cases b <;> simp [beside], ?_, ?_⟩ <;> simp [beside, h, mean_keygen] <;> simp [labelling, label, e, mean_ind_eq]
theorem shifts (δ k x : F) : Equiv.addRight k (x + δ) = Equiv.addRight k x + δ := add_right_comm ..
/-- If the hash of a named input may be planted, every cipher loses. -/
theorem known_loses : (∀ b, chance E ((twin (S := S)).gated True) b = 0) ∧ chance E (forgetful (twin (S := S))) true = 1 ∧
    chance E (forgetful (twin (S := S))) false = 1 / card F := by
  refine ⟨fun b => by cases b <;> simp [twin], ?_, ?_⟩ <;> simp [twin, forgetful]
  simp [labelling, same, mean_ind_eq]
/-- Pins of `Early`: a value named before the public key passes, and neither one named after it nor the hash of an input does. -/
theorem early_pin {X Z : Type} {V : Z → Type} (u : F) (x : X) :
    Early (R := KeyHash S F) (Y := F) (Pub := Pub S F) (V := V) (do
      let _ ← call (Tell.pass (Sum.inl (Sum.inr (Sum.inr u)))); let _ ← call Tell.pub; call (Tell.label (.inr u : X ⊕ F))) [] ∧
    ¬ Early (R := KeyHash S F) (Y := F) (Pub := Pub S F) (V := V) (do let _ ← call Tell.pub; call (Tell.label (.inr u : X ⊕ F))) [] ∧
    ¬ Early (R := KeyHash S F) (Y := F) (Pub := Pub S F) (V := V) (do
      let v : F ← call (Tell.pass (Sum.inl (Sum.inr (Sum.inl x)))); call (Tell.pass (Sum.inl (Sum.inr (Sum.inr v))))) [] := by
  have : Nonempty (Pub S F) := ⟨⟨true, Classical.ofNonempty, 0, 0, 1, 0⟩⟩
  simp [Early, seen, Law.Calls, call, bind, Prog.bind]
theorem inhabited : Nonempty (In Key S F) ∧ Nonempty (Watch F) ∧ Nonempty (Begun S F) ∧ Nonempty (Plant F 0) :=
  ⟨⟨twin⟩, ⟨⟨0, False, []⟩⟩, ⟨⟨⟨true, Classical.ofNonempty, 0, 0, 1, 0⟩, id, False⟩⟩, ⟨(true, ⟨∅, le_rfl⟩)⟩⟩
end Vrf.Transparency.Witness.Planting
