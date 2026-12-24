import VrfRefine.AsconRingRaw.Proof.Means
import VrfRefine.AsconRing.Proof.GamesHonest
/-! # The games on strings against the games of the model -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
open Quantum (Code)
open Vrf.Vole (val val_via val_bind val_map)
theorem val_forEach {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (l : List α) (f : α → Prog Z V β) :
    val g (forEach l f) = l.map fun a => val g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [forEach_cons, val_bind, val_bind, ih]; rfl
section
variable {W : Vrf.Ideal.World} {K X M V Y : Type} [Fintype K] (S : Vrf.Ring.Scheme W K X M V)
/-- The true output at the world's tables w and the outer hash o. -/
def output (w : (z : W.Z) → W.R z) (o : X × V → Y) (pk : V) (x : X) : Option Y :=
  if h : ∃ k, (k, pk) ∈ Finset.univ.toList.map fun k : K => (k, val w (S.F k none).prog) then
    some (o (x, val w (S.F h.choose (some x)).prog)) else none
theorem val_truth (g : (z : _) → S.Hashes Y z) (plain pk x) :
    val g ((S.truth Y plain).at' pk x) = output S (fun z => g (.inl (.inl z))) (fun a => g (.inr a)) pk x := by
  have e (k a) : val g (up (up (S.F k a).prog)) = val (fun z => g (.inl (.inl z))) (S.F k a).prog := (val_via ..).trans (val_via ..)
  simp only [Scheme.truth, val_bind, val_forEach, val_map, e, output]
  split
  · rw [val_bind, e]; rfl
  · rfl
end
variable {κ : Cutter} {L : ℕ} {α β : Type} (hL : 9624 ≤ L)
theorem val_read (G : Bytes → Fin L → Fin 256) (rest) {y x} (h : named y = some x) : val G ((bridge κ L).read y) = (cells κ L).table G rest y := by
  have : (cells κ L).home y = some ⟨y, by simp [h]⟩ := dif_pos _
  unfold Raw.Cells.table
  refine (val_map ..).trans ?_
  rw [this]; rfl
theorem truth_at (still) (G : Bytes → Fin L → Fin 256) (rest k x) : val G ((truth κ still).at' k x) =
    val (at' κ G rest) ((design.truth Out fun _ _ _ => trivial).at' (strings.pk k) (strings.inp x)) := by
  refine (val_via ..).trans ((val_via ..).trans ((val_truth design _ (fun _ _ _ => trivial) ..).trans (.trans ?_ (val_truth ..).symm)))
  congr 1
  · funext z
    rcases z with a | ⟨⟨⟩⟩
    exact val_read G rest (y := .inl (.inl (.inl a))) rfl
  · exact funext fun a => val_read G rest (y := .inr a) rfl
section
variable {Q : Type} {R : Q → Type} {M : Vrf.Core.Ring Q R} (w : Wire M) {U : ℕ} {y : Bool} (c : Code (Fin U → M.PK) (Two R (M.system U y).Reply) β Unit R Prop)
  (f : α → β)
/-- A game of the model around the relay. -/
def relayed : Code (Fin U → w.PK) (Two R (w.Reply U)) α Unit R Prop :=
  ⟨c.σ, fun j => (fun y => (Function.invFun w.pk ∘ y.1, y.2)) <$> c.first j, fun x s => (w.pass U y x).serve c.host s, fun a => c.last (f a)⟩
theorem relayed_run (A) : (relayed w c f).run A () = c.run ((w.relay U y f).run A) () := by
  refine (bind_map_left ..).trans (bind_congr fun y => ?_)
  rw [Wire.relay_run, serve_map, serve_via, bind_map_left]; rfl
end
include hL
theorem carried_mean {U : ℕ} {y : Bool} {c : Code (Fin U → model.PK) (Two Hashes (model.system U y).Reply) β Unit Hashes Prop} (pc : Raw.Passes c) (φ : α → β)
    (A : strings.Player (Long L) U α) (f) :
    let v G rest := (Env.fixed (at' κ G rest)).Pr (c.run ((strings.relay U y φ).run fun i => (A i).via (lift (reads G))) ())
    let u := (design.hashes Out).Pr (c.run (onto κ y φ A) ())
    ((∀ G rest, f G = v G rest) → Mean (coins L) f u) ∧ ((∀ G rest, f G ≤ v G rest) → Under (coins L) f u) := by
  have := game_mean (κ := κ) hL (c := relayed strings c φ) (fun x s => (serve_call ..).trans (pc x s)) A f
  simp only [relayed_run (M := model) strings c φ] at this
  exact this
theorem claim_mean (A : Unit → Prog _ (Long L) α) (φ : α → β) (j : β → Prog _ Hashes Prop) (f)
    (h : ∀ G rest, f G ≤ (Env.fixed (at' κ G rest)).Pr ((φ <$> (A ()).via (reads G)) >>= j)) :
    Under (coins L) f ((design.hashes Out).Pr ((φ <$> turned ((bridge κ L).layer.run A) ()) >>= j)) := by
  simp only [bind_map_left] at h ⊢
  exact judge_mean hL A _ f h
omit hL
theorem carries_of (s : Single) : Carries := fun κ L hL X hX => by
  have fit G rest := code_fits s (computes_at (κ := κ) hL hX G rest)
  have e {α} (A : Unit → Prog _ (Long L) α) (G rest) : fixed G (A ()) = fixed (at' κ G rest) ((A ()).via (reads G)) :=
    (Vrf.Math.fixed_via _ _ _ (fun _ => rfl) _).symm
  have k (G : Bytes → Fin L → Fin 256) (rest y) : fixed (at' κ G rest) (reads G y) = .pure (G y) := rfl
  refine ⟨fun A => ⟨fun still => claim_mean hL A _ _ _ fun G rest => ?_, claim_mean hL A _ _ _ fun G rest => ?_⟩,
    fun T A => claim_mean hL A _ _ _ fun G rest => ?_, fun U y => ⟨fun A => (carried_mean hL (fun _ _ => rfl) _ A _).2 fun G rest => ?_,
      fun A => (carried_mean hL (fun _ _ => rfl) _ A _).2 fun G rest => ?_, fun A => (carried_mean hL (fun _ _ => rfl) _ A _).2 fun G rest => ?_,
      fun A => (carried_mean hL (c := (model.system U y).bare) (fun _ _ => rfl) _ A _).1 fun G rest => ?_⟩⟩
  · exact Wire.wrong_le strings_exact (fit G rest) (T := design.truth Out fun _ _ _ => trivial) (truth_at still G rest)
      (A' := fun _ => (A ()).via (reads G)) (e A G rest)
  · exact Wire.exceeds_le strings_exact (fit G rest) (A' := fun _ => (A ()).via (reads G)) (e A G rest)
  · exact Wire.hits_le strings_exact (fit G rest) T (A' := fun _ => (A ()).via (reads G)) (e A G rest)
  · exact Wire.gaps_le y strings_exact (fit G rest) (k G rest) A
  · exact Wire.forges_le y strings_exact (fit G rest) (k G rest) A
  · exact Wire.frames_le y strings_exact (fit G rest) (k G rest) A
  · exact Wire.real_eq y strings_exact (fit G rest) (k G rest) A
end VrfRefine.AsconRingRaw
