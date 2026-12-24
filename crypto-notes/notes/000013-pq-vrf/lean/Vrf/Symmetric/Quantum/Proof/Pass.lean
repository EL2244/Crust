import Vrf.Symmetric.Quantum.Proof.Lift
import Vrf.Symmetric.Proof.Drawn
import Vrf.Symmetric.Ideal.Proof.Relay
/-! # Further calls, passed on through code around a quantum player -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Qrom
open Common hiding right
open Quantum (Code)
variable {Q G G' M I J α β : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {RM : M → Type}

theorem reads_via {a o : G → Bool} {a' o' : G' → Bool} {ι : (y : G) → Prog G' RG' (RG y)} (h : ∀ y, a y → Reads a' o' (ι y) (o y).toNat)
    {f : Prog G RG α} {k} (u : Reads a o f k) : Reads a' o' (f.via ι) k := by
  induction f generalizing k with
  | ret => trivial
  | draw => exact u.elim
  | ask x f ih => exact ((h x u.1).bind fun r => ih r (u.2.2 r)).mono (by have := u.2.1; omega)
/-- Code that is read through ι, and answers further calls by φ. -/
theorem Lifting.reroute {c : Code I R α J RG β} {a o a' o' i r w} (u : Lifting c a o a' o' i r w) {a₂ o₂ : G' → Bool} {b : Bool}
    {ι : (y : G) → Prog G' RG' (RG y)} (hι : ∀ y, Law.Calls o₂ (ι y) (o' y).toNat) (rι : ∀ y, a' y → Reads a₂ o₂ (ι y) (o' y).toNat)
    {φ : (m : M) → Prog G' RG' (RM m)} (hφ : ∀ m, Reads a₂ o₂ (φ m) (if b then 1 else 0))
    {H : (x : Q ⊕ M) → c.σ → Prog G' RG' (Two R RM x × c.σ)} (h₁ : ∀ x s, H (.inl x) s = (c.host x s).via ι)
    (h₂ : ∀ m s, H (.inr m) s = (·, s) <$> φ m) :
    Lifting (⟨c.σ, fun j => (c.first j).via ι, H, fun a s => (c.last a s).via ι⟩ : Code I (Two R RM) α J RG' β)
      (Sum.elim a all) (Sum.elim o fun _ => b) a₂ o₂ i r w := by
  refine ⟨?_, fun y => ⟨Nizk.calls_via_one hι (u.first y).1, Nizk.leaves_via (u.first y).2 _⟩, ?_, fun x s => Nizk.calls_via_one hι (u.last x s)⟩
  · rintro (x | m) s hx
    · obtain ⟨f, hf, e⟩ := u.oracle x s hx
      exact ⟨f.via ι, reads_via rι hf, (h₁ x s).trans (by rw [e, via_map])⟩
    · exact ⟨φ m, hφ m, h₂ m s⟩
  · rintro (x | m) s hx
    exacts [(congrArg (Law.Calls o₂ · w) (h₁ x s)).mpr (Nizk.calls_via_one hι (u.msg x s hx)), (hx rfl).elim]
theorem Lifting.pass {c : Code I R α J RG β} {a o a' o' i r w} (u : Lifting c a o a' o' i r w) (b : Bool) :
    Lifting (passing RM c) (Sum.elim a all) (Sum.elim o fun _ => b) (Sum.elim a' all) (Sum.elim o' fun _ => b) i r w :=
  u.reroute (RG' := Two RG RM) (ι := fun y => call (Sum.inl y)) (fun _ => Hop.calls_call _ le_rfl) (fun _ h => ⟨h, le_rfl, fun _ => trivial⟩)
    (φ := fun m => right (call m)) (fun _ => ⟨rfl, by cases b <;> exact le_rfl, fun _ => trivial⟩) (fun _ _ => rfl) fun _ _ => rfl
theorem Lifting.layer {L : Layer I R α J RG β} {a o a' o' i r w}
    (u : Lifting (codeOf L) a o (Sum.elim a' all) (Sum.elim o' fun _ => false) i r w) (b : Bool) :
    Lifting (codeOf (passingLayer RM L)) (Sum.elim a all) (Sum.elim o fun _ => b) (Sum.elim (Sum.elim a' all) all)
      (Sum.elim (Sum.elim o' fun _ => b) fun _ => false) i r w :=
  u.reroute (RG' := Two (Two RG RM) L.V) (ι := fun | .inl x => left (left (call x)) | .inr z => right (call z)) (fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => Hop.calls_call _ le_rfl)
    (fun | .inl _, h => ⟨h, le_rfl, fun _ => trivial⟩ | .inr _, _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
    (φ := fun m => left (right (call m))) (fun _ => ⟨rfl, by cases b <;> exact le_rfl, fun _ => trivial⟩) (fun _ _ => rfl) fun _ _ => rfl
theorem counted_layer [Nonempty β] [∀ x, Nonempty (R x)] [∀ m, Nonempty (RM m)] [∀ m, Finite (RM m)] {L : Layer I R α J RG β} {a o a' o' i r w}
    (u : Lifting (codeOf L) a o (Sum.elim a' all) (Sum.elim o' fun _ => false) i r w) (f : ∀ y, a' y → Finite (RG y)) (b : Bool)
    {p : I → Prog _ (Two R RM) α} {j q d h n} (hp : ∀ i, Counted (Sum.elim a all) (Sum.elim o fun _ => b) j q d h (p i))
    (hn : Sends (Sum.elim a all) p n) (y : J) :
    Counted (Sum.elim a' all) (Sum.elim o' fun _ => b) j q d (r + w * n + h) ((passingLayer RM L).run p y) := by
  have : ∀ x, Nonempty (Two R RM x) := fun | .inl _ => inferInstance | .inr _ => inferInstance
  exact (playing.2.2.1 Unit _ _ _ _ _ _ _ _ j q d _ (.inr fun | .inl y, h => f y h | .inr _, _ => inferInstance)).2 _ ((u.layer b).counted hp hn y)
theorem sends_iff {a : Q → Bool} {p : I → Prog _ (Two R RM) α} {n} :
    Sends (Sum.elim a all) p n ↔ ∀ i, Law.Calls (onOracle (!a ·)) (p i) n := by
  rw [show onOracle (M := M) (!a ·) = (!Sum.elim a all ·) from funext fun c => by cases c <;> rfl]; rfl
/-- Answers to further calls that are computed cost nothing. -/
theorem counted_drawn {a : Q → Bool} (g : (m : M) → RM m) {p : Prog _ (Two R RM) α} {q d h}
    (c : Counted (Sum.elim a all) (Sum.elim a all) 1 q d h p) : Counted a a 1 q d h (drawn (fun m => .pure (g m)) p) := by
  let f : (x : Q ⊕ M) → Prog Q R (Two R RM x) := fun | .inl x => call x | .inr m => pure (g m)
  have := (Ideal.counted_serve (β := Unit) (host := fun _ x (u : Unit) => (·, u) <$> f x) c (a' := a) (o' := a) ?_ ?_
    (pre := pure ()) (n := 0) trivial fun _ => ()).map (·.1.1)
  · simp only [pure_bind, serve_still, Functor.map_map, id_map', zero_add] at this
    exact this.same (Prog.Same.via_host _ fun | .inl _ => .refl _ | .inr _ => Prog.Same.sample_pure _ pure)
  · rintro _ (x | m) s hx
    exacts [⟨_, by exact ⟨hx, le_rfl, fun _ => trivial⟩, rfl⟩, ⟨pure (g m), trivial, rfl⟩]
  · rintro _ (x | m) s
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
end Vrf.Symmetric
