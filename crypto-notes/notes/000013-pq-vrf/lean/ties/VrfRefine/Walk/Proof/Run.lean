import Vrf.Hash.Walk.Proof.Fixed
import VrfRefine.Walk.Proof.Digests
import VrfRefine.Walk.Statement
/-! A run that looks its digests up, and fails at a string that is not listed. -/
namespace VrfRefine.Walk
open Vrf.Hash Vrf.Hash.Walk
open Common (Bytes)
open Sha256 (sha256)
def look (b : Bytes) : Cont Bool Bytes := fun k => (known.find? fun u => b.length = u.1 && b = be u.1 u.2.1).elim false fun u => k (be 32 u.2.2)
def listed : Sim (Cont Bool) Id := ⟨fun p a => ∀ k, p k = true → k a = true, fun _ _ h => h, fun u v k h => v _ k (u _ h)⟩
theorem look_eq (b) : listed.rel (look b) (sha256 b) := fun k h => by
  unfold look at h
  cases e : known.find? fun u => b.length = u.1 && b = be u.1 u.2.1 with
  | none => rw [e] at h; cases h
  | some u =>
    have := List.find?_some e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [e] at h; rw [this.2, Sha256.sha256_eq, right u (List.mem_of_find?_eq_some e)]; exact h
def looked (s : Shape) (p : Point s.k (Key s) Input) : Cont Bool Node := (fun d i => d[i.1]!) <$> look (p.bytes s)
def check (κ : Kind) (key proof output : ℕ) : Bool := run (small κ) (looked _) fun r => look r.1 fun a => look r.2.1 fun b =>
  decide (a = be 32 key ∧ b = be 32 proof ∧ r.2.2 = (be 32 output, some (be 32 output)))
theorem gives {κ key proof output} (h : check κ key proof output = true) : Gives κ key proof output := by
  have H (s p) : listed.rel (looked s p) (hash s p) := listed.map _ (look_eq _)
  have R (s) : listed.rel (run s (looked s)) (run s (hash s)) :=
    listed.bind (sim_key s _ (H s) _ _) fun _ => listed.bind (sim_prove s _ (H s) _ _ _) fun _ =>
      listed.bind (sim_eval s _ (H s) _ _ _) fun _ => listed.bind (sim_verify s _ (H s) _ _ _) fun _ => listed.pure _
  have := look_eq _ _ (look_eq _ _ (R _ _ h))
  unfold Gives; exact of_decide_eq_true this
end VrfRefine.Walk
