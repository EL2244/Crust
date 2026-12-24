import VrfRefine.Rotatable.Statement.Games
import VrfRefine.Rotatable.Proof.Games.General
import VrfRefine.Rotatable.Proof.Keys
import Vrf.Vole.Proof.CompleteRun
import Vrf.Vole.Proof.CompleteTrees
/-! # The crate's verdict as a program of the model -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
variable {cap : ℕ} {α β : Type}

theorem noDraw_H (n z) : NoDraw (H (cap := cap) n z) := noDraw_map _ (noDraw_call z)
theorem calls_H (n z) : Law.Calls (fun _ => true) (H (cap := cap) n z) 1 := lawCalls_map _ (Hop.calls_one z)
section
variable {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L)
theorem ops_plain (hs : ∀ s, NoDraw (F.stmt s)) (c) : (F.ops c).Plain :=
  have st (k h m) : NoDraw (Form.step (cap := cap) (z := z) k h m) := noDraw_ite trivial (noDraw_map _ (noDraw_H _ _))
  ⟨⟨fun s _ _ _ => noDraw_bind (hs s) fun _ => noDraw_map _ (noDraw_H _ _),
    fun _ => noDraw_map _ (noDraw_all fun _ => noDraw_map _ (noDraw_H _ _)), fun _ _ _ _ => noDraw_bind (noDraw_H _ _) fun _ => st _ _ _,
    fun _ _ => trivial, fun _ _ _ => st _ _ _, fun h => noDraw_all (f := fun k : L.Req => (Gf.ofWord <$> H 128 (.weight h.1 (F.con k)) : Run cap K)) fun _ => noDraw_map _ (noDraw_H _ _),
    fun _ _ _ => noDraw_map _ (noDraw_H _ _), fun _ _ => noDraw_map _ (noDraw_H _ _)⟩,
   fun _ _ => trivial, fun _ _ _ _ => noDraw_map _ (noDraw_H _ _), fun _ _ _ _ => noDraw_map _ (noDraw_H _ _)⟩
theorem ops_correct (c) : (F.ops c).T.Correct (Vrf.Vole.Fits G (heap 2, heap 3) 106) :=
  wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_map _ (noDraw_H _ _)
theorem noDraw_form (hs : ∀ s, NoDraw (F.stmt s)) (s b) : NoDraw (F.verify s b) := by
  rw [Form.verify]; cases F.decode b
  exacts [trivial, Ops.noDraw_verify (ops_correct F 0) (ops_plain F hs 0) _ _]
end
theorem shard_plain {long} (h : Builds long) (e s) : NoDraw ((shard (cap := cap) h e).stmt s) :=
  noDraw_bind (noDraw_H _ _) fun _ => noDraw_bind (noDraw_H _ _) fun _ => trivial
theorem noDraw_input (x) : NoDraw (input (cap := cap) x) := noDraw_map _ (noDraw_H _ _)
theorem noDraw_readPub (b) : NoDraw (readPub (cap := cap) b) := noDraw_ite (noDraw_map _ (noDraw_bind (noDraw_H _ _) fun _ =>
  noDraw_bind (noDraw_H _ _) fun _ => noDraw_bind (noDraw_H _ _) fun _ => trivial)) trivial
theorem calls_readPub (b) : Law.Calls (fun _ => true) (readPub (cap := cap) b) 3 := by
  unfold readPub; split
  · exact lawCalls_map _ (lawCalls_bind (calls_H _ _) fun _ => lawCalls_bind (calls_H _ _) fun _ =>
      lawCalls_bind (b := 0) (calls_H _ _) fun _ => by trivial)
  · trivial

variable {long : Bool} (h : Builds long)
def onPub (pk : Octets) (k : Pub → Run cap (Option α)) : Run cap (Option α) := readPub (bytes pk.val) >>= fun o => o.elim (pure none) k
def yes (b : Bool) : Option (List F320) := if b then some [] else none
def judge : Task → Octets → Run cap (Option (List F320))
  | .key pk, π => onPub pk fun p => yes <$> verifyKey long p (bytes π.val)
  | .labels pk xs, π => onPub pk fun p =>
      Option.map List.ofFn <$> verifyLabels long p (fun i : Fin xs.val.length => bytes xs.val[i].val) (bytes π.val)
  | .rotation old new y y', π => onPub old fun p => onPub new fun p' =>
      yes <$> verifyRotation h p p' (y.val.map lab) (y'.val.map lab) (bytes π.val)
theorem noDraw_onPub {pk} {k : Pub → Run cap (Option α)} (hk : ∀ p, NoDraw (k p)) : NoDraw (onPub pk k) :=
  noDraw_bind (noDraw_readPub _) fun | none => trivial | some p => hk p
theorem noDraw_judge : ∀ t π, NoDraw (judge (cap := cap) h t π)
  | .key .., _ => noDraw_onPub fun _ => noDraw_map _ (noDraw_form _ (fun _ => by trivial) _ _)
  | .labels .., _ => noDraw_onPub fun _ => noDraw_map _ (noDraw_bind (noDraw_each fun _ => noDraw_input _) fun _ =>
      noDraw_bind (noDraw_form _ (fun _ => by trivial) _ _) fun _ => trivial)
  | .rotation .., _ => noDraw_onPub fun _ => noDraw_onPub fun _ => noDraw_map _ (by
      unfold verifyRotation sized; dsimp only; split
      exacts [noDraw_form _ (shard_plain h _) _ _, trivial])
theorem val_onPub {g : Table cap} {pk} {k : Pub → Run cap (Option α)} {a} :
    val g (onPub pk k) = some a ↔ ∃ p ∈ val g (readPub (bytes pk.val)), val g (k p) = some a := by
  rw [onPub, val_bind]; cases val g (readPub (bytes pk.val)) <;> simp

theorem got_ok (a : Option α) : got (ok a) = a := by
  have h : ∃ b, (ok a : Result (Option α)) = ok b := ⟨a, rfl⟩
  rw [got, dif_pos h]; simp
theorem eq_ok {c : Result α} {a : α} (h : c ⦃ r => r = a ⦄) : c = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h; exact e
theorem map_ok (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := map_pure f a
variable {g : Table cap} [X : Ext]
theorem parsed_eq (V : Verifies g long) (pk : Octets) {k : keys.PublicKey → Result (Option α)} {k' : Pub → Run cap (Option α)}
    (e : ∀ u p, IsPub g long u p → k u = ok (val g (k' p))) : parsed long pk k = ok (val g (onPub pk k')) := by
  obtain ⟨r, er, m⟩ := spec_imp_exists (V.readPub pk)
  rw [parsed, er, bind_tc_ok, onPub, val_bind]
  cases r with
  | Err _ => rw [show val g (readPub _) = none from m]; rfl
  | Ok u => obtain ⟨p, a, b⟩ := m; rw [a]; exact e u p b
omit X in
theorem yes_eq {c : Result (Option α)} {b : Bool} (e : c ⦃ r => r.isSome = b ⦄) : Option.map (fun _ => []) <$> c = ok (yes b) := by
  obtain ⟨r, er, rfl⟩ := spec_imp_exists e
  rw [er, map_ok]; cases r <;> rfl
theorem verdict_eq (V : Verifies g long) (A : Audits g long) : ∀ t π, verdict long t π = ok (val g (judge h t π))
  | .key pk, π => parsed_eq V pk fun u p a => by rw [val_map]; exact yes_eq (V.key u p π a)
  | .labels pk xs, π => parsed_eq V pk fun u p a => by
      obtain ⟨r, er, m⟩ := spec_imp_exists (V.labels _ asIs (bytes ·.val) xs u p π (fun _ => (spec_ok _).2 rfl) a)
      rw [val_map, er, ← m, map_ok]
  | .rotation old new y y', π => parsed_eq V old fun u p a => parsed_eq V new fun u' p' a' => by
      rw [val_map]; exact yes_eq (A.same h u u' p p' y y' π a a')
end VrfRefine.Rotatable.Play
