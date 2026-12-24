import VrfRefine.Rotatable.Proof.Games.Coins
import VrfRefine.Rotatable.Proof.List.ShardModel
/-! # The server's reply as a program of the model -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
variable {cap D : ℕ} {g : Table cap} {long : Bool} (h : ∀ long, Builds long)

def onSecret (long : Bool) (sk : Octets) (k : Key long × Pub → Run cap (Option Bytes)) : Run cap (Option Bytes) :=
  readSecret long (bytes sk.val) >>= fun o => o.elim (pure none) k
def reply : Order → (ℕ → Word 128) → Run cap (Option Bytes)
  | (long, .key sk), c => onSecret long sk fun k => proveKey k c
  | (long, .labels sk xs), c => onSecret long sk fun k => proveLabels k (fun i : Fin xs.val.length => bytes xs.val[i].val) c
  | (long, .rotation old new y y'), c => onSecret long old fun k => onSecret long new fun k' =>
    if k.2.odd ≠ k'.2.odd ∧ y'.val.map lab = (y.val.map lab).map (relabel k k') then
      proveRotation (h long) k k' (y.val.map lab) (y'.val.map lab) c else pure none
/-- The number of coins that an order takes. -/
def takes : Task → ℕ | .rotation _ _ y _ => 14 + 24 * (2 * y.val.length.log2 + 21) | _ => 14
theorem takes_le {t : Task} (n : ¬ t.large D) : takes t ≤ 2048 := by
  cases t <;> simp only [takes, Task.large] at * <;> try omega
  next y _ =>
    have : y.val.length.log2 ≤ 20 := by
      by_contra c
      have := (Nat.le_log2 (n := y.val.length) (k := 21) fun e => by simp [e] at c).1 (by omega); omega
    omega
theorem lookup_congr {n b c c'} (e : ∀ i < 14, c i = c' i) (s w) : (lookup (cap := cap) long n b).prove c s w = (lookup long n b).prove c' s w :=
  prove_congr (lookup long n b) (by exact e) s w
theorem reply_congr : ∀ (o : Order) {c c'}, (∀ i < takes o.2, c i = c' i) → reply (cap := cap) h o c = reply h o c'
  | (long, .key sk), _, _, e => congrArg (onSecret long sk) (funext fun _ => lookup_congr e _ _)
  | (long, .labels sk _), _, _, e => congrArg (onSecret long sk) (funext fun _ => bind_congr fun _ => congrArg (Functor.map _) (lookup_congr e _ _))
  | (long, .rotation _ _ y y'), c, c', e => by
    have (k k' : Key long × Pub) : proveRotation (cap := cap) (h long) k k' (y.val.map lab) (y'.val.map lab) c =
        proveRotation (h long) k k' (y.val.map lab) (y'.val.map lab) c' := by
      unfold proveRotation sized; dsimp only; split
      · next k =>
        refine prove_congr _ (fun i hi => e i ?_) _ _
        have l := congrArg Nat.log2 k.2.2.1
        rw [Nat.log2_two_pow, List.length_map] at l
        rw [pads_sz, List.length_map, ← l] at hi; exact hi
      · rfl
    simp only [reply, this]
theorem noDraw_ops {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {short} (a : O.T.Correct short)
    (b : O.Plain) (n : NoDraw O.nonce) (k : ∀ s σ w, NoDraw (O.coins s σ w)) (x w) : NoDraw (O.prove x w) := by
  rw [Ops.prove_eq]
  exact noDraw_bind n fun _ => noDraw_bind (b.salt _ _) fun _ => noDraw_bind (k _ _ _) fun _ =>
    noDraw_bind (Ops.noDraw_draft a b _ _ _ _ _) fun _ => noDraw_map _ (Ops.noDraw_search b (fun _ => a.reveal _ _ _ _) _)
theorem noDraw_prove {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L)
    (hs : ∀ s, NoDraw (F.stmt s)) (c s w) : NoDraw (F.prove c s w) := by
  have a := ops_correct F c; have b := ops_plain F hs c
  exact noDraw_map _ (noDraw_ops a b (by trivial) (fun _ _ _ => noDraw_map _ (noDraw_map _ (noDraw_H _ _))) _ _)
theorem noDraw_readSecret (b) : NoDraw (readSecret (cap := cap) long b) := noDraw_ite (noDraw_map _ (noDraw_bind (noDraw_H _ _) fun _ =>
  noDraw_map _ (noDraw_bind (noDraw_H _ _) fun _ => noDraw_bind (noDraw_H _ _) fun _ => noDraw_bind (noDraw_H _ _) fun _ => trivial))) trivial
theorem noDraw_onSecret {sk} {k : Key long × Pub → Run cap (Option Bytes)} (hk : ∀ p, NoDraw (k p)) : NoDraw (onSecret long sk k) :=
  noDraw_bind (noDraw_readSecret _) fun | none => trivial | some p => hk p
theorem noDraw_reply : ∀ o c, NoDraw (reply (cap := cap) h o c)
  | (_, .key _), _ => noDraw_onSecret fun _ => noDraw_prove _ (fun _ => by trivial) _ _ _
  | (_, .labels ..), _ => noDraw_onSecret fun _ => noDraw_bind (noDraw_each fun _ => noDraw_input _) fun _ =>
      noDraw_map _ (noDraw_prove _ (fun _ => by trivial) _ _ _)
  | (long, .rotation ..), _ => noDraw_onSecret fun _ => noDraw_onSecret fun _ => noDraw_ite (by
      unfold proveRotation sized; dsimp only; split
      exacts [noDraw_prove _ (shard_plain (h long) _) _ _ _, trivial]) trivial

variable [X : Ext]
theorem opened_eq (E : Evaluates g long) (sk : Octets) {k : keys.SecretKey → Result (Option Bytes)} {k'}
    (e : ∀ u p, IsSecret g long u p → k u = ok (val g (k' p))) : opened long sk k = ok (val g (onSecret long sk k')) := by
  obtain ⟨r, er, m⟩ := spec_imp_exists (E.readSecret sk)
  rw [opened, er, bind_tc_ok, onSecret, val_bind]
  cases r with
  | Err _ => rw [show val g (readSecret long _) = none from m]; rfl
  | Ok u => obtain ⟨p, a, b⟩ := m; rw [a]; exact e u p b
theorem relabels (E : Evaluates g long) {u u' k k'} (a : IsSecret g long u k) (a' : IsSecret g long u' k') :
    ∃ r, rotation.Rotator.impl.new u u' = ok r ∧ (opt r).elim (k.2.odd = k'.2.odd) fun r => k.2.odd ≠ k'.2.odd ∧
      ∀ y : List keys.Label, ∃ z, y.mapM r.relabel = ok z ∧ z.map lab = (y.map lab).map (relabel k k') := by
  have one y := spec_imp_exists (E.relabel u u' k k' y a a')
  obtain ⟨o, e, m⟩ := one (Array.repeat 40#usize 0#u8)
  obtain ⟨r, er, e⟩ := of_bind_ok e
  refine ⟨r, er, ?_⟩
  rcases r with r | _
  swap; · cases Result.ok_injective e; exact by_contra fun n : ¬ k.2.odd = k'.2.odd => by rw [if_neg n] at m; cases m
  have each y : ∃ z, r.relabel y = ok z ∧ some (lab z) = if k.2.odd = k'.2.odd then none else some (relabel k k' (lab y)) := by
    obtain ⟨o, e, m⟩ := one y
    simp only [checked, er, bind_tc_ok, opt, Option.elim_some, map_eq_pure_bind] at e
    obtain ⟨_, b, e⟩ := of_bind_ok e
    obtain ⟨z, ez, b⟩ := of_bind_ok b
    cases Result.ok_injective b; cases Result.ok_injective e
    exact ⟨z, ez, m⟩
  have ne : k.2.odd ≠ k'.2.odd := fun c => by obtain ⟨_, -, m⟩ := each (Array.repeat 40#usize 0#u8); rw [if_pos c] at m; cases m
  refine ⟨ne, fun y => ?_⟩
  induction y with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons y _ ih =>
    obtain ⟨z, ez, m⟩ := each y
    obtain ⟨l, el, m'⟩ := ih
    rw [if_neg ne] at m
    exact ⟨z :: l, by rw [List.mapM_cons, ez, el, bind_tc_ok, bind_tc_ok]; rfl, by simp only [List.map_cons, Option.some.inj m, m']⟩
theorem proof_eq (E : ∀ long, Evaluates g long) (P : ∀ long, Proves g long) (Ro : ∀ long, Rotates g long) :
    ∀ (o : Order) (s : List U8), 16 * takes o.2 ≤ s.length → proof o s = ok (val g (reply h o (coins (bytes s)))) := fun o s n => by
  rw [← reply_congr h o fun i hi => coins_take (bytes s) hi, ← Rust.bytes_take]
  have d := draws_tape s n
  have l : (bytes (s.take (16 * takes o.2))).length = 16 * takes o.2 := by simp [n]
  obtain ⟨long, sk | ⟨sk, xs⟩ | ⟨old, new, y, y'⟩⟩ := o
  · refine opened_eq (E long) sk fun u k a => ?_
    obtain ⟨⟨m, t⟩, e, rfl, -⟩ := spec_imp_exists ((P long).key _ tape _ _ _ u k a l d)
    obtain ⟨⟨r, t'⟩, e₁, e⟩ := of_bind_ok e
    obtain ⟨m', e₂, e⟩ := of_bind_ok e
    cases Result.ok_injective e
    rw [e₁, bind_tc_ok]; exact e₂
  · refine opened_eq (E long) sk fun u k a => ?_
    obtain ⟨⟨m, t⟩, e, rfl, -⟩ := spec_imp_exists ((P long).labels _ _ asIs (bytes ·.val) xs tape _ _ _ u k (fun _ => (spec_ok _).2 rfl) a l d)
    obtain ⟨⟨r, t'⟩, e₁, e⟩ := of_bind_ok e
    obtain ⟨m', e₂, e⟩ := of_bind_ok e
    cases Result.ok_injective e
    rw [e₁, bind_tc_ok]; exact e₂
  · refine opened_eq (E long) old fun u k a => opened_eq (E long) new fun u' k' a' => ?_
    obtain ⟨r, er, m⟩ := relabels (E long) a a'
    rw [er, bind_tc_ok]
    rcases r with r | _
    swap; · rw [if_neg fun c => c.1 m]; rfl
    obtain ⟨z, ez, mz⟩ := m.2 y.val
    simp only [opt, Option.elim_some, ez, bind_tc_ok]
    split
    · next c =>
      rw [c] at mz
      rw [if_pos ⟨m.1, mz⟩]
      obtain ⟨⟨m, r', t⟩, e, rfl, -⟩ := spec_imp_exists (Ro long (h long) _ tape _ _ _ u u' k k' r r y y' a a' er rfl mz l d)
      obtain ⟨⟨π, r'', t'⟩, e₁, e⟩ := of_bind_ok e
      obtain ⟨m', e₂, e⟩ := of_bind_ok e
      cases Result.ok_injective e
      rw [e₁, bind_tc_ok]; exact e₂
    · next c => rw [if_neg fun b => c (List.map_injective_iff.2 lab_injective (mz.trans b.2.symm))]; rfl
end VrfRefine.Rotatable.Play
