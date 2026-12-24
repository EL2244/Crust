import Games.N000001.Designs
import Block.Proof.Second.Top
import Block.Proof.Core.All
import Block.Controls.Proof.Delivers
import Block.Controls.Proof.Often
/-! Moulin with blocks over ideal preprocessing, a trusted coin and ideal channels: the bound and the delivery of note 000001 for the committee as a standard signer. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001.Blocks
open Block Block.Controls
open MoulinTracked.Signer (Kit)
variable [kit : Kit]

/-- With one key, a standard forger wins at most as often as the simulator against the ideal signer, plus `Q.checks`. -/
theorem bound (Q : Block.Caps) (C) (one : Q.names = 1) {Z : Network (Block.scheme Q)} (h : Z.Honest) (s₀ A) :
    (rom Moulin.IdealSigner.Oracle.law ((Z.scheme (Block.model Q) C).euf A) true).toReal ≤
      (MoulinTracked.Signer.game Q.signer .message).chance (Block.Core.simulator Q (Block.toCore Q C (Z.plays s₀ A))) + Q.checks := by
  rw [← law_random]
  exact (committee_le C h (designs_bear.2.1 Q) _ 4 s₀ A _ (by simp)).trans ((Block.toCore_holds Q C _ one).trans (Block.Core.simulated Q _))

def Lone {A B : Type} (o : (A × List (Note Block.τ)) × B) : Prop := ∀ σ, .signature σ ∈ o.1.2 → o.1.2 = [.signature σ]
variable {m : Block.Machine} {i n : ℕ}

theorem done {o l s} (h : ∀ σ, .signature σ ∈ l → l = [.signature σ]) : Leaves Lone (pure ((o, l), s) : Block.Machine.Result) := h
theorem quiet : Leaves Lone m.quiet := done nofun
theorem given {x k} (h : Leaves Lone k) : Leaves Lone (m.given x k) := leaves_then fun _ => by split; exacts [h, quiet]
theorem elim {β} {o : Option β} {a : Block.Machine.Result} {k} (h : Leaves Lone a) (hk : ∀ b, Leaves Lone (k b)) : Leaves Lone (o.elim a k) := by cases o; exacts [h, hk _]

local macro "walk" t:tactic : tactic => `(tactic| repeat' first
  | with_reducible exact quiet | with_reducible refine given ?_ | with_reducible refine leaves_then fun _ => ?_ | (with_reducible refine done ?_; simp; done)
  | with_reducible refine elim ?_ fun _ => ?_ | $t:tactic | split)

theorem keying {s t L} : Leaves Lone (m.keying i n s t L) := by unfold Block.Machine.keying; dsimp only; walk split
theorem join {s t h b L} : Leaves Lone (m.join n s t h b L) := by unfold Block.Machine.join; walk split
theorem batch {s t o h L} : Leaves Lone (m.batch i n s t o h L) := by unfold Block.Machine.batch; dsimp only; walk split
theorem online {s a g c L} : Leaves Lone (m.online i n s a g c L) := by unfold Block.Machine.online; dsimp only; walk split
theorem gather {k g p W Z} : Leaves Lone (m.gather n k g p W Z) := by
  have last (σ : Option Sig) {o s} : Leaves Lone (pure ((o, σ.toList.map .signature), s) : Block.Machine.Result) := done <| by cases σ <;> simp
  unfold Block.Machine.gather; dsimp only; walk (with_reducible exact last _)
theorem start {c} : Leaves Lone (m.start i n c) := by
  unfold Block.Machine.start; walk (with_reducible first | exact keying | exact batch | exact online)

theorem single (Q) : Single (Block.scheme Q) := fun i n x _ m => by
  refine leaves_via (P := Lone) ?_ _
  change Leaves Lone (Block.Machine.step i n m x)
  unfold Block.Machine.step
  repeat' split
  all_goals with_reducible first | exact start | exact keying | exact join | exact batch | exact online | exact gather | exact quiet

variable [NeZero kit.m]

/-- The relay of the note, cut after the resharing. -/
noncomputable def cut : Relay (Block.scheme caps) where
  Memory := Option (MoulinUnaided.Key × MoulinUnaided.Auth × Vec 5 ℤ)
  start _ := OptionT.run do let (key, _) ← keygen; let x ← reshare key; pure (key, x)
  named x := ⟨(x.map (·.1)).getD default, com 0⟩
  session msg x := (fun key => let k := key.getD default; ((⟨⟨k, com 0⟩, 2, 4⟩, Controls.request 2 k msg), x)) <$> OptionT.run do
    let (key, D, dq) ← OptionT.mk (pure x); let (W, _, Z) ← Controls.sign 2 1 key D dq msg 0
    let _ ← go 2 4 (.inl (.coordinate (Controls.request 2 key msg))); let _ ← go 2 4 (.inr (.last 0 W Z)); pure key

theorem once (msg) : cut.once msg = Controls.relay msg := by
  funext i
  simp only [Relay.once, cut, Controls.relay, Functor.map_map, OptionT.run_bind, OptionT.run_mk, Option.elimM, LawfulMonad.bind_assoc, pure_bind, map_bind]
  refine .trans (congrArg (Prog.bind _) (funext fun a => ?_)) (map_bind (m := Prog _ _) ..).symm
  cases a
  · rfl
  · refine (LawfulMonad.bind_assoc (m := Prog _ _) ..).trans (.trans (congrArg (Prog.bind _) (funext fun a => ?_)) (map_bind (m := Prog _ _) ..).symm)
    cases a <;> rfl

theorem plain : cut.Plain fun _ n => n ≤ 1 := by
  refine ⟨fun _ => ?_, fun m x => Asks.bind ?_ fun _ => trivial, fun m x => leaves_map _ (fun _ => ⟨by simp, rfl⟩) _⟩
  · simp only [cut, keygen, reshare, Controls.keying, name, Controls.round, vow, offer, go, Controls.move, map_eq_pure_bind]
    repeat' first | refine asks_then ?_ fun _ => ?_ | exact trivial | (refine ⟨?_, fun _ => trivial⟩; rintro _ _ _ ⟨⟩ <;> simp)
  · rcases x with _ | ⟨key, D, dq⟩
    · trivial
    change Asks _ (OptionT.run (Controls.sign 2 1 key D dq m 0 >>= _))
    simp only [cut, Controls.sign, signOn, toss, name, Controls.round, vow, offer, go, Controls.move, map_eq_pure_bind]
    repeat' first
      | refine asks_then ?_ fun _ => ?_ | exact trivial
      | (refine ⟨⟨by first | trivial | rfl, ?_⟩, fun _ => trivial⟩; rintro _ _ _ ⟨⟩ <;> simp [Controls.request]) | exact asks_oracle (fun _ => ⟨trivial, nofun⟩) _

/-- Its network is honest, and the first signature verifies whenever the events of the note's claim on delivery hold, which they can for a lined kit. -/
theorem signs (msg) : cut.network.Honest ∧ (Lined → 0 < chance msg Trial.Passes) ∧
    chance msg Trial.Passes ≤ (rom Moulin.IdealSigner.Oracle.law ((cut.network.scheme (Block.model caps) {1, 3}).first msg) true).toReal := by
  refine ⟨plain.honest, (passes_pos · msg), ?_⟩
  rw [← law_random]
  exact le_of_eq_of_le (by ring) (plain.signs _ id (single _) (fun _ _ _ _ _ _ _ _ _ => trivial) _ _ _ _ (once msg ▸ delivers msg))

end Games.N000001.Blocks
