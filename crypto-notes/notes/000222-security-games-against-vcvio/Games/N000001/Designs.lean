import Games.N000001.MoulinNotes
import MoulinUnaided.Wire.Main
import MoulinUnaided.Proof.Cheap
import MoulinUnaided.Controls.Main
import Block.Statement.Claims
import MoulinHelped.Threshold.Statement
import MoulinMajority.Threshold.Statement
import Gyre.Engine.Statement.Scheme
import Glaze.Game.Statement.Protocol
import Graupel.Statement.Game
/-! The designs of note 000001 that play the common threshold game: their chances of forgery bound EUF-CMA of the committee. For unaided Moulin the bound is
carried over, and the relay of the note makes a committee that signs. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001

/-- The models of these designs meet `Bears`. -/
theorem designs_bear : (∀ Q, Bears (MoulinUnaided.model Q)) ∧ (∀ [MoulinTracked.Signer.Kit] Q, Bears (Block.model Q)) ∧
    (∀ G, Bears (MoulinHelped.Threshold.model G)) ∧ (∀ G, Bears (MoulinMajority.Threshold.model G)) ∧
    (∀ Γ a s, Bears (Glaze.Game.model Γ a s)) ∧ (∀ p E, Bears (Gyre.Engine.Scheme.model p E)) ∧
    ∀ E (F : Graupel.Primitives E) T N, Bears (Graupel.model F T N) :=
  ⟨fun Q => (bears (S := MoulinUnaided.scheme Q) _).1, fun Q => (bears (S := Block.scheme Q) _).1, fun _ => (bears _).1, fun _ => (bears _).1,
    fun Γ _ _ => (bears (S := Glaze.Game.scheme Γ) _).1, fun _ _ => (bears _).1, fun _ _ _ _ _ _ h => ⟨h, fun _ e => (Finset.card_le_card e).trans_lt h⟩⟩

/-- Graupel counts a message as signed at one of two moments of its own. -/
theorem graupel_le {E} (F : Graupel.Primitives E) (T N moment C) {Z : Network (Graupel.scheme F T N)} (h : Z.Honest) (s₀ A) :
    (rom Graupel.Oracle.dist ((Z.scheme (Graupel.model F T N) C).euf A) true).toReal ≤ Graupel.forge F T N moment C (Z.plays s₀ A) := by
  rw [← law_random]
  refine forged_le C h (designs_bear.2.2.2.2.2.2 E F T N) _ 4 s₀ A _ fun w f _ new => ?_
  cases moment
  exacts [fun y => new _ _ fun _ _ ⟨i, x, n, z, _⟩ => ⟨i, x, n, z⟩, fun y => new _ _ fun c _ ⟨_, n, _, _, z, _⟩ => ⟨c, rfl, n, z⟩]

section
open MoulinUnaided Moulin

/-- Unaided Moulin over ideal preprocessing and channels: with one key, a standard forger wins at most as often as the simulator against the ideal signer, plus
`Q.checks`. -/
theorem moulin_bound (Q C) (one : Q.names = 1) {Z : Network (MoulinUnaided.scheme Q)} (h : Z.Honest) (s₀ A) :
    (rom IdealSigner.Oracle.law ((Z.scheme (model Q) C).euf A) true).toReal ≤
      (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C (Z.plays s₀ A))) + Q.checks := by
  rw [← law_random]
  exact (committee_le C h (designs_bear.1 Q) _ 4 s₀ A _ (by simp)).trans (online Q C _ one)

open Controls

/-- The relay of the note, cut after the resharing. -/
noncomputable def moulinRelay : Relay (MoulinUnaided.scheme caps) where
  Memory := Option (Key × Auth × Vec 5 ℤ)
  start _ := OptionT.run do let (key, _) ← keygen; let x ← reshare key; pure (key, x)
  named x := ⟨(x.map (·.1)).getD default, com 0⟩
  session msg x := (fun key => let k := key.getD default; ((⟨⟨k, com 0⟩, 2, 4⟩, Controls.request 2 k msg), x)) <$> OptionT.run do
    let (key, D, dq) ← OptionT.mk (pure x); let (W, _, Z) ← sign 2 1 key D dq msg 0
    let _ ← go 2 4 (.inl (.coordinate (Controls.request 2 key msg))); let _ ← go 2 4 (.inr (.last .small 0 W Z)); pure key

theorem moulin_once (msg) : moulinRelay.once msg = Controls.relay msg := by
  funext i
  simp only [Relay.once, moulinRelay, Controls.relay, Functor.map_map, OptionT.run_bind, OptionT.run_mk, Option.elimM, LawfulMonad.bind_assoc, pure_bind, map_bind]
  refine .trans (congrArg (Prog.bind _) (funext fun a => ?_)) (map_bind (m := Prog _ _) ..).symm
  cases a
  · rfl
  · refine (LawfulMonad.bind_assoc (m := Prog _ _) ..).trans (.trans (congrArg (Prog.bind _) (funext fun a => ?_)) (map_bind (m := Prog _ _) ..).symm)
    cases a <;> rfl

theorem asks_then {Q α β} {R : Q → Type} {P : Q → Prop} {p : OptionT (Prog Q R) α} {k : α → OptionT (Prog Q R) β} (h : Asks P p.run) (hk : ∀ a, Asks P (k a).run) :
    Asks P (p >>= k).run := h.bind fun | none => trivial | some a => hk a

theorem leaves_map {Q α β} {R : Q → Type} {P : β → Prop} (g : α → β) (h : ∀ a, P (g a)) (p : Prog Q R α) : Leaves P (g <$> p) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih

theorem moulin_plain : moulinRelay.Plain fun _ n => n ≤ 1 := by
  refine ⟨fun _ => ?_, fun m x => Asks.bind ?_ fun _ => trivial, fun m x => leaves_map _ (fun _ => ⟨by simp, rfl⟩) _⟩
  · simp only [moulinRelay, keygen, reshare, keying, name, Controls.round, vow, offer, go, Controls.move, map_eq_pure_bind]
    repeat' first | refine asks_then ?_ fun _ => ?_ | exact trivial | (refine ⟨?_, fun _ => trivial⟩; rintro _ _ _ ⟨⟩ <;> simp)
  · rcases x with _ | ⟨key, D, dq⟩
    · trivial
    change Asks _ (OptionT.run (sign 2 1 key D dq m 0 >>= _))
    simp only [moulinRelay, Controls.sign, name, Controls.round, vow, offer, go, Controls.move, map_eq_pure_bind]
    repeat' first
      | refine asks_then ?_ fun _ => ?_ | exact trivial
      | (refine ⟨⟨by first | trivial | rfl, ?_⟩, fun _ => trivial⟩; rintro _ _ _ ⟨⟩ <;> simp [Controls.request]) | exact asks_oracle (fun _ => ⟨trivial, nofun⟩) _

/-- It is an honest network, and the first signature of its committee verifies whenever the events of the note's claim on delivery hold, which has a positive chance. -/
theorem moulin_signs (msg) : moulinRelay.network.Honest ∧ 0 < chance msg Trial.Passes ∧
    chance msg Trial.Passes ≤ (rom IdealSigner.Oracle.law ((moulinRelay.network.scheme (model caps) {1, 3}).first msg) true).toReal := by
  refine ⟨moulin_plain.honest, not_rare.2.2 msg, ?_⟩
  rw [← law_random]
  refine le_of_eq_of_le (by ring) (moulin_plain.signs _ id (moulin_single _).1 (fun _ _ _ _ => ?_) _ _ _ _ (moulin_once msg ▸ relay_delivers msg))
  exact fun _ _ _ _ _ => trivial

/-! The same on real messages, for any PRF and hash of the channels. -/
open Common.Channels
variable (f : Functions)

theorem wire_bound (Q C) (one : Q.names = 1) {Z : Network (Real (protocol Q) (suite f))} (h : Z.Honest) (s₀ A) (b : Bounded f Q (Z.plays s₀ A)) :
    (rom IdealSigner.Oracle.law ((Z.scheme (wired (model Q)) C).euf A) true).toReal ≤
      (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C (simulator 2 (Z.plays s₀ A)))) + Q.checks + wireCost f Q C (Z.plays s₀ A) := by
  rw [← law_random]
  exact (committee_le (M := wired (model Q)) C h (designs_bear.1 Q) _ 4 s₀ A _ (by simp)).trans (wire_to_signer f Q C _ one b)

noncomputable def wireRelay : Relay (Real (protocol caps) (suite f)) where
  Memory := Option (Key × Auth × Vec 5 ℤ)
  start _ := OptionT.run do let (key, _) ← Wire.keygen; let x ← Wire.reshare key; pure (key, x)
  named x := ⟨(x.map (·.1)).getD default, com 0⟩
  session msg x := (fun key => let k := key.getD default; ((⟨⟨k, com 0⟩, 2, 4⟩, Controls.request 2 k msg), x)) <$> OptionT.run do
    let (key, D, dq) ← OptionT.mk (pure x); let (W, Z) ← Wire.sign key D dq msg
    let _ ← Wire.go 2 4 (.inl (.coordinate (Controls.request 2 key msg))) .none; let _ ← Wire.go 2 4 (.inr (.last .small 0 W Z)) .none; pure key

theorem wire_once (msg) : (wireRelay f).once msg = Wire.relay msg := by
  funext i
  simp only [Relay.once, wireRelay, Wire.relay, Functor.map_map, OptionT.run_bind, OptionT.run_mk, Option.elimM, LawfulMonad.bind_assoc, pure_bind, map_bind]
  refine .trans (congrArg (Prog.bind _) (funext fun a => ?_)) (map_bind (m := Prog _ _) ..).symm
  cases a
  · rfl
  · refine (LawfulMonad.bind_assoc (m := Prog _ _) ..).trans (.trans (congrArg (Prog.bind _) (funext fun a => ?_)) (map_bind (m := Prog _ _) ..).symm)
    cases a <;> rfl

theorem wire_plain : (wireRelay f).Plain fun _ n => n ≤ 1 := by
  refine ⟨fun _ => ?_, fun m x => Asks.bind ?_ fun _ => trivial, fun m x => leaves_map _ (fun _ => ⟨by simp, rfl⟩) _⟩
  · simp only [wireRelay, Wire.keygen, Wire.reshare, Wire.keying, Wire.name, Wire.round, Wire.vow, Wire.go, Wire.move, map_eq_pure_bind]
    repeat' first | refine asks_then ?_ fun _ => ?_ | exact trivial | (refine ⟨?_, fun _ => trivial⟩; rintro _ _ _ ⟨⟩ <;> simp) | split
  · rcases x with _ | ⟨key, D, dq⟩
    · trivial
    change Asks _ (OptionT.run (Wire.sign key D dq m >>= _))
    simp only [wireRelay, Wire.sign, Wire.name, Wire.round, Wire.vow, Wire.go, Wire.move, map_eq_pure_bind]
    repeat' first
      | refine asks_then ?_ fun _ => ?_ | exact trivial
      | (refine ⟨⟨by first | trivial | rfl, ?_⟩, fun _ => trivial⟩; rintro _ _ _ ⟨⟩ <;> simp [Controls.request]) | exact asks_oracle (fun _ => ⟨trivial, nofun⟩) _ | split

theorem calls_then {Q α β} {R : Q → Type} {o} {p : OptionT (Prog Q R) α} {k : α → OptionT (Prog Q R) β} {n N} (h : p.run.Calls o n) (hk : ∀ a, (k a).run.Calls o (N - n))
    (le : n ≤ N) : (p >>= k).run.Calls o N := by
  rw [calls_iff] at h ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  refine up_bind .. ▸ cost_bind h fun | none => .pure _ _ | some a => (calls_iff ..).1 (Nat.add_sub_cancel_left .. ▸ hk a :)

/-- This network makes at most 40 moves at the start and 310 for a signature. -/
theorem wire_calls (o) : (∀ i, ((wireRelay f).network.start i).Calls o 40) ∧ ∀ m x, ((wireRelay f).network.sign m x).Calls o (60 + 5 * 50) := by
  have one (o) (x : Move (Real (protocol caps) (suite f))) : (call (R := Move.Reply) x).Calls o 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
  have go (o i n x e) : (Wire.go (f := f) i n x e).run.Calls o 1 := calls_then (one ..) (fun _ => trivial) le_rfl
  have name (o s t) : (Wire.name (f := f) s t).run.Calls o 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
  have round (o i n x e p h) : (Wire.round (f := f) i n x e p h).run.Calls o 1 := calls_then (go ..) (fun _ => by split <;> trivial) le_rfl
  have vow (o i n x p h) : (Wire.vow (f := f) i n x p h).run.Calls o 3 := by
    refine calls_then (go ..) (fun _ => ?_) (by omega); split
    · exact calls_then (one ..) (fun _ => calls_then (go ..) (fun _ => by split <;> trivial) (by omega)) (by omega)
    · trivial
  have pick (o key m w) : (OptionT.mk ((Core.pickOn call key m w).via fun z => call (Move.oracle (S := Real (protocol caps) (suite f)) z))).run.Calls o 35 :=
    calls_oracle o (calls_pickOn (a := 1) (fun _ => by simp [call, Prog.Calls]) ..)
  have session (o N) (le : 50 ≤ N) (m x) : ((wireRelay f).session m x).Calls o N := by
    refine calls_map _ ?_
    rcases x with _ | ⟨key, D, dq⟩
    · trivial
    change Prog.Calls _ (OptionT.run (Wire.sign key D dq m >>= _)) _
    simp only [Wire.sign, LawfulMonad.bind_assoc]
    repeat' first
      | refine calls_then (name ..) (fun _ => ?_) (by omega) | refine calls_then (round ..) (fun _ => ?_) (by omega) | refine calls_then (vow ..) (fun _ => ?_) (by omega)
      | refine calls_then (go ..) (fun _ => ?_) (by omega) | refine calls_then (pick ..) (fun _ => ?_) (by omega)
      | refine calls_then (n := 0) trivial (fun _ => ?_) (by omega) | exact trivial
  refine network_calls _ o (fun _ => ?_) (session o _ (by omega)) (session _ _ le_rfl) fun _ _ _ _ => by simp [Prog.Calls, Prog.via, accepts, verify, recompute, digest, call, bind, Prog.bind, pure]
  simp only [wireRelay, Wire.keygen, Wire.reshare, Wire.keying, LawfulMonad.bind_assoc, map_eq_pure_bind]
  repeat' first
    | refine calls_then (name ..) (fun _ => ?_) (by omega) | refine calls_then (round ..) (fun _ => ?_) (by omega) | refine calls_then (vow ..) (fun _ => ?_) (by omega)
    | refine calls_then (go ..) (fun _ => ?_) (by omega) | refine calls_then (n := 0) trivial (fun _ => ?_) (by omega) | exact trivial

theorem wire_signs (msg) : (wireRelay f).network.Honest ∧
    chance msg Trial.Passes ≤ (rom IdealSigner.Oracle.law (((wireRelay f).network.scheme (wired (model caps)) {1, 3}).first msg) true).toReal := by
  refine ⟨(wire_plain f).honest, ?_⟩
  rw [← law_random]
  exact le_of_eq_of_le (by ring) ((wire_plain f).signs _ id ((moulin_single _).2 f) (fun _ _ _ _ _ _ _ _ _ => trivial) _ _ _ _ (wire_once f msg ▸ wire_relay_delivers f msg))
end

end Games.N000001
