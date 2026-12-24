import Games.N000001.QuantumGames
import Quantum.Lift.Proof.Layers
import Common.Hops.Game
/-! The translation of a quantum program of note 000005 sends no more messages than the program and has a form in the usual model of note 000001, in which a
slot adds one coded answer of one oracle, at four queries for one. -/
open Sylvanite Sylvanite.Quantum Common Common.Threshold Classical
namespace Games.N000001
variable {Q Y I V α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} [∀ q, Nonempty (R q)] [Fintype V] [AddCommGroup V]

section
variable (hash : ∀ q, Common.Prog Y RY (R q)) (c : I → Quantum.Prog R M Y RY α) (o : Y → Bool) (enc : ∀ y, RY y → V)

theorem skel_calls (c : Quantum.Prog R M Y RY α) (n) (h : c.Cost (weight 0 fun y => (o y).toNat) n) : Law.Calls o (tree hash c).skel n := by
  induction c generalizing n with
  | pure => trivial
  | sample p k ih => exact fun b _ => ih b _ (cost_sample.1 h b)
  | query x k ih =>
    obtain ⟨a, h⟩ := cost_query.1 h
    rcases x with (I | q) | y
    exacts [fun _ _ => ih _ _ (h _), fun _ _ => ih _ _ (h _), ⟨a, fun r => ih r _ (h r)⟩]

/-- The same adversary with each routine computed, added and uncomputed. -/
noncomputable def usual : _root_.Quantum.Attacker I Y RY α := (attacker hash c).unrolled o enc 1

/-- With `n` queries in superposition, `m` classical calls of oracles and `N` messages, both forms send `N` messages, and the second is of the usual model
with `4 n` queries and acts as the first on tables. -/
theorem usual_counts (one : ∀ q, Law.Plain o (hash q) 1) (code : ∀ y, o y → Function.Injective (enc y)) (n m N)
    (hn : ∀ i, (c i).Cost (weight 1 fun _ => 0) n) (hm : ∀ i, (c i).Cost (weight 0 fun y => (o y).toNat) m)
    (hN : ∀ i, (c i).Cost (weight 0 fun y => (!o y).toNat) N) :
    Sends o (attacker hash c).shadow N ∧ Sends o (usual hash c o enc).shadow N ∧ (usual hash c o enc).Usual o enc (4 * n) (4 * n) m ∧
      ∀ i, _root_.Quantum.SameOnTables o ((attacker hash c).shadow i) ((usual hash c o enc).shadow i) := by
  have caps := attacker_caps hash c o one n m hn hm
  have u := _root_.Quantum.Lifting.unrolls _ _ _ _ _ _ o o enc 1 _ _ _ code caps
  have v := _root_.Quantum.Lifting.unrolls _ _ _ _ _ _ o (!o ·) enc 1 _ _ _ code
    ⟨caps.1, fun i => _root_.Quantum.caps_of_skel (caps.2 i) (skel_calls hash _ _ _ (hN i))⟩
  have quiet {β} (f : Common.Prog Y RY β) (j) (h : Law.Plain o f j) : Law.Calls (!o ·) f 0 := by
    induction f generalizing j with
    | ret => trivial
    | draw => exact h.elim
    | ask x k ih => exact ⟨by simp [h.1], fun r => by simpa using ih r _ (h.2.2 r)⟩
  refine ⟨fun i => _root_.Quantum.calls_shadow_skel (caps.2 i) (quiet · 1) (skel_calls hash _ _ _ (hN i)) _,
    fun i => _root_.Quantum.calls_shadow_skel (v.1.2 i) ?_ (v.1.2 i).skel _, (show 2 * 1 * (2 * n) = 4 * n by omega) ▸ u.1, u.2⟩
  rintro _ ⟨x, hx, rfl⟩
  exact quiet _ 1 ⟨hx, Nat.one_pos, fun _ => trivial⟩
end

variable [∀ q, Countable (R q)] (ν : ∀ q, PMF (R q))

/-- EUF-CMA: the form in the usual model wins as often as the program of note 000005. -/
theorem euf_usual (Γ : SigScheme Q R) (c : Γ.PK → Quantum.Prog R M (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Bytes × Γ.Sig)) (enc : ∀ y, _ → V)
    (code : ∀ q, Function.Injective (enc (.inl q))) {n m N} (hn : ∀ i, (c i).Cost (weight 1 fun _ => 0) n)
    (hm : ∀ i, (c i).Cost (weight 0 fun y => y.isLeft.toNat) m) (hN : ∀ i, (c i).Cost (weight 0 fun y => (!y.isLeft).toNat) N) :
    let U := usual (fun q => call (.inl q)) c Sum.isLeft enc
    U.Usual Sum.isLeft enc (4 * n) (4 * n) m ∧ Sends Sum.isLeft U.shadow N ∧
      Γ.euf (.random ν) U.shadow = Γ.euf (.random ν) fun pk => down (den (fun q => up (call (.inl q))) (c pk)) := by
  obtain ⟨-, a, b, e⟩ := usual_counts (fun q => call (.inl q)) c Sum.isLeft enc (fun _ => by exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩)
    (by rintro (q | _) h; exacts [code q, nomatch h]) n m N hn hm hN
  refine ⟨b, a, .trans (served ν Γ.keygen (fun k => Γ.oracle k.2) (fun _ => []) _ fun H k => (e _ _ _ _ ?_).symm) (euf_quantum ν Γ c)⟩
  rintro (q | _) t h
  exacts [⟨H q, rfl⟩, nomatch h]

/-- The threshold game likewise. -/
theorem threshold_usual {τ : Types} {S : Threshold.Scheme τ Q R} (G : Model S) (C win) (c : _ → Quantum.Prog R M (Move S) Move.Reply α)
    (enc : ∀ y, _ → V) (code : ∀ q, Function.Injective (enc (.oracle q))) {n m N} (hn : ∀ i, (c i).Cost (weight 1 fun _ => 0) n)
    (hm : ∀ i, (c i).Cost (weight 0 fun y => y.isOracle.toNat) m) (hN : ∀ i, (c i).Cost (weight 0 fun y => (!y.isOracle).toNat) N) :
    let U := usual (fun q => call (.oracle q)) c Move.isOracle enc
    U.Usual Move.isOracle enc (4 * n) (4 * n) m ∧ Sends Move.isOracle U.shadow N ∧
      G.adv (.random ν) C win U.shadow = G.adv (.random ν) C win fun i => down (den (fun q => up (call (.oracle q))) (c i)) := by
  obtain ⟨-, a, b, e⟩ := usual_counts (fun q => call (.oracle q)) c Move.isOracle enc (fun _ => by exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩)
    (by rintro (q | _ | _ | _) h; exacts [code q, (nomatch h), (nomatch h), (nomatch h)]) n m N hn hm hN
  refine ⟨b, a, .trans ?_ (threshold_quantum ν G C win c)⟩
  simp only [Model.adv, Model.game, Model.play, LawfulMonad.bind_assoc]
  refine served ν S.setup (fun _ => G.answer) (fun k => ⟨⟨k.1, C.toList.map .corrupt⟩, k.2.1, k.2.2⟩) (fun _ o => win o.1 o.2) fun H k => (e _ _ _ _ ?_).symm
  rintro (q | _ | _ | _) t h
  exacts [⟨H q, rfl⟩, (nomatch h), (nomatch h), (nomatch h)]

end Games.N000001
