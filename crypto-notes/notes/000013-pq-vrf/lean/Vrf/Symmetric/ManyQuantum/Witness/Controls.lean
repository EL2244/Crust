import Vrf.Symmetric.ManyQuantum.Proof.Derived
import Vrf.Symmetric.Quantum.Witness.Controls
/-! # The premises hold for two owners, and the terms are needed -/
noncomputable section
namespace Vrf.Symmetric.ManyQuantum.Witness
open Classical Vole Qrom Function AsconVrf Quantum.Witness
open Vrf.Core hiding Played
open Common hiding right PK Block
open Nizk (rom)

abbrev Input := Bits (Fin 256)
abbrev trees := Crt.even 9 112
/-- At nine trees and inputs of 256 bits, the premises hold with a key for the coins, with fresh coins and with derived coins. A player
that asks the second owner for a proof meets the counts, and so does an attacker with one slot and one layer on H′. -/
def Meets : Prop := trees.Exact ∧ sizes.covers ∧ (∀ co, Finite (Pt (S := (lean Input trees 136 sizes co 0).S) (rel Input trees.K) (lean Input trees 136 sizes co 0).X)) ∧
  (Coins.fresh (Key := sizes.Key) (Sent := sizes.Sent)).Unkeyed ∧ (2 ^ 256 : ℝ) ≤ Fintype.card sizes.Salt ∧ (2 ^ 256 : ℝ) ≤ Fintype.card sizes.D ∧
  (let S := (withKey Input trees 136 sizes (.keyed () 0) .hashed (digests (S := form.S) form.R form.X) id rfl).outputsAny 2 Bool
   Many.Meets (S := S) (fun _ => (·.1.isSome) <$> left (right (call (R := S.Reply) (.act (.prove 1 0 ()))))) 0 0 0 1) ∧
  (let S := (named Input trees 136 sizes .fresh).outputsAny 2 Cipher.Dg
   Many.Meets (S := S) (fun _ => (·.1.isSome) <$> left (right (call (R := S.Reply) (.act (.prove 1 0 ()))))) 0 0 0 1) ∧
  ∃ A : (named Input trees 136 sizes (.derived ())).Caller Cipher.Dg 2 fun _ : Bool × Block => Block,
    A.Caps (Sum.elim Sum.isLeft all) 1 1 1 0 ∧ (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel 1) ∧
    ¬ A.Caps (Sum.elim Sum.isLeft all) 1 0 0 0
theorem meets : Meets := by
  have : Finite (St Input) := .of_injective (fun s : St Input => (s.pk, s.x, s.y, s.d, s.h, s.e)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ e => by
    cases e; rfl
  have c : (2 ^ 256 : ℝ) ≤ Fintype.card (Bits (Fin 256)) := by norm_num
  let S : Quantum.Regs := { X := Unit, V := Cipher.Dg, W := Unit, K := 1 }
  refine ⟨Crt.exact_9_112, rfl, fun co => ?_, trivial, c, c,
    ⟨(playing.1 ..).2.2.1 _ fun _ => by exact ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨(playing.1 ..).2.2.1 _ fun _ => by exact ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨S, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inl (.inl (.inr ((k 1, 0), 0)))) .ret)
      (.ask (.inl (.inr (.act (.prove 1 0 ())))) fun _ => .ret True)⟩, ⟨?_, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl,
      fun _ => trivial⟩⟩, fun k => ⟨le_rfl, fun _ => trivial⟩, fun h => absurd (h.2 fun _ => (0 : PK)).2.1 (by simp)⟩
  · have : Finite (rel Input trees.K).St := this
    have : Finite (rel Input trees.K).M0 := inferInstanceAs (Finite Unit)
    have : Finite (rel Input trees.K).Msg := inferInstanceAs (Finite Unit)
    exact finite_pt
  · rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
/-- With a constant function, no error of hiding and one owner, δ is 1/2, so the telling term is needed. Two owners with one
public key are flawed. -/
def Needed : Prop := let E := rom (V := Nothing) Env.closed nofun
  mute.Ok ∧ mute.tells.Ok ∧ mute.tells.Hides nofun (fun _ _ _ _ _ => 0) ∧ mute.F.keyed.flawed 1 mute.good E = 0 ∧
  (mute.tells.sim 1 (.pure ())).delta E (fun _ => unif Bool) asking = 1 / 2 ∧ mute.F.keyed.flawed 2 mute.good E = 1
theorem needed : Needed := by
  refine ⟨Quantum.Witness.needed.1, mute.tells_ok, fun U _ owner E wit p j q d h n hE hw hp => ?_,
    Nizk.pr_zero _ (by simp [Leaves, injective_of_subsingleton]; exact Hop.leaves_map _ fun _ => id), ?_, Nizk.pr_one _ (.inr fun h => nomatch @h 0 1 rfl)⟩
  · have := Quantum.Witness.needed.2.1 E wit p j q d h n hE hw hp
    rw [Told.tells_run, (Prog.Same.sample_const _ (p.via (proving wit fun _ _ => pure none))).pr]
    rwa [(Prog.Same.sample_const _ (p.via (proving wit fun _ _ => pure none))).pr] at this
  · have a : (mute.crowd 1).real (rom (V := Nothing) Env.closed nofun) asking = 1 := Nizk.pr_one _ rfl
    have b : (rom (V := Nothing) Env.closed nofun).Pr (((mute.tells.sim 1 (.pure ())).game fun _ => unif Bool).run asking ()) = 1 / 2 := by
      have e : ((mute.tells.sim 1 (.pure ())).game fun _ => unif Bool).run asking () =
        sample (each 1 fun _ => .pure ()) >>= fun _ => sample (unif Bool) >>= fun y => pure (some y = some true) := rfl
      rw [e, (Prog.Same.sample_const _ _).pr, Env.Pr, ← mean_ind_true, Env.mean_law]
      simp only [mean_lawWith_sample_seq, mean_lawWith_pure, mean_const]
      simp [ind, mean, unif]
    rw [System.Sim.delta, a, b]; norm_num [abs_of_pos]
/-- A call for the salt of (pk, x, y), or for H′ there, is a guess for the owner of pk until that entry is opened. The opening of another
entry does not end it, and a key that nobody holds gives no guess. A test passes for its own owner's offset alone. -/
def Pins : Prop := ∀ (In : Type) G c z r (pk : Fin 2 → PK) (s : St In) (y' : Block), Injective pk → s.pk = pk 1 →
  let N := named In G c z (.derived r); let g := N.guess (Y := Cipher.Dg) (Many.saltOf In G c z r) pk
  (∀ L ∈ [[], [((0, s.x), y')]], g L (.inl (.inl (.inr (.salt s r)))) = some ((1, s.x), s.y) ∧ g L (.inl (.inr ((s.pk, s.x), s.y))) = some ((1, s.x), s.y)) ∧
  g [((1, s.x), y')] (.inl (.inl (.inr (.salt s r)))) = none ∧ (∀ p, (∀ i, pk i ≠ p) → g [] (.inl (.inr ((p, s.x), s.y))) = none) ∧
  ∀ (k : Fin 2 → Keys.Key) i δ, ((hashFrame In fun _ : Empty => Unit).keyed.sees 2 (some (k, ())) (i, δ)).isSome ↔ δ = offset (k i)
theorem pins : Pins := fun In G c z r pk s y' inj e => by
  refine ⟨fun L hL => ?_, ?_, fun p h => ?_, fun k i δ => by simp [Keyed.sees]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> simp [Told.Named.guess, Many.saltOf, e, holder_self inj] <;> erw [Option.bind_some] <;> simp [e, holder_self inj]
  · simp only [Told.Named.guess, Many.saltOf, if_true]; erw [Option.bind_some]; dsimp only [id]; simp [e, holder_self inj]
  · simp [Told.Named.guess, holder, h]
end Vrf.Symmetric.ManyQuantum.Witness
