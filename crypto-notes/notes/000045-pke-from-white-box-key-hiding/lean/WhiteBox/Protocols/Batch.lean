import Shared.Cryptography.PublicKey.WeakSchemes
import WhiteBox.Background.XorLemma
import WhiteBox.Protocols.Execution
import WhiteBox.Protocols.Recovery

/-!
# From a hidden key to a hidden bit (Lemmas 5.3 and 5.6)

An eavesdropper on a simulated execution is sometimes wrong, or else `Rec` would find the key. By the XOR lemma, the XOR of
Bob's bits in a batch of simulated executions looks uniform. Real executions look like simulated ones even to Bob, so the
same holds for them.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Finset Shared

/-- The success of a randomized algorithm, in terms of its coins. -/
theorem success_law {X Y Ω : Type} [Finite Ω] [Nonempty Ω] (g : X → Ω → Y) (μ : Law (X × Y)) :
    success (fun x => law (g x)) μ = 1 - (unif Ω).ex fun ω => μ.pr fun z => g z.1 ω ≠ z.2 := by
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const, sub_sub_cancel]
  exact μ.ex_comm (unif Ω) _

/-- The factor that the reduction loses. The paper's is `λ`; the rest pays for drawing the target with fair coins. -/
def Params.reductionLoss (p : Params) : ℕ := p.keyLength * 2 ^ Nat.clog 2 (p.L * p.b + p.n')

theorem Params.reductionLoss_pos (p : Params) : 0 < p.reductionLoss := by
  obtain ⟨_, _, _⟩ := p.positive
  unfold reductionLoss keyLength
  positivity

section
variable {α : Type} {e : α → Tree} {p : α → Params} {π : Power}

@[ptime] theorem PParams.reductionLoss (h : PParams e p) : PTime e fun a => (p a).reductionLoss := by
  unfold Params.reductionLoss; ptime

theorem time_peel {ask : ∀ a, Position (p a) → Key (p a) → F2} (h : PParams e p)
    (hask : Time (ext e fun a => Position (p a) × Key (p a)) (fun x => ask x.1 x.2.1 x.2.2) π) :
    Time e (fun a => peel (ask a)) π := by
  unfold peel
  apply Time.iterate <;> relative

end

namespace Generator

/-! ## At one security parameter -/

section
variable {p : Params} (G : Generator p)

/-- Bob's view, when the generator's coins and Alice's addresses are given. -/
def withTarget (x : G.Coins × Addresses p) : Law G.Execution := law fun r => ((x.1, r), x.2)

theorem law_execute : law G.execute = G.access.bind G.withTarget := by
  rw [access, unif_map, law_bind, ← unif_prod_unif, law_prod, ← unif_prod_unif (Ξ := G.Coins)]
  exact (unif G.Coins).bind_congr fun ρ => (unif (TargetCoins p)).bind_comm (unif (Block p)) _

theorem unif_execution : unif G.Execution = (unif _).bind G.withTarget := by
  rw [← unif_prod_unif, ← unif_prod_unif (Ξ := G.Coins), ← unif_prod_unif (Ξ := G.Coins)]
  exact (unif G.Coins).bind_congr fun ρ => (unif (TargetCoins p)).bind_comm (unif (Addresses p)) _

/-- **Lemma 5.3,** in its statistical form. -/
theorem close_execute : Close (statDist G.access (unif _)) (law G.execute) (unif _) := by
  rw [law_execute, unif_execution]
  exact (close_statDist _ _).bind_left _

/-- Alice's view of a simulated execution, with Bob's bit. -/
def simulated : Law ((Addresses p × G.Transcript) × F2) := law fun x : G.Execution => ((x.2, G.transcript x), G.bobOutput x)

/-- The attack on the key that an eavesdropper gives. -/
def attack (eve : Addresses p × G.Transcript → F2) (x : Str G.length × Addresses p × Entries p) : Key p :=
  recover (fun i c τ => eve (c, x.1, i.coins, τ)) x.2.1 x.2.2

theorem attack_fails (eve : Addresses p × G.Transcript → F2) :
    (G.leakage.pr fun z => G.attack eve z.1 ≠ z.2) ≤ p.reductionLoss * G.simulated.pr fun z => eve z.1 ≠ z.2 := by
  have loss : p.reductionLoss = #(univ : Finset (Position p)) * Fintype.card (TargetCoins p) := by
    rw [card_univ, card_position]; simp [Params.reductionLoss]
  rw [leakage, Law.pr_map, pr_unif_prod, simulated, pr_law, pr_unif_prod, ex_unif_pair (Ξ := G.Coins), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ρ => (recover_fails (fun i c τ => eve (c, G.pub ρ, i.coins, τ)) (G.key ρ)).trans ?_
  rw [loss, Nat.cast_mul, mul_assoc, ← sum_eq_card_mul_ex_unif, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ =>
    le_of_eq_of_le ?_ (single_le_sum (fun _ _ => Law.pr_nonneg ..) (mem_univ x.target.coins))
  simp only [transcript, bobOutput, targetOf_coins]
  rfl

variable {m : ℕ}

/-- The transcript of a batch. -/
def transcripts (x : Fin m → G.Execution) : Fin m → G.Transcript := fun j => G.transcript (x j)

/-- Bob's output in a batch. -/
def bobXor (x : Fin m → G.Execution) : F2 := ∑ j, G.bobOutput (x j)

/-- Alice's output in a batch. -/
def aliceXor (v : Fin m → Block p) (τ : Fin m → G.Transcript) : F2 := ∑ j, G.aliceOutput (v j) (τ j)

/-- A real batch. -/
def executeAll (u : Fin m → G.BobCoins × Block p) : Fin m → G.Execution := fun j => G.execute (u j)

theorem law_executeAll (m : ℕ) : law G.executeAll = (law G.execute).iid (Fin m) := law_pi_eq_pi fun _ => G.execute

theorem pr_xors_differ (m : ℕ) : ((unif (Fin m → G.BobCoins × Block p)).pr fun u =>
    G.bobXor (G.executeAll u) ≠ G.aliceXor (fun j => (u j).2) (G.transcripts (G.executeAll u))) ≤ m * G.error := by
  rw [unif_fun]
  exact (pr_sum_ne_le m _ (fun u => G.bobOutput (G.execute u)) fun u => G.aliceOutput u.2 (G.transcript (G.execute u))).trans
    (mul_le_mul_of_nonneg_left G.pr_outputs_differ m.cast_nonneg)

end
end Generator

namespace PGenerator
variable {α : Type} {e : α → Tree} {p : α → Params} {G : ∀ a, Generator (p a)} {π : Power} {m : α → ℕ} (h : PGenerator e G π)
  (hm : PTime e m) {x : ∀ a, Fin (m a) → (G a).Execution}
include h hm

@[ptime] theorem transcripts (hx : PTime e x) : Time e (fun a => (G a).transcripts (x a)) π := by
  unfold Generator.transcripts; relative

@[ptime] theorem bobXor (hx : PTime e x) : Time e (fun a => (G a).bobXor (x a)) π := by unfold Generator.bobXor; relative

@[ptime] theorem aliceXor {v : ∀ a, Fin (m a) → Block (p a)} {τ : ∀ a, Fin (m a) → (G a).Transcript} (hv : PTime e v)
    (hτ : PTime e τ) : Time e (fun a => (G a).aliceXor (v a) (τ a)) π := by unfold Generator.aliceXor; relative

@[ptime] theorem executeAll {u : ∀ a, Fin (m a) → (G a).BobCoins × Block (p a)} (hu : PTime e u) :
    Time e (fun a => (G a).executeAll (u a)) π := by unfold Generator.executeAll; relative

end PGenerator

/-! ## For a secure generator -/

namespace Generator
variable {s : Setting} {p : ℕ → Params} {G : ∀ t, Generator (p t)}

/-- **Lemma 5.3.** Bob cannot tell a real execution from a simulated one. -/
theorem IsSecure.real_looks_simulated (secure : IsSecure s G) (efficient : IsEfficient s G) :
    LooksLike s.hostile (fun t => law (G t).execute) fun _ => unif _ :=
  have := efficient.hostile
  ((secure.pseudorandom.looksLike).bind (fun t => (G t).withTarget) (by unfold withTarget; relative)).congr
    (fun t => (G t).law_execute) fun t => (G t).unif_execution

/-- Every eavesdropper on a simulated execution errs with a noticeable probability. -/
theorem IsSecure.simulated_is_hard (secure : IsSecure s G) (efficient : IsEfficient s G) :
    ∃ q, PTime enc q ∧ (∀ t, 0 < q t) ∧ Hard s.hostile q fun t => (G t).simulated := by
  have hG := efficient.hostile
  obtain ⟨d, unbreakable⟩ := secure.unbreakable
  refine ⟨fun t => (t + 1) ^ d * (p t).reductionLoss, by ptime, fun t => Nat.mul_pos (by positivity) (p t).reductionLoss_pos,
    fun A hA => ?_⟩
  obtain ⟨r, eve, hr, heve, same⟩ := hA.common (f := A) (by ptime)
  have attacks : Sample (ext enc fun t => Str (G t).length × Addresses (p t) × Entries (p t))
      (fun x => law fun ω => (G x.1).attack (eve x.1 · ω) x.2) s.hostile := by
    simp only [attack, recover, Position.target, Position.aim]
    exact .law (by ptime) (time_peel (by ptime) (by relative))
  filter_upwards [unbreakable (fun t x => law fun ω => (G t).attack (eve t · ω) x) attacks.adversary, eventually_gt_atTop 0]
    with t bounded large
  have fails := (unif (Str (r t))).ex_mono fun ω => (G t).attack_fails (eve t · ω)
  have smaller : (1 / ((t + 1) ^ d : ℕ) : ℝ) ≤ 1 / t ^ d :=
    Nat.cast_pow (α := ℝ) t d ▸ one_div_natCast_le (Nat.pow_pos large) (Nat.pow_le_pow_left t.le_succ d)
  rw [Law.ex_const_mul] at fails
  rw [success_law] at bounded
  rw [show A t = _ from funext (same t), success_law, sub_le_sub_iff_left, Nat.cast_mul, ← div_div,
    div_le_iff₀' (Nat.cast_pos.2 (p t).reductionLoss_pos)]
  linarith

/-- So does every eavesdropper on a real execution. -/
theorem IsSecure.real_is_hard (secure : IsSecure s G) (efficient : IsEfficient s G) :
    ∃ d : ℕ, Hard s.hostile (· ^ d) fun t => (law (G t).execute).map fun x => ((G t).transcript x, (G t).bobOutput x) :=
  have := efficient.hostile
  let ⟨_, hq, pos, hard⟩ := secure.simulated_is_hard efficient
  Hard.of_looksLike (ν := fun t => law fun x => ((G t).transcript x, (G t).bobOutput x))
    (fun A _ => hard (fun t x => A t x.2) (by relative)) hq pos
    ((secure.real_looks_simulated efficient).map fun t x => ((G t).transcript x, (G t).bobOutput x))

/-- The form in which Section 8 uses this. -/
theorem IsSecure.exists_hard_target (secure : IsSecure s G) (efficient : IsEfficient s G) :
    ∃ d : ℕ, ∀ eve : ∀ t, Str (G t).length → Target (p t) → Conversation (p t) → F2,
      Time (ext enc fun t => Str (G t).length × Target (p t) × Conversation (p t))
        (fun x => eve x.1 x.2.1 x.2.2.1 x.2.2.2) s.hostile →
      ∀ᶠ t : ℕ in atTop, ∃ i, 1 / (t : ℝ) ^ d ≤ (G t).access.pr fun x =>
        eve t ((G t).pub x.1) i (conversation ((G t).key x.1) i x.2) ≠ bobBit ((G t).key x.1) i x.2 := by
  have hG := efficient.hostile
  obtain ⟨d, hard⟩ := secure.real_is_hard efficient
  refine ⟨d, fun eve heve =>
    (hard (fun t τ => .pure (eve t τ.1 (targetOf τ.2.1) τ.2.2)) (by relative)).mono fun t bounded => ?_⟩
  obtain ⟨r, worst⟩ := (unif (TargetCoins (p t))).exists_le_ex fun r => (G t).access.pr fun x =>
    eve t ((G t).pub x.1) (targetOf r) (conversation ((G t).key x.1) (targetOf r) x.2) =
      bobBit ((G t).key x.1) (targetOf r) x.2
  simp only [law_execute, Nat.cast_pow] at bounded
  refine ⟨targetOf r, ?_⟩
  rw [Law.pr_not, le_sub_comm]
  exact worst.trans ((Law.ex_comm _ (G t).access _).trans_le bounded)

/-- What Lemma 5.6 says about batches of `m` executions. -/
structure SecureBatch (π : Power) (G : ∀ t, Generator (p t)) (m : ℕ → ℕ) : Prop where
  size : PTime enc m
  /-- Bob cannot tell a real batch from a simulated one. -/
  alike : LooksLike π (fun t => law ((G t).executeAll (m := m t))) fun _ => unif _
  /-- In a simulated batch his output is hidden even from Alice. -/
  simulated : HiddenBit π fun t => law fun x : Fin (m t) → _ => ((fun j => (x j).2, (G t).transcripts x), (G t).bobXor x)
  /-- In a real batch it is hidden from an eavesdropper. -/
  real : HiddenBit π fun t => (law ((G t).executeAll (m := m t))).map fun x => ((G t).transcripts x, (G t).bobXor x)

/-- **Lemma 5.6.** -/
theorem IsSecure.exists_secureBatch (secure : IsSecure s G) (efficient : IsEfficient s G) :
    ∃ m, SecureBatch s.hostile G m := by
  have hG := efficient.hostile
  obtain ⟨q, hq, pos, hard⟩ := secure.simulated_is_hard efficient
  have alike : LooksLike s.hostile (fun t => law ((G t).executeAll (m := t * q t))) fun _ => unif _ :=
    ((secure.real_looks_simulated efficient).iid fun t => t * q t).congr (fun t => (G t).law_executeAll _)
      fun _ => unif_fun ..
  have simulated : HiddenBit s.hostile fun t =>
      law fun x : Fin (t * q t) → _ => ((fun j => (x j).2, (G t).transcripts x), (G t).bobXor x) :=
    ((hard.xor hq pos (by unfold Generator.simulated; relative)).map fun _ x => (fun j => (x j).1, fun j => (x j).2)).congr
      fun t => by rw [xorOfCopies, Generator.simulated, Law.iid, ← law_pi_eq_pi]; rfl
  exact ⟨fun t => t * q t, by ptime, alike, simulated,
    (simulated.map fun _ x => x.2).of_looksLike (alike.map fun t x => ((G t).transcripts x, (G t).bobXor x))⟩

end Generator
end WhiteBox
