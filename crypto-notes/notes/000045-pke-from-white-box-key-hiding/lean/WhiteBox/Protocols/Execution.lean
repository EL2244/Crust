import WhiteBox.Background.Indistinguishable
import WhiteBox.Cipher.Time
import WhiteBox.Protocols.Basic

/-!
# One execution of the basic protocol

Bob's coins are those of the generator and those that choose the target. Together with Alice's addresses they determine the
transcript and his output. In a *real* execution the addresses come from an input, and in a *simulated* one they are uniform.

Fair coins cannot draw the paper's random target exactly. All that matters is that every target has a noticeable probability.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-! ## Choosing the target -/

/-- Enough coins to number the targets. -/
abbrev TargetCoins (p : Params) : Type := Str (Nat.clog 2 (p.L * p.b + p.n'))

section
variable {p : Params}

/-- The target with the number `r`, or the first target if there is none. -/
def targetOf (r : TargetCoins p) : Target p := (allOf (Target p)).getD (num r) default

/-- Coins that give the target `i`. -/
def Target.coins (i : Target p) : TargetCoins p := bin _ ((allOf (Target p)).findIdx (· = i))

@[simp] theorem targetOf_coins (i : Target p) : targetOf i.coins = i := by
  have found : (allOf (Target p)).findIdx (· = i) < (allOf (Target p)).length :=
    List.findIdx_lt_length.2 ⟨i, by simp, by simp⟩
  rw [targetOf, Target.coins, num_bin (lt_of_lt_of_le (by simpa using found) (Nat.le_pow_clog one_lt_two _)),
    List.getD_eq_getElem _ _ found]
  exact of_decide_eq_true (List.findIdx_getElem (w := found))

/-! ## Transcripts and outputs -/

namespace Generator
variable (G : Generator p)

abbrev BobCoins : Type := G.Coins × TargetCoins p

/-- Bob's view: his coins and Alice's addresses. A simulated execution is a uniform element of this type. -/
abbrev Execution : Type := G.BobCoins × Addresses p

/-- The real execution with the given coins of Bob and the given input of Alice. -/
def execute (u : G.BobCoins × Block p) : G.Execution := (u.1, accessPattern (G.round (G.pub u.1.1)) (G.key u.1.1).1 u.2)

abbrev Transcript : Type := Str G.length × TargetCoins p × Conversation p

def transcript : G.Execution → G.Transcript := fun ((ρ, r), c) => (G.pub ρ, r, conversation (G.key ρ) (targetOf r) c)

def bobOutput : G.Execution → F2 := fun ((ρ, r), c) => bobBit (G.key ρ) (targetOf r) c

def aliceOutput (v : Block p) : G.Transcript → F2 :=
  fun (W, r, _, s, later) => aliceBit (G.round W) (G.inverse W) v (G.program W v) s later (targetOf r)

section
variable {b : G.BobCoins} {c c' : Addresses p} (same : ∀ ℓ : Fin p.L, ℓ.val ≤ (targetOf b.2).table → c ℓ = c' ℓ)
include same

/-- The addresses after the target are never sent, and make no difference. -/
theorem transcript_congr : G.transcript (b, c) = G.transcript (b, c') := by
  simp only [transcript, conversation, Prod.mk.injEq, true_and, and_true, first_eq_iff]
  exact ⟨fun ℓ sent => same ℓ (by omega), fun ℓ before => congrArg _ (same ℓ before.le)⟩

theorem bobOutput_congr : G.bobOutput (b, c) = G.bobOutput (b, c') := by
  simp only [bobOutput]
  generalize targetOf b.2 = i at same
  rcases i with ⟨ℓ, j⟩ | j
  exacts [congrArg ((G.key _).1 ℓ · j) (same ℓ le_rfl), rfl]

end

/-- The two outputs differ with probability at most `η`. -/
theorem pr_outputs_differ :
    ((unif (G.BobCoins × Block p)).pr fun u => G.bobOutput (G.execute u) ≠ G.aliceOutput u.2 (G.transcript (G.execute u))) ≤
      G.error := by
  rw [error, pr_unif_prod, ex_unif_pair, pr_unif_prod]
  refine Law.ex_mono _ fun ρ => Law.ex_le_const _ fun r => Law.pr_mono _ fun v differ right => differ ?_
  simp only [aliceOutput, transcript, execute, right]
  exact (aliceBit_eq_bobBit (fun ℓ => by rw [state_eq, G.inverse_round]) _).symm

end Generator
end

/-! ## All of this takes polynomial time -/

variable {α : Type} {e : α → Tree} {p : α → Params} {π : Power} {n : α → ℕ} {i : ∀ a, Target (p a)} {k : ∀ a, Key (p a)}
  {c : ∀ a, Addresses (p a)}

@[ptime] theorem ptime_first {L m : α → ℕ} {c : ∀ a, Fin (L a) → Str (m a)} (hL : PTime e L) (hm : PTime e m)
    (hn : PTime e n) (hc : PTime e c) : PTime e fun a => first (n a) (c a) := by unfold first; ptime

namespace PParams
variable (h : PParams e p)
include h

@[ptime] theorem table (hi : PTime e i) : PTime e fun a => (i a).table := by unfold Target.table; ptime

@[ptime] protected theorem keyAfter (hn : PTime e n) (hk : PTime e k) : PTime e fun a => keyAfter (n a) (k a) := by
  unfold keyAfter; ptime

@[ptime] protected theorem conversation (hk : PTime e k) (hi : PTime e i) (hc : PTime e c) :
    PTime e fun a => conversation (k a) (i a) (c a) := by unfold conversation; ptime

@[ptime] protected theorem targetOf {r : ∀ a, TargetCoins (p a)} (hr : PTime e r) : PTime e fun a => targetOf (r a) := by
  simp only [targetOf, default]; ptime

@[ptime] theorem targetCoins (hi : PTime e i) : PTime e fun a => (i a).coins := by unfold Target.coins; ptime

end PParams

@[ptime] theorem ptime_bobBit (hk : PTime e k) (hi : PTime e i) (hc : PTime e c) :
    PTime e fun a => bobBit (k a) (i a) (c a) := by
  unfold bobBit; ptime

namespace PGenerator
variable {G : ∀ a, Generator (p a)} (h : PGenerator e G π) {x : ∀ a, (G a).Execution} {v : ∀ a, Block (p a)}
include h

@[ptime] theorem execute {u : ∀ a, (G a).BobCoins × Block (p a)} (hu : PTime e u) :
    Time e (fun a => (G a).execute (u a)) π := by
  unfold Generator.execute; relative

@[ptime] theorem transcript (hx : PTime e x) : Time e (fun a => (G a).transcript (x a)) π := by
  unfold Generator.transcript; relative

@[ptime] theorem bobOutput (hx : PTime e x) : Time e (fun a => (G a).bobOutput (x a)) π := by
  unfold Generator.bobOutput; relative

@[ptime] protected theorem backward {W : ∀ a, Str (G a).length} {T : ∀ a, Tables (p a)} {ℓ : ∀ a, Fin ((p a).L + 1)}
    (hW : PTime e W) (hT : PTime e T) (hv : PTime e v) (hℓ : PTime e ℓ) :
    Time e (fun a => backward ((G a).inverse (W a)) (T a) (v a) (ℓ a)) π :=
  (Time.finRecurrence (i := fun a => (ℓ a).rev) (fun a j => backward ((G a).inverse (W a)) (T a) (v a) j.rev)
    (fun a j y => (G a).inverse (W a) j.rev.castSucc (unlookup (T a) j.rev y)) (fun a => (p a).positive.1)
    (fun a j => by rw [Fin.rev_succ, Fin.rev_castSucc, backward, Fin.reverseInduction_castSucc]; rfl) (by ptime) (by ptime)
    (by ptime) (by simp only [Fin.rev_zero, backward, Fin.reverseInduction_last]; relative) (by relative)).congr
    fun a => by rw [Fin.rev_rev]

@[ptime] theorem aliceOutput {τ : ∀ a, (G a).Transcript} (hv : PTime e v) (hτ : PTime e τ) :
    Time e (fun a => (G a).aliceOutput (v a) (τ a)) π := by
  -- Alice computes all the states in both directions, and then reads off her bit.
  refine (Time.name
    (fun a ℓ => (state ((G a).round (τ a).1) (constTables (τ a).2.2.2.1) (v a) ℓ,
      backward ((G a).inverse (τ a).1) (τ a).2.2.2.2.1 (whiten (τ a).2.2.2.2.2 ((G a).program (τ a).1 (v a))) ℓ))
    (fun a x => (targetOf (τ a).2.1).elim (fun i => ((p a).op i.1).solve (word (x i.1.castSucc).1) (word (x i.1.succ).2) i.2)
      fun j => (G a).program (τ a).1 (v a) (j.castLE (p a).fits.2) - (x (Fin.last _)).1 (j.castLE (p a).fits.2))
    (by relative) (by relative)).congr fun a => ?_
  simp only [Generator.aliceOutput]
  cases targetOf (τ a).2.1 <;> rfl

end PGenerator
end WhiteBox
