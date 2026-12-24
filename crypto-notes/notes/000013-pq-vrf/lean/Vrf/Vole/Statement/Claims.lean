import Vrf.Vole.Statement.Cipher
import Vrf.Qrom.Statement.Counted
/-! # What is claimed of the hashed forms against classical queries

N counts all calls: the adversary's q, and those of the honest routines. M is at most the number of salts, of digests and, where
said, of commitments. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Fintype

section Terms
variable (S : Shape) (R : Rel S.K S.Wit S.Pad) (z : Sizes)
/-- A bound on the calls of the verifier and of the simulator, and one for the prover. -/
def nv : ℕ := 4 * ∑ i, 2 ^ (S.n i + 1) + 2 * card S.E + 2 * R.more + 16
def np : ℕ := nv S R + 2 * z.counters
/-- The largest share of lucky challenges in a round, where a first message fixes at most n points. -/
def roundErr (n ε : ℝ) : ℝ := max (max (n ^ 3 / 6 / card S.K ^ S.ln) ε)
  (max (1 / card S.K) (max 2 (S.dm + 1) / card S.Chal * (z.num / z.den)))
end Terms
def Coins.once {Key Sent : Type} : Coins Key Sent → Prop | .fresh => False | _ => True
def Coins.Unkeyed {Key Sent : Type} : Coins Key Sent → Prop | .keyed .. => False | _ => True
/-- The salt names the statement: a hashed salt has at least M values. -/
def Salting.Room {St Sent Salt : Type} [Fintype Salt] (sa : Salting St Sent Salt) (M : ℝ) : Prop :=
  match sa with | .hashed => M ≤ card Salt | .direct _ => True | .bare _ => False
/-- Proofs do not meet. With derived coins the salt names the statement. With fresh coins two proofs that share the sent part
have hidden points with L values each. -/
def Apart {St Key Sent Salt : Type} [Fintype Sent] [Fintype Salt] (sa : Salting St Sent Salt) (co : Coins Key Sent) (L M : ℝ) : Prop :=
  match co, sa with
  | .fresh, .bare _ => M ≤ card Sent * L
  | .fresh, _ => sa.Room M ∧ M ≤ card Sent * L
  | _, _ => sa.Room M
/-- The chance that more than t of n fresh proofs share the sent part of their salts. -/
def shared {Key Sent : Type} [Fintype Sent] (co : Coins Key Sent) (n t : ℕ) : ℝ :=
  match co with | .fresh => n.choose (t + 1) / card Sent ^ t | _ => 0

/-- The choices that both forms share. -/
structure Form where
  (G : Gadget) (Tail Pad Com : Type) (dm ln : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (t : ℕ)
  [finT : Fintype Tail] [finP : Fintype Pad] [finC : Fintype Com] [zero : Inhabited Com]
attribute [instance] Form.finT Form.finP Form.finC Form.zero
/-- The slim proof with digests. -/
structure LeanForm extends Form where
  (Head : Type) [finH : Fintype Head] (R : Rel G.K (Head ⊕ Tail) Pad) (sa : Salting R.St z.Sent z.Salt)
attribute [instance] LeanForm.finH
/-- The proof on one tree with digests. -/
structure Whole extends Form where
  (Seed P : Type) [finS : Fintype Seed] [zeroS : Inhabited Seed] (R : Rel G.K (Empty ⊕ Tail) Pad)
  (sa : Salting R.St z.Sent z.Salt)
  (tree : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ) (formed : Tr.Formed tree)
attribute [instance] Whole.finS Whole.zeroS
variable {St W K : Type}
abbrev LeanForm.S (F : LeanForm) : Shape := F.G.lean F.Head F.Tail F.Pad F.Com F.dm F.ln
abbrev LeanForm.X (F : LeanForm) := leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z
abbrev LeanForm.ops (F : LeanForm) := leanOps F.G F.z (digests (S := F.S) F.R _) F.sa F.co
abbrev LeanForm.faker (F : LeanForm) := leanFaker F.G F.z (digests (S := F.S) F.R _) id rfl F.sa F.co
def LeanForm.system (F : LeanForm) (U : Outer (S := F.S) F.R St W K) := F.ops.system F.faker U F.co.once F.t
abbrev Whole.S (F : Whole) : Shape := F.G.whole F.Tail F.Pad F.Seed F.Com F.dm F.ln
abbrev Whole.X (F : Whole) := wholeSpace F.G F.Tail F.Pad F.Seed F.Com F.dm F.ln F.z F.P
abbrev Whole.ops (F : Whole) := wholeOps F.G F.z F.tree F.cap (digests (S := F.S) F.R _) F.sa F.co
abbrev Whole.faker (F : Whole) := wholeFaker F.G F.z F.tree F.cap (digests (S := F.S) F.R _) id rfl F.sa F.co
def Whole.system (F : Whole) (U : Outer (S := F.S) F.R St W K) := F.ops.system F.faker U F.co.once F.t

/-- Counts of calls and guesses. -/
def LeanLawful : Prop := ∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  (F.system U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)
def WholeLawful : Prop := ∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K),
  (F.system U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R) (nv F.S F.R)

/-- **Theorem 1.** Extraction on one tree, beside n simulated proofs and for m checks. -/
def WholeExtracts : Prop := ∀ (F : Whole) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M
/-- The same for the slim proof with long commitments. -/
def LeanExtracts : Prop := ∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε),
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → F.R.Boolean → U.Reads D → U.Carries →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ card F.Com →
  (F.system U).Extracts Pt.law fun q n m =>
    let N : ℝ := q + (n + m) * nv F.S F.R; N * roundErr F.S F.z (card F.G.Chal) ε + 7 * N ^ 2 / M
/-- The condition of Lemma 2 on x, for a tree of L leaves and commitments with C values. -/
def Margin (L C x : ℝ) : Prop := let μ := L * 2 ^ 127 / C
  μ < x ∧ Real.exp (-μ) * (Real.exp 1 * μ / x) ^ x ≤ 2 ^ (-268 : ℝ) / (2 * L)
/-- **Theorem 2.** Soundness of the slim proof with short commitments. -/
def LeanSound : Prop := ∀ (F : LeanForm) (St W K : Type) (U : Outer (S := F.S) F.R St W K) (ε M : ℝ) (D : F.R.Doom ε)
  (x : Fin F.G.τ → ℕ), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → U.Dooms D → U.Carries →
  card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) → (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  0 < M → (F.z.binds ∨ F.sa.Room M) → M ≤ card F.z.D → M ≤ 2 ^ 256 →
  (F.system U).SimSound Pt.law fun q n m => let N : ℝ := q + (n + m) * nv F.S F.R
    N * (roundErr F.S F.z (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) ε + 1.02 / 2 ^ 134) + 7 * N ^ 2 / M

/-- **Theorem 3.** The slim proof shows only its further messages, up to a right guess at the offset. -/
def LeanHides : Prop := ∀ (F : LeanForm) (M : ℝ), F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (2 ^ card F.Head) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.system (Outer.leak (S := F.S) F.R).hiding).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv F.S F.R; shared F.co n F.t + n * F.faker.stuck + 4 * N ^ 2 / M
/-- On one tree the guesses are at the whole string, and the hidden nodes add t q over the number of seeds. -/
def WholeHides : Prop := ∀ (F : Whole) (M : ℝ), F.G.Exact → F.R.Graded (F.dm + 1) → F.co.Unkeyed → 0 < F.t →
  0 < M → Apart F.sa F.co (min (2 ^ card F.Tail) (card F.Seed)) M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.system (Outer.leak (S := F.S) F.R).hiding).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv F.S F.R; F.t * q / card F.Seed + shared F.co n F.t + n * F.faker.stuck + 4 * N ^ 2 / M
/-- The same with derived coins and a short hashed salt, which up to t statements share. Their nodes and labels may meet. -/
def WholeHidesShort : Prop := ∀ (F : Whole) (M : ℝ) (r), F.G.Exact → F.R.Graded (F.dm + 1) → F.co = .derived r → F.sa = .hashed →
  F.z.binds → 0 < F.t → 0 < M → M ≤ card F.z.D → M ≤ card F.Com ^ F.G.τ →
  (F.system (Outer.leak (S := F.S) F.R).hiding).Hides Pt.law fun q n =>
    let N : ℝ := q + 2 * n * nv F.S F.R
    3 * F.t * N / min (2 ^ card F.Tail) (card F.Seed : ℝ) + (q + n).choose (F.t + 1) / card F.z.Salt ^ F.t + n * F.faker.stuck + 4 * N ^ 2 / M
end Vrf.Vole
