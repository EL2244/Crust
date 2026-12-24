import Vrf.Transparency.Quantum.Statement.Hashed
import Vrf.Vole.Statement.Complete
/-! # Hashed trees: completeness, premises and numbers -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Nets Alternating

/-- On the listed shapes an honest proof fails only if no counter passes: at one of `q + 1` transcripts after `q` classical queries,
and with digests at one of all digests, for every program and so for each quantum one. -/
def HashedComplete : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y) (e : C.Exact (F.dm + 1))
    (rel : S → Key × Key → Prop) (J : I → Job C rel) (G : Type) (RG : G → Type) (E : Env G RG), Covered F →
  (∀ i, Finite (J i).A.St ∧ Nonempty ((J i).live F).St) → Nonempty (S × Key × Key) →
  let listed (x : S × Key × Key) := ∃ i, ∃ t : ((J i).live F).St, (J i).claim t.1 = x.1
  (∀ B, Leaves listed B → (directory F e J).incomplete (Core.beside E (.random (directoryLaw F e J))) B ≤
    card I * (card F.z.D * F.faker.stuck)) ∧
  ∀ w B q, Leaves listed B → Law.Calls Sum.isRight B q →
    (running F e J w).incomplete (Core.beside E (.random (runningLaw F e J w))) B ≤ card I * ((q + 1) * F.faker.stuck)
/-- From `2^22` counters on, the first bound is below `2^-380` a shape. -/
def AllDigests : Prop := ∀ c t, 2 ^ 22 ≤ c → ∀ F ∈ [covering (padded 8 9 106 c t) 256, covering (padded 14 10 109 c t) 256],
  card F.z.D * F.faker.stuck ≤ 1 / 2 ^ 380
/-- The jobs of the three directories have finitely many statements. -/
def JobsFinite : Prop := ∀ (K S X : Type) [Field K] [Algebra F2 K] [Fintype S] [Nonempty S] long (P : Block.Padding X Block) (ν ν' D : ℕ) o o',
  (∀ i, Finite ((asconRotation K S long).jobs (ν := ν) o D i).A.St) ∧ (∀ i, Finite ((aesRotate K S P).jobs (ν := ν) o D i).A.St) ∧
  ∀ i, Finite (anchoredJobs K S long (ν := ν) (ν' := ν') o o' D i).A.St
/-- Such jobs have running transcripts, in strings that are long enough. -/
def Written : Prop := ∀ (F : Whole) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y) (rel : S → Key × Key → Prop)
  (J : I → Job C rel), (∀ i, Finite (J i).A.St) →
  ∃ b₀, ∀ b ≥ b₀, Nonempty ((i : I) → Writes (covering F b) (((J i).live (covering F b)).lists C))
/-- Hiding at `2^40` proofs and up to 1,812 rounds. Theorem 2 with lookups of three labels counts it ten times: twice for each of
five shapes. The term for salts is met at no work, and ten copies of it pass 1 at `2^62` proofs. -/
def HideFigures : Prop := (∀ (stuck W n : ℝ) (r : ℕ), 0 ≤ W → W ≤ 2 ^ 120 → 0 ≤ n → n ≤ 2 ^ 40 → stuck ≤ 1 / 2 ^ 160 → r ≤ 1812 →
    hideErr stuck W n ≤ √(W / 2 ^ 128) + 1 / 2 ^ 46 ∧ chained (r + 3) (2 ^ 256) W n ≤ 1 / 2 ^ 35 ∧
    (W ≤ 2 ^ 119 → 10 * (hideErr stuck W n + chained (r + 3) (2 ^ 256) W n) ≤ 1 / 2)) ∧
  1 / 2 < 10 * hideErr 0 (2 ^ 120) 0 ∧ 1 / 2 ^ 47 ≤ hideErr 0 0 (2 ^ 40) ∧ 1 ≤ 10 * hideErr 0 0 (2 ^ 62)
/-- Soundness stays below 1/2 up to these works: with digests for five shapes of Ascon (1,058 rounds) and AES (1,386) and six of the
anchored directory (1,812), and on a running transcript. One more bit passes 1/2. -/
def SoundFigures : Prop := let b (W : ℝ) (r : ℕ) := W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4)
  (∀ W, 0 ≤ W → (W ≤ 2 ^ 116 → 5 * b W 1058 ≤ 1 / 2) ∧ (W ≤ 2 ^ 115 → 5 * b W 1386 ≤ 1 / 2 ∧ 6 * b W 1812 ≤ 1 / 2) ∧
    (W ≤ 2 ^ 123 → 5 * (3 * W / 2 ^ 128) ≤ 1 / 2) ∧ (W ≤ 2 ^ 122 → 6 * (3 * W / 2 ^ 128) ≤ 1 / 2)) ∧
  1 / 2 < 5 * b (2 ^ 117) 1058 ∧ 1 / 2 < 5 * b (2 ^ 116) 1386 ∧ 1 / 2 < 6 * b (2 ^ 116) 1812 ∧
  1 / 2 < 5 * (3 * 2 ^ 124 / 2 ^ 128 : ℝ) ∧ 1 / 2 < 6 * (3 * 2 ^ 123 / 2 ^ 128 : ℝ)
end Vrf.Transparency.Post
