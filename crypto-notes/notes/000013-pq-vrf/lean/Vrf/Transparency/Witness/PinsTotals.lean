import Vrf.Transparency.Main.Totals
import Vrf.Transparency.Main.Hiding
import Vrf.Transparency.Main.Counts
import Vrf.Transparency.Main.Tight
/-! # Pins of the right sides, ranges and counts at ref.py's parameters -/
set_option exponentiation.threshold 600
noncomputable section
namespace Vrf.Transparency.Witness
open Common Fintype Vrf.Nizk Vrf.Vole Vrf.Math Vrf.Core Nets
/-- The named right sides, term by term. -/
theorem bounds_pin (long : Bool) (c t ν D N q n m a q' p : ℕ) (εs s : ℝ) (ε : Bool → Bool → Bool → Fin N → ℝ) (ε' : Bool → Bool → Fin N → ℝ) :
    let F := padded 8 9 106 c t; let k : ℝ := 2 ^ (128 + 8 * long.toNat) / 2 ^ 320
    bound2 long c t ν D N q n ε = 2 * (N + 1) * ((D + 2) * zkErr F (25 * ν + 608) (q + n * (2 * c + 50 * ν + 91968)) n) + 4 * N * k +
      ∑ b, ∑ two, ∑ test, ∑ j, ε b two test j ∧
    bound3Few c t ν D q n m q' p εs = (D + 3) * extErr F (39 * ν + 1110) q 0 p + (q' + n) * m ^ 2 * εs ∧
    bound3Known c t ν D q n q' p εs = (D + 3) * extErr F (39 * ν + 1110) q 0 (p + 2 * (q' + n)) + (q' + n) * εs ∧
    bound4 long c t ν D N q n a q' ε' s = 2 * ((D + 3) * zkErr F (39 * ν + 1110) (q + n * (2 * c + 78 * ν + 92972)) n) + 2 * N * k +
      ∑ b, ∑ test, ∑ j, ε' b test j + s + 2 * (a * N) * (q' + a * N) / 2 ^ 320 ∧
    idealValue p m = 2.01 * p / 2 ^ 128 + m ^ 2 / 2 ^ 318 := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The ranges of the figures are met at their ends. -/
theorem ranges (long : Bool) :
    bound2 long (2 ^ 20) 2 20 3 12 (2 ^ 116) (2 ^ 40) (fun _ _ test _ => idealValue (2 ^ 116 + if test then
      8 * (2 ^ 116 + 2 ^ 40 * (2 * 2 ^ 20 + 50 * 20 + 91968)) else 0) (2 ^ 118)) ≤ 0.51 ∧
    bound3Few (2 ^ 20) 2 20 1 (2 ^ 121) 12 4 (2 ^ 121) (2 ^ 40) (1 / 2 ^ 128) ≤ 1 / 2 ∧
    bound3Known (2 ^ 20) 2 20 1 (2 ^ 104) 12 (2 ^ 104) (2 ^ 40) (1 / 2 ^ 128) ≤ 0.6 := by
  refine ⟨((theorem2Figure long 20 (2 ^ 116) (2 ^ 116) (2 ^ 118) le_rfl le_rfl).1 _ (fun _ _ _ _ => le_rfl) (by norm_num)).trans (by norm_num),
    ((theorem3Figure _ _ 20 _ _ _ _ _ le_rfl (by positivity) le_rfl).1 (2 ^ 122) (by norm_num) (by norm_num)).trans (by norm_num),
    ((theorem3Figure _ _ 20 _ _ _ _ _ le_rfl (by positivity) le_rfl).2.1 (2 ^ 106) (by norm_num) le_rfl).trans (by norm_num)⟩
/-- The values for an ideal `P` that the totals of Theorems 2 and 4 take: up to `2^126` pairs, and up to `2^90`. -/
theorem values {B K : Type} [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K] (inn out : K →+ B) (p m : ℕ) (ε : ℝ)
    (h : Ideal.Below inn out p m 0 ε) (s : Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out) (hp : p ≤ 2 ^ 128) :
    (m ≤ 2 ^ 126 → ε ≤ idealValue p m) ∧ (m ≤ 2 ^ 90 → ε ≤ 1.001 * p / 2 ^ 128 + m ^ 2 / 2 ^ 318) :=
  ⟨idealValue_holds _ _ _ _ _ _ _ h s hp, fun hm => (h.2 s hp).1 hm (Nat.zero_le _)⟩
/-- Theorem 2 for Ascon holds for any cut into shards, and its distinguishers make the calls and guesses that the total counts. -/
theorem total_two (X S : Type) [Fintype S] [Nonempty S] (long : Bool) (N : ℕ) [NeZero N] (c ν D q n : ℕ) (o e)
    (cut : List (F320 × F320) → List (List (F320 × F320))) :
    let J := (asconRotation (padded 8 9 106 c 2).G.K S long).jobs (ν := ν) o D
    let L := Alternating.labelling (S := S) (E (long := long))
    let Γ := directory (padded 8 9 106 c 2) e J
    let W := Alternating.world (X := X) (S := S) (F := F320) (directoryLaw _ e J)
    ∀ A : Attacker _ X F320 F320 _ _ _ _ N, (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (run cut b A).Fits q n) →
    let R b two (j : Fin N) := (fun r => r.1 ∧ (two → r.2 = some j)) <$> run cut b A
    |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
      bound2 long c 2 ν D N q n (fun b two test j => |weakPrf W (fun k => E (long := long) k)
        (Alternating.reduction j (L.teller Γ id Says.pubs two test j (R b two j)))|) ∧
    ∀ b two (j : Fin N) (σ : Type) h (s : σ), ∀ r ∈ (lawWith h (L.trial Γ two j (R b two j)) s).support,
      r.1.2.2.length ≤ 2 * (q + n * (2 * c + 50 * ν + 91968)) := by
  intro J L Γ W A hc hf R
  refine ⟨theorem2Ascon X S long N c 2 ν D q n o e cut A two_pos hc hf, fun b two j σ h s r hr => ?_⟩
  obtain ⟨-, -, law, -⟩ := serves _ _ _ _ _ _ _ _ e _ J _ (paddedSized c 2).1 (asconRounds _ S long ν 0 D o num).1
  have := (counts _ _ _ _ _ _ _ _ _ _ _ _ N L _ Γ id Says.pubs two true j _ _ _ _ q n (R b two j) law
    ⟨Law.calls_map.2 (hf b).1, Law.calls_map.2 (hf b).2⟩).2.2.2 σ h s r hr
  rw [(paddedSized c 2).2.2, show (padded 8 9 106 c 2).z.counters = c from rfl, show (padded 8 9 106 c 2).t = 2 from rfl,
    show max (90752 + 2 * (25 * ν + 608) + 2 * c) (90752 + 2 * (25 * ν + 608)) = 2 * c + 50 * ν + 91968 by omega] at this
  exact this
/-- Theorem 2 for AES in numbers: 12 generations, lookups of 3 labels, `2^40` proofs and `2^20` counters. -/
theorem total_aes (X S : Type) [Fintype S] [Nonempty S] (P : Block.Padding X Block) (H : Env S fun _ => Block) (ν q : ℕ) (o e)
    (cut : List (Block × Block) → List (List (Block × Block))) :
    let J := (aesRotate (padded 14 10 109 (2 ^ 20) 2).G.K S P).jobs (ν := ν) o 3
    let L := Block.labelling (S := S) aesPerm P
    let Γ := directory (padded 14 10 109 (2 ^ 20) 2) e J
    let W := Block.world H P (directoryLaw _ e J)
    ∀ A : Attacker _ X Block Block _ _ _ _ 12, ν ≤ 20 → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (run cut b A).Fits q (2 ^ 40)) →
    |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
      260 * q / 2 ^ 128 + 1.07 / 2 ^ 59 + 520 * (q + 2 ^ 62) ^ 2 / 2 ^ 256 +
      ∑ b, ∑ two, ∑ test, ∑ j : Fin 12, |prp W (fun k x => pure (aesPerm k x))
        (Block.reduction P (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> run cut b A)))| := by
  intro J L Γ W A hν hc hf
  refine (theorem2Aes X S P H 12 _ 2 ν 3 q _ o e cut A two_pos hc hf).trans (add_le_add ?_ le_rfl)
  have h := (givingUp (2 ^ 20) 2 0 le_rfl).2.2.1
  have k : ((2 ^ 40 : ℕ).choose (2 + 1) : ℝ) ≤ (2 ^ 40) ^ 3 := by exact_mod_cast Nat.choose_le_pow _ _
  have v : (ν : ℝ) ≤ 20 := by exact_mod_cast hν
  have s : (q + 2 ^ 40 * (2 * 2 ^ 20 + 82 * ν + 92048) + 2 * 2 ^ 40 * (90752 + 2 * (41 * ν + 648)) : ℝ) ^ 2 ≤ (q + 2 ^ 62) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  simp only [zkErr, (paddedSized _ _).2.2, show (padded 14 10 109 (2 ^ 20) 2).t = 2 from rfl]
  generalize ((2 ^ 40 : ℕ).choose (2 + 1) : ℝ) = x at *
  generalize (padded 14 10 109 (2 ^ 20) 2).faker.stuck = y at *
  have : (4 * 12 / (2 ^ 128 - 1) : ℝ) ≤ 1 / 2 ^ 120 := by norm_num
  push_cast; linarith
theorem ext_le (dm g cap c t r q p : ℕ) (hr : r ≤ 2000) (h : q + 2 ^ 17 * p ≤ 2 ^ 120) :
    ((3 : ℕ) + 2) * extErr (padded dm g cap c t) r q 0 p ≤ (q + 2 ^ 17 * p) / 2 ^ 124 := by
  have a : (r : ℝ) ≤ 2000 := by exact_mod_cast hr
  have b : (q + 2 ^ 17 * p : ℝ) ≤ 2 ^ 120 := by exact_mod_cast h
  have := q.cast_nonneg (α := ℝ); have := p.cast_nonneg (α := ℝ); have := r.cast_nonneg (α := ℝ)
  simp only [extErr, (paddedSized _ _).2.2]; push_cast
  have d : (q + (0 + p) * (90752 + 2 * r) : ℝ) ≤ q + 2 ^ 17 * p := by nlinarith
  have e := (pow_le_pow_left₀ (by positivity) d 2).trans ((sq _).trans_le (mul_le_mul_of_nonneg_left b (by positivity)))
  linarith
/-- The audits in numbers, beside any oracles: with lookups of 3 labels the error is at most `(q + 2^17 p)/2^124` beside the finder. -/
theorem total_audit (G X S Pk D N : Type) [Fintype S] [Nonempty S] (R : G → Type) (H : Env G R) (c t ν q p : ℕ) (o)
    (hν : ν ≤ 20) (h : q + 2 ^ 17 * p ≤ 2 ^ 120) :
    (∀ long e pub (T : Merkle.Tree Pk F320 D N),
      let J := (asconRotation (padded 8 9 106 c t).G.K S long).jobs (ν := ν) o 3
      let L := Alternating.labelling (S := S) (E (long := long)); let W := rom H (directoryLaw _ e J)
      ∀ B, T.Apart → Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B → Agreement.Run.forks L pub T (directory _ e J) W B ≤
        (q + 2 ^ 17 * p) / 2 ^ 124 + W.Pr ((·.isSome) <$> Agreement.Run.finder L pub T (directory _ e J) B)) ∧
    ∀ (P : Block.Padding X Block) e pub (T : Merkle.Tree Pk Block D N),
      let J := (aesRotate (padded 14 10 109 c t).G.K S P).jobs (ν := ν) o 3
      let L := Block.labelling (S := S) aesPerm P; let W := rom H (directoryLaw _ e J)
      ∀ B, T.Apart → Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B → Agreement.Run.forks L pub T (directory _ e J) W B ≤
        (q + 2 ^ 17 * p) / 2 ^ 124 + W.Pr ((·.isSome) <$> Agreement.Run.finder L pub T (directory _ e J) B) :=
  ⟨fun long e pub T B a b d => ((auditAscon G S Pk D N R H long c t ν 3 q p o e pub T).2 B a b d).trans
      (add_le_add (ext_le _ _ _ _ _ _ _ _ (by omega) h) le_rfl),
    fun P e pub T B a b d => ((auditAes G X S Pk D N R H P c t ν 3 q p o e pub T).2 B a b d).trans
      (add_le_add (ext_le _ _ _ _ _ _ _ _ (by omega) h) le_rfl)⟩
/-- With the `2^32` counters of the crate's prover, the constant on bytes is about `2^-50`. -/
theorem crate_counters (cap q : ℕ) (hc : 137 ≤ cap) : let b := Bytes.hiding2 cap (2 ^ 32) 2 3 12 q (2 ^ 40)
    52 * q / 2 ^ 128 + 1 / 2 ^ 51 ≤ b ∧ b ≤ 52 * q / 2 ^ 128 + 1 / 2 ^ 50 + 26 * (q + 2 ^ 73) ^ 2 / 2 ^ 256 := by
  have h := Bytes.givesUp cap (2 ^ 32) hc (by norm_num) le_rfl
  have h₀ : 0 ≤ ((Bytes.lookup (cap := cap) false 0 true).faker (2 ^ 32)).stuck := ENNReal.toReal_nonneg
  have k : ((2 ^ 40 : ℕ).choose (2 + 1) : ℝ) ≤ (2 ^ 40) ^ 3 := by exact_mod_cast Nat.choose_le_pow _ _
  have k₀ : (0 : ℝ) ≤ (2 ^ 40 : ℕ).choose (2 + 1) := Nat.cast_nonneg _
  simp only [Bytes.hiding2, Bytes.most]
  generalize ((2 ^ 40 : ℕ).choose (2 + 1) : ℝ) = x at *
  generalize ((Bytes.lookup (cap := cap) false 0 true).faker (2 ^ 32)).stuck = s at *
  have := q.cast_nonneg (α := ℝ)
  push_cast; constructor <;> nlinarith [sq_nonneg (q : ℝ)]
end Vrf.Transparency.Witness
