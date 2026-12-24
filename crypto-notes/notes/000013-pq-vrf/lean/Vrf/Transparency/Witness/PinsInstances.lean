import Vrf.Transparency.Main.Totals
import Vrf.Transparency.Main.Hiding
import Vrf.Transparency.Main.Planted
import Vrf.Transparency.Main.Tight
import Vrf.Transparency.Main.Ideal
import Vrf.Transparency.Main.IdealCipher
/-! # Pins: the theorems at the directory's own proof system, beside oracles -/
set_option exponentiation.threshold 600
noncomputable section
namespace Vrf.Transparency.Witness
open Common Fintype Vrf.Nizk Vrf.Vole Vrf.Math Vrf.Core Nets
/-- Theorem 2 with planted labels, for the Ascon directory at ref.py's parameters. -/
theorem planted_ascon (X S : Type) [Fintype S] [Nonempty S] (long : Bool) (N : ℕ) [NeZero N] (c ν D q n h m : ℕ) (o e)
    (cut : List (F320 × F320) → List (List (F320 × F320))) :
    let J := (asconRotation (padded 8 9 106 c 2).G.K S long).jobs (ν := ν) o D
    let L := Alternating.labelling (S := S) (E (long := long))
    let Γ := directory (padded 8 9 106 c 2) e J
    let W := Alternating.sown (X := X) (S := S) (F := F320) (directoryLaw _ e J)
    ∀ A : Intruder _ X F320 F320 _ _ _ _ N, let game (b : Bool) := run cut b (A.gated True)
    (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (game b).Fits q n ∧ Law.Calls (· matches .pass (.inl (.inl _))) (game b) h ∧
      Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) (game b) m) →
    |W.Pr (L.real Γ (Prod.fst <$> game false)) - W.Pr (L.real Γ (Prod.fst <$> game true))| ≤
      bound2 long c 2 ν D N q n (fun b two test j => |planted W (E (long := long)) (Alternating.planter j m
        (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> game b)))|) +
      8 * N * ((h + 2 * N) / card S + m ^ 2 / 2 ^ 320) := by
  intro J L Γ W A game hc hf
  have r := (asconRounds (padded 8 9 106 c 2).G.K S long ν 0 D o num).1
  obtain ⟨once, sec, law, -⟩ := serves _ _ _ _ _ _ _ _ e _ J _ (paddedSized c 2).1 r
  have := (planting_alternating X _ _ S F320 _ _ _ N (E (long := long)) Γ id cut _ _ _ _ _ _ q n h m A once law
    (conceals _ _ _ _ _ _ _ _ e _ J _ (paddedSized c 2).1 r (string_long long) two_pos) (fun w => congrFun sec w) hc fun b =>
      ⟨(hf b).1, by convert (hf b).2.1 using 2 with x; rcases x with ((_ | _) | _) | _ | _ | _ | _ <;> rfl,
        by convert (hf b).2.2 using 2 with x; rcases x with ((_ | _) | _) | _ | _ | _ | _ <;> rfl⟩).1
  rw [(paddedSized c 2).2.2, show (padded 8 9 106 c 2).z.counters = c from rfl,
    show max (90752 + 2 * (25 * ν + 608) + 2 * c) (90752 + 2 * (25 * ν + 608)) = 2 * c + 50 * ν + 91968 by omega,
    key_share, card_option, card_fin, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_assoc (D : ℝ), one_add_one_eq_two, F320.card] at this
  refine this.trans_eq ?_
  simp only [bound2, hiding2]; push_cast; ring
/-- The bounds for ideal primitives hold beside a random oracle. -/
theorem ideal_oracles {X K S F : Type} [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S] (inn out : K →+ F)
    (ν : ℕ → PMF Bool) (W : Env ℕ fun _ => Bool) (j q m : ℕ) :
    (∀ D : Prog _ (Two (fun _ : Bool × F => F) (Tell.Reply (Hashes (Alternating.KeyHash S F) X F fun _ : ℕ => Bool) F (Alternating.Pub S F))) Prop,
      Law.Calls Sum.isLeft D q → Law.Calls (fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false) D m →
      Ideal.Below inn out q (m + 1) 0
        |Ideal.ideally fun P => (Alternating.labelling (Ideal.keyed inn out P)).fresh (Alternating.world ν) j (Ideal.fixing P D)|) ∧
    (∀ (D : Prog _ (Two (fun _ : Bool × F => F) (Tell.Reply (Hashes (Alternating.KeyHash S F) (X ⊕ F) F fun _ : ℕ => Bool) F (Alternating.Pub S F))) Prop) d,
      Law.Calls Sum.isLeft D q → Law.Calls (fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false) D m →
      Law.Calls (· matches .inr (.pass (.inl (.inr (.inr _))))) D d → Ideal.Below inn out q (2 * m + 1) d
        |Ideal.ideally fun P => planted (Alternating.sown ν) (Ideal.keyed inn out P) (Alternating.planter j m (Ideal.fixing P D))|) ∧
    (∀ D, Law.Calls Sum.isLeft D q → |Block.ideally fun E : K → Equiv.Perm F => prp W (fun k x => pure (E k x)) (Block.fixing E D)| ≤ q / card K) ∧
    (∀ (p : Block.Padding X F) D, Law.Calls Sum.isLeft D q → q + 3 < card F → Block.ideally (fun E : K → Equiv.Perm F => W.Pr ((fun r : Block.Pub S F × K × K =>
      r.2.1 ≠ r.2.2 ∧ (Block.labelling E p).opens r.1 r.2.1 ∧ (Block.labelling E p).opens r.1 r.2.2) <$> Block.fixing E D)) ≤
        2 * (q + 2).choose 2 / (card F - (q + 3)) ^ 2) ∧
    ∀ D, Ideal.Sized 136 inn out → Law.Calls Sum.isLeft D q → q ≤ 2 ^ 128 → Ideal.ideally (fun P => W.Pr ((fun r : F × K × K =>
      r.2.1 ≠ r.2.2 ∧ Ideal.keyed inn out P r.2.1 r.1 = Ideal.keyed inn out P r.2.2 r.1) <$> Ideal.fixing P D)) ≤ (q + 2) ^ 2 / 2 ^ 312 := by
  refine ⟨fun D a b => (tight_generation X K S F Unit Unit _ Unit _ inn out ν j q m).1 D a ?_,
    fun D d a b c => (tight_planted_generation X K S F _ _ inn out ν j q 0 m d D a ?_ ?_).1, fun D a => cipher_prp _ _ _ _ W D q a,
    fun p D a b => (cipher_binding _ _ _ _ _ _ p W D q a b).1,
    fun D s a b => ((ideal_binding _ _ _ _ inn out W D q s.inj a (by rw [s.block]; omega)).2 (by omega)).2 s⟩
  · convert b using 2 with x; rcases x with _ | ((_ | _) | _) | _ | _ <;> rfl
  · convert b using 2 with x; rcases x with _ | ((_ | _) | _) | _ | _ <;> rfl
  · convert c using 2 with x; rcases x with _ | ((_ | _ | _) | _) | _ | _ <;> rfl
open Anchored in
/-- Theorem 3 for Ascon in numbers, beside a random oracle. -/
theorem total_three (X S C Sd A N : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (W₀ : Env ℕ fun _ => Bool) (long : Bool)
    (c t ν n q q' p M : ℕ) (o e) (H : Hash X S F320 C Sd) (T : Merkle.Tree (Pk S F320) F320 F320 N) :
    let J := anchoredJobs (padded 8 9 106 c t).G.K S long (ν := ν) (ν' := ν) o o 1
    let Γ := directory (padded 8 9 106 c t) e J
    let W := rom (Core.beside W₀ (.random fun _ => unif _)) (directoryLaw _ e J)
    ∀ B : Nizk.World (Others _ S F320 C A Sd) _ (Rooted X _ S F320 _ C A _ N n), T.Apart → (cipher long).Sums (2 ^ 40) (1 / 2 ^ 128) →
    (cipher long).Few 4 → Law.Calls Sum.isRight B q → Law.Calls (· matches .inl (.inr _)) B q' → Leaves (·.proofs.length ≤ p) B →
    ν ≤ 20 → max q q' + 2 ^ 17 * p + n ≤ M → M ≤ 2 ^ 123 →
    Rooted.forks (cipher long) H T Γ W B (2 ^ 40) ≤ M / 2 ^ 123 + W.Pr ((·.isSome) <$> Rooted.finder (cipher long) H T Γ B) := by
  intro J Γ W B a s f b b' d v h h'
  refine (theorem3Ascon X S C Sd A _ N _ W₀ long c t ν ν 1 n _ 4 q q' p _ o o e H T B a (by positivity) s f b
    (by convert b' using 2 with x; rcases x with (_ | _) | _ <;> rfl) d).trans (add_le_add ?_ le_rfl)
  rw [max_self]; exact (theorem3Figure c t ν q n q' p _ v (by positivity) le_rfl).1 M h h'
open Anchored in
/-- Theorem 4 for Ascon holds for any cut into shards, in both forms. -/
theorem total_hidden (X S C Sd : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (long : Bool) (N : ℕ) [NeZero N]
    (c ν D q n m a q' first : ℕ) (o e dig le cutA cut) (hidden : X → Prop) :
    let J := anchoredJobs (padded 8 9 106 c 2).G.K S long (ν := ν) (ν' := ν) o o D
    let Γ := directory (padded 8 9 106 c 2) e J
    let L := Anchored.labelling (cipher long).E
    let W := Anchored.world (directoryLaw _ e J)
    ∀ A : Anchored.Attacker X _ S F320 _ C _ Sd _ N, let T b := Anchored.run (cipher long) dig le cutA cut first hidden b A
    (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, Front.Fits (sealed (cipher long) (T b)) q n) →
    (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (T b) m) → A.Fits a q' →
    let bound := bound4 long c 2 (max ν ν) D N q n a q' fun b test j => |weakPrf W (fun k => E (long := long) k)
      (Anchored.reduction (L.teller Γ id Anchored.Says.pubs false test j (sealed (cipher long) (T b))))|
    let gap := |W.Pr (L.real Γ (sealed (cipher long) (T false))) - W.Pr (L.real Γ (sealed (cipher long) (T true)))|
    gap ≤ bound (∑ b, ∑ i ∈ Finset.range m, |weakPrf W (fun k => E (long := long) k) (sealer (cipher long) Γ i (T b))|) ∧
    gap ≤ bound (∑ b, |manyWeak W (fun k => E (long := long) k) (sealerAll (cipher long) Γ m (T b))|) := by
  intro J Γ L W A T h₁ h₂ h₃ h₄ h₅
  exact ⟨theorem4Ascon X S C Sd long N c 2 ν ν D q n m a q' first o o e dig le cutA cut hidden A two_pos h₁ h₂ h₃
      (fun b => by convert h₄ b using 2 with x; rcases x with _ | ⟨_, _ | _, _ | _, _⟩ <;> rfl) h₅,
    theorem4ManyAscon X S C Sd long N c 2 ν ν D q n m a q' first o o e dig le cutA cut hidden A two_pos h₁ h₂ h₃
      (fun b => by convert h₄ b using 2 with x; rcases x with _ | ⟨_, _ | _, _ | _, _⟩ <;> rfl) h₅⟩
end Vrf.Transparency.Witness
