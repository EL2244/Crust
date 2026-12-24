import VrfRefine.AsconVrf.Main
import VrfRefine.AsconVrf.Witness
import Vrf.Symmetric.Sets.Witness.Prove
/-! # Many users and all sets: the premise is met, and the bound in numbers -/
noncomputable section
namespace VrfRefine.AsconVrf.Witness
open Aeneas Aeneas.Std ascon_vrf Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common.Law (Calls)

/-- For all shared tables, one module of outside calls computes the tables of the three sets. The fast set reads the longest challenge. -/
theorem shared_met (H : Shared) : ∃ X, ∀ s, Nonempty (@Computes X s (narrow s H)) :=
  (computes_met .fast (narrow .fast H)).imp fun X h s => h.map fun i => by
    cases s
    · exact { i with delta := fun h c => Aeneas.Std.WP.spec_mono (i.delta h c) fun _ e => funext fun j => congrFun e ⟨j, j.2.trans_le (by decide)⟩ }
    · exact i
    · exact { i with delta := fun h c => Aeneas.Std.WP.spec_mono (i.delta h c) fun _ e => funext fun j => congrFun e ⟨j, j.2.trans_le (by decide)⟩ }
theorem all_small : let N : ℝ := (2 ^ 64 : ℕ) + (2 ^ 32 : ℕ) * 1920 + 9 * (2 ^ 32 : ℕ) * nvAll (Slice U8)
    0 + N / 2 ^ 131 + ((4 : ℕ) * N / 2 ^ 128) ^ 2 + (2 ^ 32 : ℕ) / 2 ^ 130 ≤ 1 / 2 ^ 65 := by
  have v : (nvAll (Slice U8) : ℝ) ≤ 2 ^ 23 := by exact_mod_cast (Coded.proves.2 _).2
  have z : (0 : ℝ) ≤ nvAll (Slice U8) := Nat.cast_nonneg _
  generalize (nvAll (Slice U8) : ℝ) = x at v z
  intro N
  have u : N ≤ 2 ^ 65 := by simp only [N]; push_cast; linarith
  have l : 0 ≤ N := by positivity
  calc _ ≤ 0 + 2 ^ 65 / 2 ^ 131 + (((4 : ℕ) : ℝ) * 2 ^ 65 / 2 ^ 128) ^ 2 + (2 ^ 32 : ℕ) / 2 ^ 130 := by gcongr
    _ ≤ _ := by norm_num
/-- **With 2^32 users, after 2^64 calls and 2^32 requests under any sets,** a tester gains at most 2^-65 beyond the listing game. -/
theorem hidesAll_small (X : Shared → Ext) (c : ∀ H s, Nonempty (@Computes (X H) s (narrow s H))) (m) (hm : m = 2 ^ 32)
    (A : (onStrings text m).Tester) (q : ∀ k, Calls Sum.isLeft (A k) (2 ^ 64)) (n : ∀ k, Calls onRequest (A k) (2 ^ 32)) :
    avgAll (fun H => ((allCode (X H)).system ((anyScheme text).lasting m false true)).pseudorandom (.fixed H) (fun _ => uniform) A) ≤
      1 / 2 ^ 65 + (jointFrame (Slice U8)).keyed.listingAny m (jointWorld _) (allLister text m 4 A) :=
  ((Main.hidesAll X c m 4 A _ _ q n).2.1 0 (.inr ⟨rfl, rfl⟩) (by norm_num) (by rw [hm]; norm_num)).trans (add_le_add (hm ▸ all_small) le_rfl)
/-- The bound at lists of 4 guesses a query, for all numbers, and the counts of the reduction for l challenges. -/
theorem hidesAll_reads (X : Shared → Ext) (c : ∀ H s, Nonempty (@Computes (X H) s (narrow s H))) (m) (A : (onStrings text m).Tester) (q n l)
    (hq : ∀ k, Calls Sum.isLeft (A k) q) (hn : ∀ k, Calls onRequest (A k) n) (hl : ∀ k, Calls onChallenge (A k) l) : let B := allLister text m 2 A
    avgAll (fun H => ((allCode (X H)).system ((anyScheme text).lasting m false true)).pseudorandom (.fixed H) (fun _ => uniform) A) ≤
      setsErr (2 ^ 10) (nvAll (Slice U8)) (1 / 2 ^ 128) 2 (q + m * 1920) (n * 3) +
        (jointFrame (Slice U8)).keyed.listingAny m (jointWorld _) B + AsconVrf.twinErr m ∧
    ∀ pk, Calls onValue (B pk) (n + l) ∧ Calls onGuess (B pk) (q + q + m * 640) ∧
      Ends (·.length ≤ 2 * 2 * (q + m * 640 + n * (3 * nvAll (Slice U8)))) (B pk) :=
  have h := Main.hidesAll X c m 2 A q n hq hn
  ⟨h.1 two_pos, fun pk => h.2.2 l pk hl⟩
end VrfRefine.AsconVrf.Witness
