import VrfRefine.AsconVrf.Main
import VrfRefine.AsconVrf.Witness
import Vrf.Symmetric.AnyKey.Witness.Instances
/-! # The games are not empty, and the bounds in numbers for the crate's calls -/
noncomputable section
namespace VrfRefine.AsconVrf.Witness
open Aeneas Aeneas.Std ascon_vrf Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog Env)
open Common.Law (Calls)

/-- A claim for each family holds at some family of outside calls that compute the tables. -/
theorem each_reads (claim) (h : Each claim) (p) : ∃ X, (∀ H, Nonempty (@Computes (X H) (size p) H)) ∧ claim p X := by
  choose X c using computes_met (size p)
  exact ⟨X, c, h p X c⟩
/-- With a verifier that takes the proof for the output, the mean chance of a fork is 1. -/
theorem careless_loses (p) (X : Tables (size p) → Ext) :
    avg (fun H => ((code (X H) p).toVerifier.recode fun _ _ π => pure (some π)).forks (.fixed H)
      fun _ => pure ((⟨.replicate 56 0, rfl⟩, .new _, []), [0])) = 1 := by
  have := (Main.carries.1 (size p) (pure True)).1
  simp only [Env.Pr, Env.law_pure] at this
  refine (congrArg avg (funext fun H => ?_)).trans (by simpa using this : avg (s := size p) (fun _ => 1) = 1)
  show ((Env.fixed H).law (pure (_ ∧ _ ∧ _)) True).toReal = 1
  rw [Env.law_pure]; simp

/-- 2^64 classical calls, or 2^32 quantum queries in sequence. -/
def Large (e : Effort) : Prop := e = .classical (2 ^ 64) ∨ e = .quantum (2 ^ 32) (2 ^ 32) 0
theorem work_small {e : Effort} (he : Large e) {n : ℕ} (h : n ≤ 2 ^ 28) : e.work n ≤ 5 * 2 ^ 64 := (AsconVrf.work_mono e h).trans <| by
  rcases he with rfl | rfl
  · norm_num [Effort.work]
  · have a : √((0 + 2 ^ 28 : ℕ) : ℝ) = 2 ^ 14 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have b : √(((2 ^ 32 : ℕ) : ℝ) * (2 ^ 32 : ℕ)) = 2 ^ 32 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [Effort.work, Core.work, a, b]; norm_num
theorem bound_small (s : Size) {e : Effort} (he : Large e) {m : ℕ} (hm : m ≤ 2) : AsconVrf.crateErr (P s (Slice U8)) e m ≤ 1 / 2 ^ 61 := by
  have n0 : Cipher.nv (P s (Slice U8)) ≤ 2 ^ 25 := AnyKey.Witness.nv_le s
  have w := work_small he (n := (m + 1) * (640 + Cipher.nv (P s (Slice U8))) + 653) <| by
    have := Nat.mul_le_mul (show m + 1 ≤ 3 by omega) (show 640 + Cipher.nv (P s (Slice U8)) ≤ 640 + 2 ^ 25 by omega); omega
  refine (AnyKey.figures _ e m (w.trans ?_)).trans ?_
  · rcases he with rfl | rfl <;> norm_num
  · calc _ ≤ 1.01 * (5 * 2 ^ 64) / 2 ^ 128 := by gcongr
      _ ≤ (1 / 2 ^ 61 : ℝ) := by norm_num
theorem root_small {e : Effort} (he : Large e) : √(e.work 0 * (1 / 2 ^ 128)) ≤ 1 / 2 ^ 30 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, (mul_le_mul_of_nonneg_right (work_small he (by norm_num)) (by norm_num)).trans (by norm_num)⟩
theorem hit_small {e : Effort} (he : Large e) : e.work 1 * (1 / 2 ^ 128) ≤ 1 / 2 ^ 61 :=
  (mul_le_mul_of_nonneg_right (work_small he (by norm_num)) (by norm_num)).trans (by norm_num)
/-- The proof of AsconVrf.crate_calls, whose module is on quantum queries. -/
theorem calls_small (In : Type) (u : AsconVrf.Setting) (h : u.Crate) : Cipher.nvHide (AsconVrf.params In u) ≤ 2 ^ 24 := by
  have k := (AsconVrf.crate_sizes In u h).1
  obtain ⟨G, b, c, _, _, _, _, _⟩ := u
  obtain ⟨⟨τ, b', c'⟩, hs, hG, hb, hc⟩ := h
  dsimp only at hG hb hc; subst hG hb hc
  have e : Fintype.card (Crt.even τ b).E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have f : ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∑ i : Fin x.1, 2 ^ (Crt.depth x.1 x.2.1 i - 1 + 2) *
      ((x.2.2 + 712 + 12 * (Crt.depth x.1 x.2.1 i - 1 + 1) + 127) / 128 + 2) ≤ 2 ^ 24 - 2 ^ 14 := by decide +kernel
  have g (a e k : ℕ) (ha : a ≤ 2 ^ 24 - 2 ^ 14) (he : e = 312) (hk : k ≤ 2 ^ 10) :
      a + 4 * e + 4 * (128 + 712 + 8 + 904) + 1280 + k + 16 ≤ 2 ^ 24 := by omega
  exact g _ _ _ (f _ hs) e k
theorem hide_small (s : Size) : let N : ℝ := (2 ^ 64 : ℕ) + 1920 + 3 * (2 ^ 32 : ℕ) * Cipher.nvHide (P s (Slice U8))
    0 + N / 2 ^ 131 + ((4 : ℕ) * N / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 65 := by
  have v : (Cipher.nvHide (P s (Slice U8)) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast calls_small _ _ (setting_crate s)
  have z : (0 : ℝ) ≤ Cipher.nvHide (P s (Slice U8)) := Nat.cast_nonneg _
  generalize (Cipher.nvHide (P s (Slice U8)) : ℝ) = x at v z
  intro N
  have u : N ≤ 2 ^ 65 := by simp only [N]; push_cast; linarith
  have l : 0 ≤ N := by positivity
  calc _ ≤ 0 + 2 ^ 65 / 2 ^ 131 + (((4 : ℕ) : ℝ) * 2 ^ 65 / 2 ^ 128) ^ 2 := by gcongr
    _ ≤ _ := by norm_num

variable (p) (X : Tables (size p) → Ext) (c : ∀ H, Nonempty (@Computes (X H) (size p) H))
include c
/-- **Under any key, at that effort:** a wrong output among two claims, a fork, and a hit on a set of mass 2^-128 have chance at most
2^-61. With two inputs of min-entropy 128 the owner gains at most 2^-61 + 2^-30. -/
theorem unique_small (e : Effort) (he : Large e) : let S := model (size p)
    (∀ A : Unit → Prog _ _ (List S.Claim), e.Fits Qrom.all (A ()) → Short 2 A →
      avg (fun H => (code (X H) p).wrong (.fixed H) (truth _) A) ≤ 1 / 2 ^ 61) ∧
    (∀ A : Unit → Prog _ _ (S.Claim × Bytes), e.Fits Qrom.all (A ()) → avg (fun H => (code (X H) p).forks (.fixed H) A) ≤ 1 / 2 ^ 61) ∧
    (∀ (target : S.PK → S.In → Set Bytes) (A : Unit → Prog _ _ S.Claim), e.Fits Qrom.all (A ()) →
      (∀ k x, mass uniform (target k x) ≤ 1 / 2 ^ 128) → avg (fun H => (code (X H) p).hits (.fixed H) target A) ≤ 1 / 2 ^ 61) ∧
    ∀ N (χ : PMF (Fin 2 → S.In)) (want : S.Fixed 2 N → (Fin 2 → Option Bytes) → Prop) (A : S.Owner 2 N), e.Fits Sum.isLeft (A ()) →
      (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 128) → avg (fun H => (code (X H) p).steers (.fixed H) χ want A) ≤
        avg (fun H => (code (X H) p).allowed (.fixed H) χ want A uniform) + 1 / 2 ^ 61 + 1 / 2 ^ 30 :=
  have ⟨h₁, h₂, h₃, h₄⟩ := Main.unique p X c e
  have b := bound_small (size p) he le_rfl
  ⟨fun A f s => (h₁ 2 A f s).trans b, fun A f => (h₂ A f).trans b, fun t A f m => (h₃ t A _ f (by norm_num) m).trans (hit_small he),
    fun N χ w A f m => (h₄ 2 N χ w A _ f (by norm_num) m).trans (add_le_add (add_le_add le_rfl b) (root_small he))⟩
/-- **An honest proof** of the crate is missing or refused with chance at most 2^-1044, at whatever user and input the attacker names. -/
theorem gaps_small (U : (model (size p)).Users) (A : ((model (size p)).system U).Player (Fin U.n × Slice U8 × Unit)) :
    avg (fun H => ((code (X H) p).system U).chance (.fixed H) (Scheme.gaps (S := code (X H) p) U fun _ _ => True) A) ≤ 1 / 2 ^ 1044 :=
  Main.correct.2 p X c U (fun _ _ => True) A
/-- **After 2^64 calls and 2^32 requests,** a tester gains at most 2^-65 beyond the listing game. -/
theorem hides_small : let s := size p; let U := (AsconVrf.crate (Slice U8) (setting s)).lasting 1 false true
    ∀ A : ((model s).system U).Tester, (∀ k, Calls Sum.isLeft (A k) (2 ^ 64)) → (∀ k, Calls onRequest (A k) (2 ^ 32)) →
      avg (fun H => ((code (X H) p).system U).pseudorandom (.fixed H) (fun _ => uniform) A) ≤ 1 / 2 ^ 65 +
        (AsconVrf.aesFrame _ _).keyed.listing (AsconVrf.aesWorld _ (setting s))
          (AsconVrf.crateLister _ (setting s) 4 (((writing s text).tester (back s text) U (Hashes.law s)).run A)) := fun A q n =>
  (((Main.hides p X c 4 A _ _ q n).2 0 (.inr ⟨rfl, rfl⟩)).1 (by norm_num)).trans (add_le_add (hide_small _) le_rfl)
end VrfRefine.AsconVrf.Witness
