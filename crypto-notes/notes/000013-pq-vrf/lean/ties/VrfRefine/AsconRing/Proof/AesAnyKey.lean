import VrfRefine.AsconRing.Proof.AesTransfer
import VrfRefine.AsconRing.Proof.GamesOwn
import VrfRefine.AsconRing.Proof.AesOwn
import Vrf.Ring.Cipher.MainHeadline
import Vrf.Ring.Quantum.MainSound
/-! # The bounds in both suites -/
set_option exponentiation.threshold 1100
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Function Vrf.Ring Vrf.Ring.Code Vrf.Ring.Scheme Vrf.Core Vrf.Qrom Common MeasureTheory
theorem calls_after {Q α β : Type} {R : Q → Type} {o : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b}
    (h : Law.Calls o p a) (l : Leaves P p) (k : ∀ x, P x → Law.Calls o (f x) b) : Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact Vrf.Vole.lawCalls_mono (k x l) (by omega)
  | draw p g ih => exact fun x hx => ih x (h x hx) (l x)
  | ask x g ih => have := h.1; exact ⟨by omega, fun r => Vrf.Vole.lawCalls_mono (ih r (h.2 r) (l r)) (by omega)⟩
section
variable {Z : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {ρ : (z : design.Z) → Prog Z R (design.RZ z)} {E₀ : Env Z R}
theorem owned_mono {ε ε'} (H : (ringsOn ρ).Owned E₀ 1024 ε) (le : ∀ q d h n, ε q d h n ≤ ε' q d h n) : (ringsOn ρ).Owned E₀ 1024 ε' :=
  fun Y _ _ q d h n => have k := H Y q d h n; have e := le q d h n
  ⟨fun A s c => have u := k.1 A s c; ⟨u.1, fun p => (u.2.1 p).trans (add_le_add e le_rfl), u.2.2.trans (add_le_add e le_rfl)⟩,
    fun N B κ A p s c => have u := k.2 N B κ A p s c
      ⟨u.1, fun j x D a b => (u.2.1 j x D a b).trans (add_le_add (add_le_add le_rfl e) le_rfl),
        fun a b f D η x y => (u.2.2 a b f D η x y).trans (add_le_add (add_le_add le_rfl e) le_rfl)⟩⟩
theorem kept_mono {T z z' s v} (H : (ringsOn ρ).Kept T E₀ z s v) (le : ∀ q d h n, z q d h n ≤ z' q d h n) : (ringsOn ρ).Kept T E₀ z' s v :=
  fun Y _ _ U q d h n c => have k := H Y U q d h n c
  ⟨k.1, fun A p => ⟨(k.2.1 A p).1, (k.2.1 A p).2.trans (by linarith [le q d h n])⟩,
    fun A p => ⟨(k.2.2.1 A p).1, (k.2.2.1 A p).2.trans (by linarith [le q d (h + v) n])⟩,
    fun A p => ⟨(k.2.2.2 A p).1, (k.2.2.2 A p).2.trans (by linarith [le q d (h + v) n])⟩⟩
theorem path_free (l v) : ((ringsOn ρ).path l v).prog.Calls all 0 := trivial
end
theorem work_le (q d : ℕ) {a b : ℝ} (h : a ≤ b) : Vrf.Core.work q d a ≤ Vrf.Core.work q d b :=
  Vrf.Core.Proof.works.1 _ _ _ _ _ _ q.cast_nonneg d.cast_nonneg le_rfl le_rfl h
theorem sized : setup.Sized := { small with loose := rfl }
theorem gap_le : 2 ^ 256 * setup.stuck In Bytes ≤ 1 / 2 ^ 744 :=
  (mul_le_mul_of_nonneg_left (codeStall.1 In Bytes).2 (by positivity)).trans_eq (by norm_num)
theorem some_input : Nonempty In := ⟨input empty⟩
theorem shake_drawn {ω u F} (hF : Family ω u F) : Drawn (shakeRun ω) u id F := fun t => by
  have e : tablesOf (shakeRun ω) t = tables (under t) := congrArg tables (funext fun z => by
    rcases z with (_ | z) | _
    exacts [rfl, (under_hash t z).symm, rfl])
  show Computes _ _ (tablesOf _ t)
  rw [e]; exact hF t
theorem shakeCarries : ShakeCarries := fun ω => ⟨shake_mixes ω, fun _ _ hF => drawn_means (Setup.run_plain ω) (shake_mixes ω) (shake_drawn hF)⟩
theorem aesCarries : AesCarries := fun ω => ⟨aes_mixes ω, fun _ hF => drawn_means (Setup.aes_cost (a := suite) ω).plain (aes_mixes ω) hF⟩
theorem shakeAnyKey : ShakeAnyKey := fun ω u F hF => by
  have f := (suiteFacts setup lanes In Bytes .none ω).1
  refine owned_of (Setup.run_plain ω) (shake_mixes ω) (shake_drawn hF) f.2.1 (owned_mono (QHonest.owned_of (L := ringsOn (shakeRun ω))
    (QHonest.via_nonempty .none some_input ⟨[]⟩ (show 0 < 2 ^ 32 by norm_num)) (f.2.2.2 _ rfl) f.1 f.2.1 QHonest.keys_le f.2.2.1
    (calledSound _ _ _ _ _ ω sized).1) fun q d h n => soundErr_mono (work_nonneg ..) (work_le _ _ ?_) _)
  have := n.cast_nonneg (α := ℝ)
  simp only [Setup.calls, nv_eq, nv]; push_cast; linarith
theorem shakeHonest_of (sim : CalledSimSound) : ShakeHonest := fun ω u F hF => by
  obtain ⟨-, k, g⟩ := QHonest.calledQuantum_of sim setup lanes In Bytes .none ω (ringsOn (shakeRun ω)) sized some_input ⟨[]⟩
    (show 0 < 2 ^ 32 by norm_num) rfl path_free
  simp only [Setup.calls, nv_eq, small.sent] at k
  refine ⟨kept_of (Setup.run_plain ω) (shake_mixes ω) (shake_drawn hF) (kept_mono k fun q d h n => ?_),
    correct_of (Setup.run_plain ω) (shake_mixes ω) (shake_drawn hF) fun Y _ _ U A l => (g Y U A l).trans gap_le⟩
  have := mul_le_mul_of_nonneg_left (codeStall.1 In Bytes).2 (n.cast_nonneg (α := ℝ))
  push_cast
  rw [div_eq_mul_one_div (n : ℝ)]
  linarith
theorem aesCorrect : AesCorrect := fun ω _ hF => correct_of (Setup.aes_cost (a := suite) ω).plain (aes_mixes ω) hF fun Y _ _ U A l =>
  (QHonest.aes_correct .none ω suite (L := ringsOn (aesRun ω)) sized rfl Y U A l).trans gap_le
theorem aesHonest_of (hide : AesHides) (sim : AesSimSound) (cb : CodeBinds) : AesHonest := fun ω F hF m => by
  obtain ⟨-, nar, bind, -⟩ := cb 128 In Bytes
  have f := (suiteFacts setup lanes In Bytes .none ω).2 suite
  have z := hide setup lanes In Bytes .none ω suite _ m small.exact small.basis rfl (Code.Counting.codeCounts 128 In Bytes)
  rw [show ((Fintype.card (BitVec 108) : ℕ) : ℝ) = 2 ^ 108 by rw [Code.Counting.card_bv]; norm_num] at z
  exact kept_of (Setup.aes_cost (a := suite) ω).plain (aes_mixes ω) hF (QHonest.kept_of (L := ringsOn (aesRun ω))
    (QHonest.via_nonempty .none some_input ⟨[]⟩ (show 0 < 2 ^ 32 by norm_num)) (f.2.2.2 _ rfl) f.1 f.2.1
    ((toldLifts _ _ _ _ .none ω).2 suite) (QHonest.via_costs .none _) path_free f.2.2.1 z (sim _ _ _ _ .none ω suite sized nar bind))
attribute [local irreducible] Setup.Aes.calls Vrf.Vole.nv
theorem aesAnyKey_of (aesSound : AesSound) (aesSoundClassical : AesSoundClassical) (cb : CodeBinds) : AesAnyKey := fun ω F hF => by
  obtain ⟨-, nar, bind, num, -⟩ := cb 128 In Bytes
  replace num : suite.calls + setup.nv In Bytes < 2 ^ 21 := num
  have c := Setup.aes_cost (a := suite) ω
  have f := (suiteFacts setup lanes In Bytes .none ω).2 suite
  have ne : Nonempty ((routed (aesRun ω)).St × (routed (aesRun ω)).Pf) := QHonest.via_nonempty .none some_input ⟨[]⟩ (show 0 < 2 ^ 32 by norm_num)
  have l (h n : ℕ) : ((h + n * (2 * suite.calls) : ℕ) : ℝ) + suite.calls + setup.nv In Bytes ≤ h + (n + 1) * 2 ^ 22 := by
    have : n * (2 * suite.calls) ≤ n * 2 ^ 22 := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast (by omega : h + n * (2 * suite.calls) + suite.calls + setup.nv In Bytes ≤ h + (n + 1) * 2 ^ 22)
  refine ⟨owned_of c.plain (aes_mixes ω) hF f.2.1 (owned_mono (QHonest.owned_of (L := ringsOn (aesRun ω)) ne (f.2.2.2 _ rfl) f.1 f.2.1
    QHonest.keys_le f.2.2.1 (aesSound _ _ _ _ _ ω suite sized nar bind)) fun q d h n =>
      QHonest.aes_mono _ _ (work_nonneg ..) (work_le q d (l h n))), fun A h n s k => ?_⟩
  intro N
  obtain ⟨u₀⟩ := ne
  have m := drawn_means c.plain (aes_mixes ω) hF
  have u := qUnique _ _ _ _ _ Out ⟨routed (aesRun ω), ringsOn _, _, f.2.2.2 _ rfl, f.1, f.2.1⟩ u₀ ((spelt _).claims A)
  have b := aesSoundClassical _ _ _ _ _ ω suite sized nar bind _ _ (outerHash In Block Out)
    ((ringsOn (aesRun ω)).liar u₀ ((spelt _).claims A ())) (h + n * (2 * suite.calls)) ?_
  · have z : (0 : ℝ) ≤ ((h + n * (2 * suite.calls) : ℕ) : ℝ) + suite.calls + setup.nv In Bytes := by positivity
    replace b := b.trans (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (l h n) (by positivity)) (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z (l h n) 2) (by positivity)) (by positivity)))
    exact ⟨fun _ => (m.1 _ A).trans (u.1.trans (add_le_add b le_rfl)), (m.2.1 A).trans (u.2.trans (add_le_add b le_rfl))⟩
  · refine QHonest.calls_via_one (o := onProof) (calls_after (Law.calls_map.2 k)
      (Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_mono s fun _ e => (List.length_map _).trans_le e)) fun l e =>
        Owned.calls_up (fun z => by cases z <;> rfl) (Vrf.Vole.lawCalls_mono (Listed.pick_calls _ f.2.2.1 u₀ l) (Nat.mul_le_mul_right _ e))) ?_
    rintro ((_ | _) | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
end VrfRefine.AsconRing
