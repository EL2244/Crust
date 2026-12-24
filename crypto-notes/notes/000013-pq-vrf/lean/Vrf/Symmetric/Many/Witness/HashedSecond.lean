import Vrf.Symmetric.Many.Main
import Vrf.Symmetric.Secret.Witness.Applied
/-! # Hashed trees at 9 trees and 112 bits, with numbers -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Vole Fintype AsconVrf Vrf.Ascon
open Common hiding right Block PK

/-- With at most 2^62 calls and requests of each kind, for one user and for two, the error is 2^-86 beside the games on the permutation,
and the players' chances at an ideal permutation are at most 2^-59. -/
def HashedAt : Prop := ∀ (In : Type) (s : Sizes) r, card s.Salt = 2 ^ 256 → card s.D = 2 ^ 256 → s.counters = 2 ^ 32 →
  s.num = 2 ^ 48 / 9 → s.den = 2 ^ 64 →
  let G := Crt.even 9 112; let co := Coins.derived r; let a := ((), fun _ _ => ()); let μ := unif Cipher.Dg; let c := 2 ^ 62
  let Γ' := hashSystem (lean In G 136 s co 0) a Stmt.name; let Γ := leanHiding (lean In G 136 s co 1) a; let W := hashWorld In G 136 s
  let C := keyedOn direct In (·.elim); let E := beside W (.fixed (both Ascon.P)); let I := idealWorld direct In (.random Pt.law)
  let S (m) := (hashed In G 136 s co).system ((hashed In G 136 s co).lasting m false true); let O := beside W (.random fun _ => μ)
  (∀ A, AsconVrf.Spends A c c → let B := AsconVrf.hashedLister In G 136 s co 1 A
    (S 1).pseudorandom O (fun _ => μ) A ≤ 1 / 2 ^ 86 + (hashFrame In _).keyed.listing W B ∧
    ∀ pk, (∀ k, Law.Calls onChallenge (A k) c) → (∀ k, Law.Calls onOuter (A k) c) → Ends (·.length ≤ c) (B pk)) ∧
  (∀ A, AsconVrf.Spends A c c → let B := hashedLister In 2 G 136 s co 1 A
    (S 2).pseudorandom O (fun _ => μ) A ≤ 1 / 2 ^ 86 + (hashFrame In _).keyed.listingAny 2 W B ∧
    ∀ pk, (∀ k, Law.Calls onChallenge (A k) c) → (∀ k, Law.Calls onOuter (A k) c) → Ends (·.length ≤ c) (B pk)) ∧
  (∀ A : AsconVrf.Caller direct _ _ _ _ Γ', A.Spends c c c c c c → let B := A.lister Γ hashedSubjects dress .none False
    (S 1).pseudorandom O (fun _ => μ) A.real ≤ 1 / 2 ^ 86 + C.listing E B ∧ C.listing I B ≤ 1 / 2 ^ 59) ∧
  (∀ A : Caller direct _ _ _ _ 2 Γ', A.Spends c c c c c c → let B := A.lister Γ hashedSubjects dress .none False
    (S 2).pseudorandom O (fun _ => μ) A.real ≤ 1 / 2 ^ 86 + C.listingAny 2 E B ∧ C.listingAny 2 I B ≤ 1 / 2 ^ 59) ∧
  (∀ A : AsconVrf.Judge direct _ _ _ _ Γ', A.Spends c c c c c →
    let B := A.listed Γ hashedSubjects dress .none False; let D := A.told Γ hashedSubjects dress False
    ((hashFrame In _).simulator Γ' Γ hashedSubjects dress False _ (unif AsconVrf.PK) (unif Block)).delta O (fun _ => μ) A.real ≤
      1 / 2 ^ 86 + C.listing E B + C.telling E (unif _) (unif _) D ∧
    C.listing I B ≤ 1 / 2 ^ 59 ∧ C.telling I (unif _) (unif _) D ≤ 1 / 2 ^ 59) ∧
  ∀ A : Judge direct _ _ _ _ 2 Γ', A.Spends c c c c c →
    let B := A.listed Γ hashedSubjects dress .none False; let D := A.told Γ hashedSubjects dress False
    (simulator (hashFrame In _) 2 Γ' Γ hashedSubjects dress False _ (unif AsconVrf.PK) (unif Block)).delta O (fun _ => μ) A.real ≤
      1 / 2 ^ 86 + C.listingAny 2 E B + C.tellingAny 2 E (unif _) (unif _) D ∧
    C.listingAny 2 I B ≤ 1 / 2 ^ 59 ∧ C.tellingAny 2 I (unif _) (unif _) D ≤ 1 / 2 ^ 59
set_option exponentiation.threshold 1100 in
attribute [local irreducible] Law.Calls Ends idealErr idealErrAny AsconVrf.Spends in
theorem hashedAt : HashedAt := fun In s r h₁ h₂ h₃ h₄ h₅ => by
  intro G co a μ c Γ' Γ W C E I S O
  have ex := (Crt.exact_sets (9, 112) (by decide)).1
  have ch : (fun G : Gadget => card G.Chal = 2 ^ 112) G := (@Nat.card_eq_fintype_card _ (_)).symm.trans (Crt.exact_sets (9, 112) (by decide)).2.2.1
  have v : nv (lean In G 136 s co 1).S (lean In G 136 s co 1).R = 213632 := by
    have e : card (lean In G 136 s co 1).S.E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
    have w : ∑ i, 2 ^ ((lean In G 136 s co 1).S.n i + 1) = 53248 :=
      (by decide : ∑ i : Fin 9, 2 ^ (Crt.depth 9 112 i - 1 + 1) = 53248)
    rw [nv, w, e, show (lean In G 136 s co 1).R.more = 0 from rfl]
  have t : 256 ≤ 136 * G.τ := (by norm_num : 256 ≤ 136 * 9)
  have H := (fun (G : Gadget) (k : ℕ) (t : 256 ≤ k * G.τ) ex ch => (leanHidesAt (lean In G k s (.derived r) 1) _ _ _ _ _ _ r 112 9
    ((directCases _ _).2 ((), fun _ _ => ())) ex (constraints In G.K).2.1 rfl rfl (show (2 : ℝ) ^ 256 ≤ card s.Salt by rw [h₁]; norm_num) h₂
    (by simpa [← pow_mul] using Nat.pow_le_pow_right two_pos t) (by norm_num) (by norm_num) (by decide) le_rfl ch h₃ h₄ h₅).1) G 136 t ex ch
  have f := idealFigure.1 c c c c c c (by simp [c])
  have e : (c : ℝ) / 2 ^ 1044 + 4 * (c + 2 * c * nv (lean In G 136 s co 1).S (lean In G 136 s co 1).R : ℝ) ^ 2 / 2 ^ 256 + 3 / 2 ^ 128 ≤
      1 / 2 ^ 86 := by
    rw [v]; norm_num [c]
  have any {u n g g'} (a : c + 2 * (n + 2) + g + g' + 1 ≤ 2 ^ 68) (b : u + 2 + 1 ≤ 2 ^ 68) (d : n + 2 ≤ 2 ^ 64) :
      idealErrAny c (u + 2 + 1) n 2 g g' ≤ 1 / 2 ^ 59 := (Sharp.errAny_le d a b (by norm_num)).trans (by norm_num)
  have at2 := Main.hashedBridgesAt In 2 G 136 112 s r ex h₁ h₂ t (by norm_num) (by norm_num) ch h₃ h₄ h₅ (by norm_num)
  refine ⟨fun A p => ?_, fun A p => ?_, fun A p => ?_, fun A p => ?_, fun A p => ?_, fun A p => ?_⟩
  · have b := AsconVrf.hashedFigure In G 136 112 s r ex h₁ h₂ t (by norm_num) (by norm_num) ch h₃ h₄ h₅ A c c p
    exact ⟨b.1.trans (add_le_add_left (by linarith) _), fun pk x y => (b.2 c c pk x y).2.2⟩
  · have b := Main.hashedFigure In 2 G 136 112 s r ex h₁ h₂ t (by norm_num) (by norm_num) ch h₃ h₄ h₅ A c c p
    exact ⟨(b.1 (by norm_num)).trans (add_le_add_left (by push_cast; linarith) _), fun pk x y => (b.2 c c pk x y).2.2⟩
  · have b := AsconVrf.hashedBridge In G 136 s co 1 _ H A c c c c c c p
    exact ⟨b.1.trans (add_le_add_left (by linarith) _), b.2.trans (f.2.1.le.trans (by norm_num))⟩
  · have b := at2.1 A c c c c c c p
    exact ⟨b.1.trans (add_le_add_left (by push_cast; linarith) _),
      b.2.trans (any (u := c + c + 2 * c + c + 4) (by omega) (by omega) (by omega))⟩
  · have b := AsconVrf.hashedDeltaBridge In G 136 s co 1 _ H A c c c c c p
    exact ⟨b.1.trans (add_le_add_left (add_le_add_left (by linarith) _) _), b.2.1.trans (f.2.2.1.le.trans (by norm_num)),
      b.2.2.trans (f.2.2.2.le.trans (by norm_num))⟩
  · have b := Main.hashedDelta In 2 G 136 s co 1 _ H A c c c c c p
    exact ⟨(at2.2 A c c c c c p).trans (add_le_add_left (add_le_add_left (by push_cast; linarith) _) _),
      b.2.1.trans (any (u := c + c + 3 * c + 4) (by omega) (by omega) (by omega)),
      b.2.2.trans (any (u := c + c + 2 * c + 2) (by omega) (by omega) (by omega))⟩
end Vrf.Symmetric.Many
