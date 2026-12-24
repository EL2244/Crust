import Vrf.Symmetric.Secret.Proof.DeltaBridge
import Vrf.Symmetric.Secret.Proof.Small
import Vrf.Symmetric.Secret.Witness.Bridges
/-! # The bridges of the crate, with numbers -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vole Fintype Vrf.Ascon

/-- At ν = 4, with at most 2^64 calls and requests of each kind, hiding costs 2^-42 and the players' chances at an ideal permutation
are below 2^-36 and 2^-61. The tester of Trial is a case. -/
def CrateApplied : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane], u.Crate → u.Wired →
  let Γ' := aesSystem (params In u) Stmt.name 0; let Γ := Cipher.system₂ (params In u) (2 * 4); let μ := unif Cipher.Dg
  let C := keyedOn expand In (shared (params In u)); let E := beside (aesWorld In u) (.fixed (both Ascon.P))
  let I := idealWorld expand In (Cipher.ideal (params In u)); let S := (crate In u).system ((crate In u).lasting 1 false true)
  let Small (A : Caller expand _ _ _ _ Γ') := let B := A.lister Γ saltSubjects dress (wary _) True
    S.pseudorandom (beside (aesWorld In u) (.random fun _ => μ)) (fun _ => μ) A.real ≤ 1 / 2 ^ 42 + C.listing E B ∧ C.listing I B ≤ 1 / 2 ^ 36
  (∀ h v q n l g : ℕ, (∀ x ∈ [h, v, q, n, l, g], x ≤ 2 ^ 64) → (∀ A, A.Spends h v q n l g → Small A) ∧
    ∀ A : Judge expand _ _ _ _ Γ', A.Spends h v q n g →
      let B := A.listed Γ saltSubjects dress (wary _) True; let D := A.told Γ saltSubjects dress True
      ((aesFrame In _).simulator Γ' Γ saltSubjects dress True _ (unif PK) (unif Block)).delta (beside (aesWorld In u) (.random fun _ => μ))
        (fun _ => μ) A.real ≤ 1 / 2 ^ 42 + C.listing E B + C.telling E (unif _) (unif _) D ∧
      C.listing I B ≤ 1 / 2 ^ 36 ∧ C.telling I (unif _) (unif _) D ≤ 1 / 2 ^ 61) ∧
  (Nonempty In → ∃ A : Caller expand _ _ _ _ Γ', A.Spends 1 0 0 1 1 1 ∧ (∀ k, ∃ f, A k = .ask (.inr (true, 0)) f) ∧ Small A)
attribute [local irreducible] Cipher.hideErr₂ Cipher.nvHide in
theorem hide_small (In : Type) (u : Setting) (hc : u.Crate) (hw : u.Wired) {q n : ℕ} (hq : q ≤ 2 ^ 64) (hn : n ≤ 2 ^ 64) :
    Cipher.hideErr₂ (params In u) 4 (q + 1920) n ≤ 1 / 2 ^ 42 := by
  obtain ⟨k, v, lo⟩ := crate_sizes In u hc
  obtain ⟨-, -, -, ch, -, hi, -⟩ := sets In u hc hw
  refine (hideErr_le _ k v (ch ▸ Nat.le_self_pow (fun e => ?_) 2) lo hi _ n 4 0 hn (.inr ⟨rfl, rfl⟩)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (work_small (c := 1920) hq (by norm_num) hn (nvHide_le In u hc) (by push_cast; rfl)))
  rw [show (params In u).thr = 2 ^ (u.b - 64) / 9 from rfl, e] at lo; exact absurd lo (by decide)
attribute [local irreducible] Law.Calls Cipher.hideErr₂ Cipher.nvHide idealErr in
theorem crateApplied : CrateApplied := fun In _ u _ hc hw => by
  intro Γ' Γ μ C E I S Small
  have one (h v q n l g : ℕ) (a : ∀ x ∈ [h, v, q, n, l, g], x ≤ 2 ^ 64) (A) (s : A.Spends h v q n l g) : Small A :=
    have b := crateBridge In u 4 hc hw (by omega) A h v q n l g s
    ⟨b.1.trans (add_le_add_left (hide_small In u hc hw (a q (by simp)) (a n (by simp))) _),
      b.2.trans ((idealFigure.1 h v q n l g a).1 In u 4 hc le_rfl).1.le⟩
  refine ⟨fun h v q n l g a => ⟨one h v q n l g a, fun A s => ?_⟩, fun ⟨x⟩ => ?_⟩
  · have b := crateDeltaBridge In u 4 hc hw (by omega) A h v q n g s
    have f := idealFigure.1 h v q n l g a
    exact ⟨b.1.trans (add_le_add_left (add_le_add_left (hide_small In u hc hw (a q (by simp)) (a n (by simp))) _) _),
      b.2.1.trans (f.1 In u 4 hc le_rfl).2.le, b.2.2.trans f.2.2.2.le⟩
  · obtain ⟨A, t, r⟩ : ∃ A : Caller expand _ _ _ _ Γ', A.Spends 1 0 0 1 1 1 ∧ (∀ k, ∃ f, A k = .ask (.inr (true, 0)) f) ∧ (Small A → True) :=
      ⟨_, (trial _ _ _ _ _ _ expand _ _ _ _ _ Γ' x x).1, fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
    exact ⟨A, t, r.1, one _ _ _ _ _ _ (by decide) A t⟩
end Vrf.Symmetric.AsconVrf
