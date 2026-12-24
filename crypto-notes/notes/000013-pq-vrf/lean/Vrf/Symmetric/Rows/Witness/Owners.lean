import Vrf.Symmetric.Rows.Ideal
import Vrf.Symmetric.Rows.Top
/-! # The owner of a fork, at AES itself and at an ideal cipher -/
noncomputable section
namespace Vrf.Symmetric.Rows.Joins
open Classical Vrf.Core Vole Qrom Aes
open Common hiding right beside
/-- The owner makes each call where p makes it, and no call for the primitive. -/
theorem computing_pin {G Z J Y : Type} {RG : G → Type} {V : Z → Type} {RJ : J → Type} {T : Y → Type} (t : (y : Y) → T y) :
    let A := Two (Two RG (Two V RJ)) T; let B := Two (Two RG V) RJ
    (∀ g, computing t (call (R := A) (.inl (.inl g))) () = call (R := B) (.inl (.inl g))) ∧
    (∀ z, computing t (call (R := A) (.inl (.inr (.inl z)))) () = call (R := B) (.inl (.inr z))) ∧
    (∀ j, computing t (call (R := A) (.inl (.inr (.inr j)))) () = call (R := B) (.inr j)) ∧ ∀ y, computing t (call (R := A) (.inr y)) () = pure (t y) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- **The AES-mode VRF,** with any proof system on random oracles. For an owner p with 2^100 calls of AES and of the hash of seeds, the term that
a fork leaves is at most p's chance of two openings at AES, and that chance is below 2^-27 at an ideal cipher. -/
theorem fork_figure (In Z W P : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (wit : (aesMode In).St → Blk → W) (rel) (Γ : Nizk.System rel V P Blk) :
    let F := (aesMode In).toRow.frame V id wit; let t (c : Blk × Bool × Blk) : Blk := aesBoth (.inr c.1, c.2)
    let E := beside (.random (modeLaw In)) (beside (.random ν) (.random fun _ : (Aes.PK × In) × Blk => unif Cipher.Dg))
    ∀ p, Law.Calls seeds p (2 ^ 100) → let l := (fun c => [c.1.1]) <$> p
      F.ambiguous Γ (beside (.random (modeLaw In)) (.random ν)) ((Normal.holding (S := (F.core Γ).toVerifier) (unif Cipher.Dg) id).run
        ((F.scheme Γ _).toVerifier.pair.run (computing t p))) ≤ twoKeys (.pure ()) (fun _ => t) (aesMode In).read (fun _ => modeOpens (aes 128)) E l ∧
      twoKeys (Keys.ciphers _ _) Keys.cipher (aesMode In).read (fun u => modeOpens fun k => u k) E l ≤ 1 / 2 ^ 27 := by
  intro F t E p c l
  have s := Proof.whole_beside (Proof.whole_random ν) (Proof.whole_random fun _ : (Aes.PK × In) × Blk => unif Cipher.Dg)
  refine And.intro ((namedOwners _ _ _ _ _ _ _ _ _ _ _ (aesMode In).toRow id wit rel Γ _ _ _ t
    (steady_of_tabled (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _) s) _))).2 p) ?_
  have := (Top.idealBinds.2.2 In _ _ _ (2 ^ 100) (Proof.whole_tabled s _) (by norm_num)).2.1 ((·.1.1) <$> p) (Law.calls_map.2 c)
  rw [Functor.map_map] at this
  exact this.trans (by norm_num)
end Vrf.Symmetric.Rows.Joins
