import WorstCaseEquivalence.Scheme.Correctness
import WorstCaseEquivalence.Background.PolyTime
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Efficient

/-! The scheme runs in polynomial time. Its modulus is polynomial in `n`, so it is found by trial division. -/

noncomputable section
namespace WorstCaseEquivalence.Scheme
open Complexity Cryptography Matrix

variable {α : Type} {e : α → Tree} {n : α → ℕ}

theorem ptime_k (hn : PTime e n) : PTime e fun a => k (n a) := by unfold k; ptime
theorem ptime_m (hn : PTime e n) : PTime e fun a => m (n a) := by unfold m; ptime
theorem ptime_w (hn : PTime e n) : PTime e fun a => w (n a) := by unfold w; ptime
attribute [scoped ptime] ptime_k ptime_m ptime_w

theorem ptime_modulus (hn : PTime e n) : PTime e fun a => Q (n a) :=
  .find (fun a => Nat.exists_infinite_primes (4 * n a ^ 5 * w (n a) + 3)) (by ptime)
    ((by ptime : PTime e fun a => 64 * n a ^ 13 + 4).pbound.of_le fun a => Q_le (n a))

attribute [scoped ptime] ptime_modulus

@[scoped ptime] theorem puniform_residue (hn : PTime e n) : PUniform e fun a => ZMod (Q (n a)) := by
  refine ⟨inferInstance, inferInstance, PApprox.congr
    (ν := fun a => law fun i : Fin (Q (n a) - 1 + 1) => (i.val : ZMod (Q (n a)))) (by ptime) fun a => (law_bijective ?_).symm⟩
  have pos := (Fact.out : (Q (n a)).Prime).pos
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => ⟨⟨x.val, by have := x.val_lt; omega⟩, ?_⟩, by simp; omega⟩
  exact ZMod.natCast_zmod_val x

@[scoped ptime] theorem ptime_ofBits {r c : α → ℕ} {Y : ∀ a, Matrix (Fin (r a)) (Fin (c a)) F2} (hn : PTime e n) (hr : PTime e r)
    (hc : PTime e c) (hY : PTime e Y) : PTime e fun a => ofBits (n a) (Y a) :=
  PTime.congr (f := fun a => Matrix.of fun i j => ((Y a i j).val : ZMod (Q (n a)))) (by polytime) fun _ => rfl

@[scoped ptime] theorem ptime_fillIn {x : ∀ a, Ciphertext (n a)} {μ : ∀ a, Str (n a)} (hn : PTime e n) (hx : PTime e x)
    (hμ : PTime e μ) : PTime e fun a => fillIn (x a) (μ a) := by unfold fillIn; polytime

@[scoped ptime] theorem papprox_blank {pk : ∀ a, PublicKey (n a)} (hn : PTime e n) (hpk : PTime e pk) :
    PApprox e fun a => blank (pk a) := by unfold blank syndrome firstPart centered; polytime

theorem ptime_dec {sk : ∀ a, SecretKey (n a)} {c : ∀ a, Ciphertext (n a)} (hn : PTime e n) (hsk : PTime e sk) (hc : PTime e c) :
    PTime e fun a => (scheme (n a)).dec (sk a) (c a) := by
  simp only [scheme, ZMod.valMinAbs_def_pos]
  polytime

theorem isEfficient_withCoins {keyCoins : ∀ n, Law (KeyCoins n)} {errors : ∀ n, Law (Errors n)} (hkeys : Samplable keyCoins)
    (herrors : Samplable errors) : Encryption.IsEfficient fun n => withCoins (keyCoins n) (errors n) where
  gen := samplable_iff.2 (by dsimp only [withCoins]; polytime [hkeys.call])
  enc := ppt_iff.2 (by dsimp only [withCoins, Function.uncurry]; unfold syndrome firstPart centered; polytime [herrors.call])
  dec := by dsimp only [withCoins]; efficient [ptime_dec]

end WorstCaseEquivalence.Scheme
