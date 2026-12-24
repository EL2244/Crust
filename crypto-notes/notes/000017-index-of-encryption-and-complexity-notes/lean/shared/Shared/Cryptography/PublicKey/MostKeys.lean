import Shared.Cryptography.Pseudorandom.Generators
import Shared.Cryptography.PublicKey.Repetition

/-!
# Confining decryption errors to a few keys (Dwork, Naor and Reingold)

The sender's coins become a pseudorandom string plus a uniform shift that is part of the public key. There are so few
seeds that, for almost every key and shift, none of them leads to an error.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

namespace Encryption
variable {PK SK M C R X : Type} [AddCommGroup R] [Finite R] [Fintype X] [Nonempty X]

/-- Here `g` is encryption as a function of its coins, and `G` is the generator. -/
def shiftCoins (E : Encryption PK SK M C) (g : PK × M → R → C) (G : X → R) : Encryption (PK × R) SK M C where
  gen := E.gen.bind fun k => law fun u : R => ((k.1, u), k.2)
  enc pk m := law fun x => g (pk.1, m) (G x + pk.2)
  dec := E.dec

variable {E : Encryption PK SK M C} {g : PK × M → R → C} {G : X → R} {S c : ℕ} {ε δ : ℝ}

theorem Correct.shiftCoins [Fintype M] (h : E.Correct δ) (eq : ∀ pk m, E.enc pk m = law (g (pk, m))) :
    (E.shiftCoins g G).CorrectForMostKeys (Fintype.card (M × X) * δ) := by
  refine le_trans ?_ ((E.gen.prod (unif R)).pr_exists_le_card_mul_const
    (E := fun (p : M × X) (ω : (PK × SK) × R) => E.dec ω.1.2 (g (ω.1.1, p.1) (G p.2 + ω.2)) ≠ some p.1) fun p => ?_)
  · change ((E.gen.prod (unif R)).pr fun ω => ∃ m, (E.shiftCoins g G).error ((ω.1.1, ω.2), ω.1.2) m ≠ 0) ≤ _
    refine Law.pr_mono _ fun ω ⟨m, errs⟩ => ?_
    by_contra! right
    exact errs ((unif X).pr_eq_zero fun x wrong => wrong (right (m, x)))
  · refine le_of_eq_of_le (E.gen.ex_congr fun k => ?_) (h p.1)
    rw [error, eq]
    exact pr_unif_comp (law_add_left (G p.2)) fun u => E.dec k.2 (g (k.1, p.1) u) ≠ some p.1

theorem Hides.shiftCoins [Bits PK] [Bits C] [Bits R] [LinearBits R] (h : E.Hides S ε)
    (eq : ∀ pk m, E.enc pk m = law (g (pk, m))) (circ : ∀ p, HasCirc (g p) c) (hG : Pseudorandom (law G) (S + c) δ) :
    (E.shiftCoins g G).Hides S (δ + ε + δ) := by
  have fresh (m : M) : ((E.shiftCoins g G).view fun _ => m) ≈[S, δ]
      (unif R).bind fun u => (E.view fun _ => m).map fun v => ((v.1, u), v.2) := by
    rw [show ((E.shiftCoins g G).view fun _ => m) = _ from
      E.gen.bind_comm (unif R) fun k u => law fun x => ((k.1, u), g (k.1, m) (G x + u))]
    simp only [view, eq, Law.bind_map]
    refine Indist.bind _ fun u => Indist.bind E.gen fun k => ?_
    have shifted := Indist.map_shift hG (f := fun ρ => ρ + u) (by fun_prop)
    rw [unif_map, law_add_right] at shifted
    exact shifted.map (((IsProj.const (k.1, u)).hasCirc (s := 0)).prodMk (circ (k.1, m))) (by omega)
  exact fun m m' => ((fresh m).trans (.bind _ fun u => (h m m').map_proj (by fun_prop))).trans (fresh m').symm

end Encryption

/-- **Almost all keys can be made free of errors.** The generator itself follows from the encryption scheme, by
`EncryptionExists.oneWayFunctionExists` and `OneWayFunctionExists.generatorExists`. -/
theorem EncryptionExists.correct_for_most_keys {L : Level} [L.IsStandard] (h : EncryptionExists L)
    (prg : GeneratorExists L) : ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
      Encryption.IsEfficient E ∧ (∀ᶠ n in atTop, (E n).CorrectForMostKeys (1 / 2 ^ n)) ∧ L fun n => (E n).Hides := by
  obtain ⟨p, s, c, E, efficient, secure⟩ := h
  obtain ⟨k, hk, -⟩ := (samplable_iff.1 efficient.gen).exists_ptime
  have hp : PTime enc p := (PSample.pure hk.fst).length
  have hc : PTime enc c := (efficient.enc.call₂ .self hk.fst (.const 0)).length
  obtain ⟨r, hr, copies⟩ : ∃ r : ℕ → ℕ, PTime enc r ∧ ∀ n, r n = 8 * (2 * n + 1) := ⟨_, by ptime, fun _ => rfl⟩
  have hV := efficient.vote hr
  obtain ⟨l, g, hl, hg, eq⟩ := PSample.common (e := enc) (X := fun n => (Fin (r n) → Str (p n)) × F2)
    (Z := fun n _ => Fin (r n) → Str (c n))
    (f := fun n => Function.uncurry ((E n).vote (Fin (r n))).enc) (ppt_iff.1 hV.enc) (by ptime)
  have hg : Efficient fun n => Function.uncurry (g n) := by efficient
  obtain ⟨t, ht, circ⟩ := hg.polySize
  obtain ⟨G, hG, generator⟩ := prg.stretch hl.polyTime
  have final : Encryption.IsEfficient fun n => ((E n).vote (Fin (r n))).shiftCoins (g n) (G n) := by
    refine ⟨?_, ?_, hV.dec⟩ <;> dsimp only [Encryption.shiftCoins] <;> efficient [hV.gen.call, hg.call₂, hG.call]
  obtain ⟨_, _, _, E', efficient', same⟩ := final.on_strings (by ptime) (by ptime) (by ptime)
  refine ⟨_, _, _, E', efficient', ?_, ?_⟩
  · filter_upwards [Level.polynomially secure (by monotonic) 1, eventually_ge_atTop 4] with n h large
    have small : (1 / (n ^ 1 : ℕ) : ℝ) ≤ 1 / 2 - 1 / 4 :=
      (one_div_natCast_le (S := 4) (by omega) (by simpa using large)).trans (by norm_num)
    refine (same n 0 _).2.1 ((((h.1.mono small).vote (by norm_num)).shiftCoins fun pk m => eq n (pk, m)).mono ?_)
    have bound : Real.exp (-(2 * Fintype.card (Fin (r n)) * (1 / 4) ^ 2)) ≤ (2 ^ (2 * n + 1))⁻¹ := by
      rw [Real.exp_neg, show (2 * Fintype.card (Fin (r n)) * (1 / 4) ^ 2 : ℝ) = (2 * n + 1 : ℕ) * 1 by
        rw [Fintype.card_fin, copies]; push_cast; ring, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    field_simp
    ring
  · have hides := Encryption.hides_vote (E := E) (Level.imp secure (by monotonic) (.of_forall fun _ _ _ h => h.2))
      (polyBounded_of_pbound hr.pbound)
    refine Level.of_reduces (Level.and hides generator (by monotonic) (by monotonic)) <|
      .linear (by monotonic) (by monotonic) (.const 1) ht (.const 3) <| .of_forall fun n S ε _ h => (same n _ _).2.2 ?_
    rw [one_mul] at h
    exact ((h.1.mono (Nat.le_add_right ..) le_rfl).shiftCoins (fun pk m => eq n (pk, m))
      (fun p => (circ n).comp_proj ((IsProj.const p).prodMk IsProj.id)) h.2).mono le_rfl (by push_cast; linarith)

end Cryptography
