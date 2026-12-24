import Selection.Proof.Mqom.Whole
import Selection.Proof.MqomOne.CompactScheme
import Games.N000008.Deployed
import Games.N000008.Pre
/-! Note 000008: the bounds over an ideal cipher for a single signer hold for standard forgers, with either sampler of presignatures. -/
open Sylvanite Faest Selection Games.N000006
namespace Games.N000008
variable (S : Selection.Scheme) (b : Bool) (A : S.PK → Prog (Signing S) (Bits × S.Signature))

/-- The standard game, with random oracles for the hashes and a uniform family of permutations under the other functions. -/
noncomputable def signerGame {κ n} (fns : Selection.Cipher κ n → S.Others) : PMF Bool :=
  (idealCipher (BitVec κ) (BitVec n)).bind fun π => rom (unif _) (((scheme S b).euf fun pk => dice (A pk)).subst (fix S (fns (ofPerms π))))

theorem signerGame_eq {κ n} (fns : Selection.Cipher κ n → S.Others) :
    (signerGame S b A fns true).toReal = (Selection.icm fun E => S.probROM (fns E) (S.preGame (toPre S b A)) : ℚ) := by
  rw [Selection.icm, expect_real, cipher_eq]
  simp only [pre_rom, wins, Scheme.euf, ← Scheme.forge_subst]
  rw [mean_map, bind_toReal, signerGame]; rfl

/-- At most `q` calls of the hashes, `qc` calls of other functions that `p` selects, and `qs` signing queries. -/
def Counted (p : S.O.Q → Bool) (q qc qs : ℕ) : Prop := ∀ pk, (dice (A pk)).Cost (hashCalls S) q ∧
  (dice (A pk)).Cost (Sum.elim (fun q => (Scheme.Query.otherIn p q).toNat) fun _ => 0) qc ∧ (dice (A pk)).Cost signs qs

/-- MQOM with correlated trees. -/
theorem mqom_signer (seeded) (H : Mqom.Hashes .fast) : let S := Mqom.withOwner .fast seeded
    ∀ A (q qc qs : ℕ), Counted S A Mqom.Call.counts q qc qs → qs ≤ 2 ^ 64 →
    (signerGame S b A (Mqom.cipherIn H).fns true).toReal ≤
      (Selection.icm (fun E => S.probROM ((Mqom.cipherIn H).fns E) (S.nmaGame (S.nmaForger Mqom.sim (toPre S b A)))) +
        Mqom.advPgow H (Mqom.reduction 4 qs (S.distinguisher Mqom.sim (toPre S b A))) +
        (if seeded then 8 else 4) * (qc + 4352 * qs + 2 * 4288 + 26078 : ℕ) / 2 ^ 128 + qs / 2 ^ 111 + ((q + 3 * qs : ℕ) + qs) / 2 ^ 190 : ℚ) ∧
    ∀ pk, (Mqom.reduction 4 qs (S.distinguisher Mqom.sim (toPre S b A)) pk).AtMost Mqom.GuessQ.isGuess (8 * (qc + 4352 * qs + 2 * 4288 + 26078 + 26078 * qs)) := by
  intro S A q qc qs h hs
  rw [signerGame_eq, Rat.cast_le]
  exact Mqom.preBoundFast seeded H _ _ _ qs (toPre_bounded S b A q qs fun pk => ⟨(h pk).1, (h pk).2.2⟩)
    (toPre_calls S b _ 4352 (fun _ _ _ _ _ => Mqom.calls_encode (P := .fast) _ _ _ _) A qc qs fun pk => (h pk).2) hs

/-- MQOM with one tree and the compact table. -/
theorem mqomOne_signer (H : Mqom.Hashes .fast) : let S := MqomOne.compact .fast
    ∀ A (q qc qs : ℕ), Counted S A Mqom.Call.counts q qc qs → qs ≤ 2 ^ 64 →
    (signerGame S b A (Mqom.cipherIn H).fns true).toReal ≤
      (Selection.icm (fun E => S.probROM ((Mqom.cipherIn H).fns E) (S.nmaGame (S.nmaForger MqomOne.compactSim (toPre S b A)))) +
        8 * (qc + 61033 * qs + 2 * 4288 + 26111 : ℕ) / 2 ^ 128 + qs / 2 ^ 110 + ((q + 3 * qs : ℕ) + qs) / 2 ^ 190 : ℚ) := by
  intro S A q qc qs h hs
  rw [signerGame_eq, Rat.cast_le]
  exact MqomOne.compactPreBoundFast H _ _ _ qs (toPre_bounded S b A q qs fun pk => ⟨(h pk).1, (h pk).2.2⟩)
    (toPre_calls S b _ 61033 (fun _ _ _ _ _ => MqomOne.calls_compactEncode (P := .fast) _ _ _ _) A qc qs fun pk => (h pk).2) hs

end Games.N000008
