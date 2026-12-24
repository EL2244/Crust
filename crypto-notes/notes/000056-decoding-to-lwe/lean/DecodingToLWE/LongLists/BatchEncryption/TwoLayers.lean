import DecodingToLWE.LongLists.BatchEncryption.RelatedSecrets
import DecodingToLWE.LongLists.Formulas

/-! # Encryption in two layers (Lemma 9.2, the scheme and its security)

The first layer encrypts one LPN secret `κ j` for each segment under the short key `x`. It has a linear symmetry: without
knowing `x`, anyone can add to each secret a linear function `h` of the code of its segment. The second layer encrypts the
message for the value `v` of segment `j` with the LPN secret `κ j + h (code v)`. So the key recovers the secret for its own
value. All other secrets differ from that one by a part of `h`, and their samples look uniform.

The paper has a single layer, in which the messages for the wrong values are hidden perfectly. With two layers the first needs to
encrypt only a few bits, and both assumptions on decoding share everything else. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable [Subroutines]

/-- An encryption of `g` vectors of length `n` under a key of `g` segments. Its sizes are at most `M`, its decryption has the
given depth, and it resists attacks of size `L`. -/
structure FirstLayer (g n depth M L : ℕ) where
  (Seg Z Ct : Type)
  [finiteSeg : Fintype Seg]
  [finiteZ : Fintype Z]
  [finiteCt : Finite Ct]
  [group : AddCommGroup Ct]
  [layout : Layout Ct]
  key : Law (Fin g → Seg)
  enc : (Fin g → Seg) → (Fin g → Fin n → 𝔽) → Law Ct
  dec : Ct → (Fin g → Seg) → Fin g → Fin n → 𝔽
  /-- The value of a segment as a binary vector. -/
  code : Seg → Z → 𝔽
  /-- Adding this to an encryption of zero gives an encryption of an affine function of the key. -/
  shift : (Z → Fin n → 𝔽) → (Fin g → Fin n → 𝔽) → Ct
  code_injective : Function.Injective code
  shift_enc : ∀ x h κ, (· + shift h κ) <$> enc x 0 = enc x (κ + fun j => ∑ z, code (x j) z • h z)
  short : #Seg ≤ M ∧ #Z ≤ M
  adds : ∀ B [Arith B 𝔽], Adds Ct B M
  shallow : ∀ j m, Shallow depth (dec · · j m)
  correct : ∀ x κ, 1 / 4 ≤ (enc x κ).pr (dec · x = κ)
  /-- An encryption of zero plays the part of the paper's encryption key. -/
  pseudorandom : Pseudodense (1 / 2) (key >>= (enc · 0)) (unif Ct) L

namespace FirstLayer
attribute [instance] finiteSeg finiteZ finiteCt group layout
variable {g n depth M L K a : ℕ} (F : FirstLayer g n depth M L) {R : Type} [Fintype R] (β : Law 𝔽)

variable (R) in
/-- A ciphertext has the first layer, and an LPN sample for each segment, each of its values and each bit of the message. -/
abbrev Both := F.Ct × Samples 𝔽 (Fin g × F.Seg × R) (Fin n)

/-- The paper's Enc. It encrypts the messages for all values, given only a first layer that encrypts zero. -/
def encryptAll (μ : F.Seg → Fin g → R → 𝔽) (zero : F.Ct) : Law (F.Both R) := do
  let h ← unif (F.Z → Fin n → 𝔽)
  let κ ← unif (Fin g → Fin n → 𝔽)
  let second ← lpnSamples β (fun _ => False) (fun i => κ i.1 + ∑ z, F.code i.2.1 z • h z) fun i => μ i.2.1 i.1 i.2.2
  pure (zero + F.shift h κ, second)

/-- What that looks like to the holder of the key `x`: the samples for the wrong values are uniform. -/
def encrypt (x : Fin g → F.Seg) (μ : Fin g → R → 𝔽) : Law (F.Both R) := do
  let κ ← unif (Fin g → Fin n → 𝔽)
  let first ← F.enc x κ
  let second ← lpnSamples β (fun i => i.2.1 ≠ x i.1) (fun i => κ i.1) fun i => μ i.1 i.2.2
  pure (first, second)

/-- A real first layer reveals only the secrets for the true values, and these are independent of `h`. -/
theorem encryptAll_real (μ : F.Seg → Fin g → R → 𝔽) (x : Fin g → F.Seg) : F.enc x 0 >>= F.encryptAll β μ = (do
    let κ ← unif (Fin g → Fin n → 𝔽)
    let first ← F.enc x κ
    let second ← unif (F.Z → Fin n → 𝔽) >>= fun h => lpnSamples β (fun _ => False)
      (fun i => κ i.1 + ∑ z, (F.code i.2.1 - F.code (x i.1)) z • h z) fun i => μ i.2.1 i.1 i.2.2
    pure (first, second)) := ext_ex fun f => by
  simp only [encryptAll, ex_bind, ex_pure, ex_comm _ (unif (F.Z → Fin n → 𝔽))]
  refine ex_congr fun h => (ex_comm _ _ _).trans ?_
  refine Eq.trans (ex_congr fun κ => ?_) (ex_unif_add (fun j => ∑ z, F.code (x j) z • h z) _)
  rw [← F.shift_enc, ex_map]
  simp only [Pi.add_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, add_add_sub_cancel]

/-- A uniform first layer says nothing about `κ`. -/
theorem encryptAll_uniform (μ : F.Seg → Fin g → R → 𝔽) : unif F.Ct >>= F.encryptAll β μ = (do
    let h ← unif (F.Z → Fin n → 𝔽)
    let first ← unif F.Ct
    let second ← unif (Fin g → Fin n → 𝔽) >>= fun κ => lpnSamples β (fun _ => False)
      (fun i => ∑ z, F.code i.2.1 z • h z + ∑ j, (if j = i.1 then (1 : 𝔽) else 0) • κ j) fun i => μ i.2.1 i.1 i.2.2
    pure (first, second)) := ext_ex fun f => by
  simp only [encryptAll, ex_bind, ex_pure, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq']
  refine (ex_comm _ _ _).trans (ex_congr fun h => (ex_comm _ _ _).trans (Eq.trans (ex_congr fun κ => ?_) (ex_comm _ _ _)))
  simp only [add_comm (κ _)]
  exact Eq.trans (by rfl) (ex_unif_add (F.shift h κ) _)

/-- **Security.** If LPN is hard, then the scheme hides its messages as well as the first layer hides a zero. -/
theorem secure {β : Law 𝔽}
    (lpn : ProgramHard (uniformEquations 𝔽 (Fin g × F.Seg × R) (Fin n) (iid β _)).adv (K ^ (a + 70))) (two : 2 ≤ K) (hg : g ≤ K)
    (hn : n ≤ K) (hM : M ≤ K) (hR : #R ≤ K ^ 10) (hL : K ^ (a + 70) ≤ L) (μ : F.Seg → Fin g → R → 𝔽) :
    Pseudodense (1 / 2) (F.key >>= fun x => F.encrypt β x fun j => μ (x j) j) (unif _) (K ^ a) := by
  have := Gates.bits (L := K ^ 2) (by poly)
  have adds := (F.adds (gates (K ^ 2))).le hM
  have := adds.size
  have := F.short.1.trans hM
  have beside (first : F.Ct) {ρ ρ' : Law (Samples 𝔽 (Fin g × F.Seg × R) (Fin n))} (h : Alike ρ ρ' (K ^ (a + 10))) :
      Alike (ρ >>= fun second => pure (first, second)) (ρ' >>= fun second => pure (first, second)) (K ^ (a + 2)) :=
    h.image (c := 2) two (Prog.le (Fn.const.pair Fn.id) (by poly)) (by omega)
  have real (x) : Alike (F.enc x 0 >>= F.encryptAll β μ) (F.encrypt β x fun j => μ (x j) j) (K ^ (a + 2)) := by
    rw [encryptAll_real]
    refine .mixture _ fun κ => .mixture _ fun first => beside first <|
      (related_secrets lpn two (by poly) (by rwa [Fintype.card_fin]) (F.short.2.trans hM) (by omega) _ _ _).congr rfl ?_
    have wrong (i : Fin g × F.Seg × R) : F.code i.2.1 - F.code (x i.1) ≠ 0 ↔ i.2.1 ≠ x i.1 :=
      sub_ne_zero.trans F.code_injective.ne_iff
    exact lpnSamples_congr wrong fun i right => ⟨rfl, by rw [not_not.1 (mt (wrong i).2 right)]⟩
  have uniform : Alike (unif F.Ct >>= F.encryptAll β μ) (unif _) (K ^ (a + 2)) := by
    rw [encryptAll_uniform, ← bind_const (unif (F.Z → Fin n → 𝔽)) (unif (F.Both R)), ← joint_unif]
    refine .mixture _ fun h => .mixture _ fun first => beside first <|
      (related_secrets lpn two (by poly) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) (by omega) _ _ _).congr rfl ?_
    exact lpnSamples_all (fun i => Function.ne_iff.2 ⟨i.1, by simp⟩) _ _
  -- The reduction draws an encryption with the first layer 0, and adds its input.
  have efficient : Prog (gates (K ^ 2)) (F.encryptAll β μ) (K ^ 30) := by
    refine Prog.congr (f := fun zero => F.encryptAll β μ 0 >>= fun ct => pure (zero + ct.1, ct.2)) ?_
      fun zero => ext_ex fun f => ?_
    · wire [adds.add]; sized
    · simp only [encryptAll, ex_bind, ex_pure, zero_add]
  have middle := F.pseudorandom.mono (Nat.pow_pos (by omega)) hL |>.bind (a := a + 2) two efficient (by omega)
  rw [bind_assoc] at middle
  exact ((Alike.mixture F.key real).symm.pseudodense.chain middle (uniform.mono (Nat.pow_pos (by omega)) (by poly)) two
    (by norm_num)).less_dense (mul_one _).ge

end FirstLayer
end DecodingToLWE
