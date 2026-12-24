import PlantedXor.ChosenCiphertexts.Sealing
import PlantedXor.ChosenCiphertexts.Wrapping
import Shared.Probability.RandomLinear

/-!
# The encapsulation

A seed describes a sparse vector, and so a planted XOR in a public table `H`. The first bits of this XOR are the tag, and
the others are the session key. The seed itself is sealed under the tag. The tag is longer than the seed, so for almost all
`H` it determines the sparse vector, and with it the session key.
-/

noncomputable section
namespace PlantedXor.Shape
open Complexity Cryptography Finset

variable (S : Shape) {M : ℕ} (L : ℕ) (secret : Law (Str S.J)) (seed : Law S.Seed) (unpack : S.Seed → Str M)

/-- Keep only the secrets of the blocks that the tag `τ` does not select. -/
def puncture (Z : S.Trapdoors) (τ : S.Tag) : S.Trapdoors := fun p _ => Z p (τ p.1 + 1)

/-- A table of `M` strings, each as long as a tag and a session key of `L` bits, and the public rows. -/
abbrev PublicKey (M L : ℕ) : Type := (Fin M → S.Tag × Str L) × S.PublicRows
abbrev SecretKey (M L : ℕ) : Type := S.PublicKey M L × S.Trapdoors
abbrev KEM (M L : ℕ) : Type := TagKEM (S.PublicKey M L) (S.SecretKey M L) S.Tag S.Sealed (Str L)

/-- The encapsulation, with session keys of `L` bits. -/
def kem : S.KEM M L where
  gen := (unif (Fin M → S.Tag × Str L)).bind fun H => (S.keys secret).map fun k => ((H, k.1), (H, k.1), k.2)
  encap pk := seed.bind fun x =>
    let y := ∑ i, unpack x i • pk.1 i
    (S.sealSeed secret pk.2 y.1 x).map fun C => ((y.1, C), y.2)
  decap sk c := (S.openSeed sk.1.2 sk.2 c.1 c.2).bind fun x =>
    let y := ∑ i, unpack x i • sk.1.1 i
    if y.1 = c.1 then some y.2 else none
  puncture sk τ := (sk.1, S.puncture sk.2 τ)

/-- Another sparse vector that has a seed gives the same tag as that of `x`. -/
def Collides (x : S.Seed) (H : Fin M → S.Tag × Str L) : Prop :=
  ∃ x', unpack x' ≠ unpack x ∧ (∑ i, unpack x' i • H i).1 = (∑ i, unpack x i • H i).1

theorem pr_collides (x : S.Seed) : (unif _).pr (S.Collides L unpack x) ≤ 1 / 2 ^ S.t := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (S.t * S.t + S.t)) fun x' => ?_).trans_eq
    (by simp [field, pow_add])
  by_cases same : unpack x' = unpack x
  · simp [same]
  -- The difference of the two tags is uniform.
  have uniform := (law_comp (law_sum_smul (F := F2) (V := S.Tag × Str L) (sub_ne_zero.2 same)) Prod.fst).trans
    ((law_fst fun τ => τ).trans law_id)
  refine (Law.pr_mono _ fun H h => ?_).trans ((pr_eq_of_unif uniform 0).trans_le (by simp))
  simpa only [Pi.sub_apply, sub_smul, sum_sub_distrib, Prod.fst_sub, sub_eq_zero] using h.2

theorem pr_bind_le_of_imp {A B : Type} {μ : Law A} {f : A → Law B} {E : B → Prop} {F : A → Prop}
    (h : ∀ a, ∀ b ∈ (f a).support, E b → F a) : (μ.bind f).pr E ≤ μ.pr F := by
  classical
  rw [Law.pr_bind, Law.pr_eq]
  refine μ.ex_mono fun a => ?_
  split_ifs with holds
  exacts [Law.pr_le_one _ _, (Law.pr_eq_zero_iff.2 fun b mem => mt (h a b mem) holds).le]

variable {S secret}

theorem kem_sound (pos : 0 < S.t) (low : (4 * S.t + 2) * S.r < S.n) (light : ∀ z ∈ secret.support, hammingNorm z ≤ S.t)
    {k : ℕ} (le : k ≤ S.t) : (S.kem L secret seed unpack).Sound (1 / 2 ^ k) := by
  have opens {keys} (mem : keys ∈ (S.kem L secret seed unpack).gen.support) :
      ∃ H pk Z, keys = ((H, pk), (H, pk), Z) ∧ ∀ k b, S.Opens pk Z k b := by
    obtain ⟨H, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨keys, drawn, rfl⟩ := Law.mem_support_map.1 mem
    exact ⟨H, _, _, rfl, opens_of_mem_keys light drawn⟩
  refine ⟨fun _ mem c hc => ?_, fun _ mem τ c other => ?_, ?_⟩
  · obtain ⟨H, pk, Z, rfl, opens⟩ := opens mem
    obtain ⟨x, -, hc⟩ := Law.mem_support_bind.1 hc
    obtain ⟨C, hC, rfl⟩ := Law.mem_support_map.1 hc
    have read := (openSeed_eq_some low (opens ⟨0, Nat.add_pos_right _ pos⟩ _)).2 (valid_of_mem_sealSeed light hC)
    exact (congrArg (Option.bind · _) read).trans (ite_eq_left rfl)
  -- Another tag selects at least one block whose secrets have been kept.
  · obtain ⟨H, pk, Z, rfl, opens⟩ := opens mem
    obtain ⟨k, differ⟩ := Function.ne_iff.1 other
    have kept : S.Opens pk (S.puncture Z τ) k (c.1 k) := by
      rw [← F2.add_one_eq_of_ne differ]
      exact opens k (τ k + 1)
    exact congrArg (Option.bind · _) (Option.ext fun x =>
      (openSeed_eq_some (C := c.2) (x := x) low kept).trans (openSeed_eq_some low (opens k _)).symm)
  · refine le_trans ?_ ((seed.ex_le_const (S.pr_collides L unpack)).trans (one_div_pow_le_one_div_pow_of_le one_le_two le))
    have run : (S.kem L secret seed unpack).run = (unif (Fin M → S.Tag × Str L)).bind fun H => (S.keys secret).bind fun k =>
        seed.bind fun x => (S.sealSeed secret k.1 (∑ i, unpack x i • H i).1 x).map fun C =>
          (((H, k.1), (H, k.1), k.2), ((∑ i, unpack x i • H i).1, C), (∑ i, unpack x i • H i).2) := rfl
    simp only [run, Law.bind_comm (S.keys secret) seed]
    rw [Law.bind_comm, Law.pr_bind]
    refine seed.ex_mono fun x => pr_bind_le_of_imp fun H y mem ambiguous => ?_
    simp only [Law.mem_support_bind, Law.mem_support_map] at mem
    obtain ⟨keys, -, C, -, rfl⟩ := mem
    obtain ⟨C', key, opened, other⟩ := ambiguous
    simp only [kem, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at opened
    obtain ⟨x', -, tag, eq⟩ := opened
    exact ⟨x', fun same => other (by rw [← eq, same]), tag⟩

end PlantedXor.Shape
