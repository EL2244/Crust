import OwnKey.Background.Blocks
import OwnKey.Background.KDM
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Noise.SearchToDecision
import Shared.Cryptography.Pseudorandom.LazyCircuits
import Shared.Probability.Triangular

/-! # A scheme that looks like LPN (Lemma 9.1)

Encrypt the bit b under the key X as (v, a, G(X, v) ⊕ ⟨a, X⟩ ⊕ b), with uniform strings `v` and `a`. For any "noise" G
that has a small circuit, this scheme is affine-KDM secure as soon as its key is hard to find. There are two reasons,
and both use that G does not read `a`.

* A test that tells encryptions of zero from random strings can be used to find X. This is the reduction from search to
  decision for LPN, by the Goldreich–Levin theorem, and the shared library proves it for arbitrary noise.
* Anyone can change `a` so as to add an affine function of the key to the message. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Fintype

variable {I V : Type} [Fintype I] [Bits V] [Finite V] [AddCommGroup V] {G : (I → F2) → V → F2} {s T Z : ℕ}

/-! ## The scheme -/

/-- A ciphertext consists of `v`, `a` and one more bit. The bits of `a`, like those of the key, are indexed by I. -/
abbrev Ciphertext (I V : Type) : Type := (V × (I → F2)) × F2

/-- The encryption of b under the key X, with the coins r = (v, a) (equation 4.2). -/
def encrypt (G : (I → F2) → V → F2) (X : I → F2) (b : F2) (r : V × (I → F2)) : Ciphertext I V :=
  (r, G X r.1 + r.2 ⬝ᵥ X + b)

theorem hasCirc_encrypt (size : HasCirc (Function.uncurry G) s) :
    HasCirc (fun p : (I → F2) × F2 × V × (I → F2) => encrypt G p.1 p.2.1 p.2.2) (s + 2 * card I + 2) := by
  have input := IsProj.id (α := (I → F2) × F2 × V × (I → F2))
  have noise := size.comp_proj (input.fst.prodMk input.snd.snd.fst)
  have parity := hasCirc_dotProduct_of_isProj input.snd.snd.snd input.fst
  exact (input.snd.snd.wiring.prodMk ((noise.add parity).add input.snd.fst.wiring)).mono (by simp)

/-- This scheme as a `SecretKeyScheme`, with keys, coins and ciphertexts written as strings. To decrypt, one encrypts
the last bit again with the same coins. -/
def parityScheme [LinearBits V] (size : HasCirc (Function.uncurry G) s) (fits : s + len V + 2 * card I + 2 ≤ T) :
    SecretKeyScheme T where
  keyLength := card I
  coins := len (V × (I → F2))
  ciphertextLength := len (Ciphertext I V)
  enc p := asString _ (encrypt G (p.1 ∘ equivFin I) p.2.1 ((asString _).symm p.2.2))
  dec p :=
    let c := (asString (Ciphertext I V)).symm p.2
    (encrypt G (p.1 ∘ equivFin I) c.2 c.1).2
  correct X b r := by simpa [encrypt] using LinearBits.add_add_cancel_left ..
  short := by simp; omega
  small :=
    have circuit := (hasCirc_encrypt size).mono (t := T) (by omega)
    have key : IsProj fun X : Str (card I) => X ∘ equivFin I := .pi fun i => .apply (equivFin I i)
    have c := (isRenaming_asString (Ciphertext I V)).proj_symm.comp (IsProj.id (α := Str (card I) × _)).snd
    ⟨(isRenaming_asString _).proj.comp_circ <| circuit.comp_proj <| (key.comp IsProj.id.fst).prodMk <|
        IsProj.id.snd.fst.prodMk ((isRenaming_asString _).proj_symm.comp IsProj.id.snd.snd),
      IsProj.id.snd.comp_circ (circuit.comp_proj ((key.comp IsProj.id.fst).prodMk (c.snd.prodMk c.fst)))⟩

/-! ## The two reasons -/

/-- No circuit of size Z finds a uniform key from Z encryptions of zero with probability above 1/Z. -/
def KeyIsHardToFind (G : (I → F2) → V → F2) (Z : ℕ) : Prop :=
  ∀ N ≤ Z, ∀ find : (Fin N → Ciphertext I V) → I → F2, HasCirc find Z →
    ((unif _).ex fun X => (unif (Fin N → V)).ex fun v => (unif (Fin N → I → F2)).pr fun a =>
      find (fun t => encrypt G X 0 (v t, a t)) = X) ≤ 1 / Z

/-- **Search to decision.** If the key is hard to find, then encryptions of zero look uniform. -/
theorem KeyIsHardToFind.zeros_look_random (hard : KeyIsHardToFind G (Z ^ 23)) (two_le : 2 ≤ Z) (short : card I ≤ Z)
    {N : ℕ} (few : N ≤ Z) : Pseudorandom ((unif _).bind fun X => (law (encrypt G X 0)).iid (Fin N)) Z (1 / Z) := by
  -- The shared library lists all the strings `v`, then the matrix of the strings `a`, and then the last bits.
  let regroup : (Fin N → V) × (Fin N → I → F2) × (Fin N → F2) ≃ (Fin N → Ciphertext I V) :=
    ⟨fun p t => ((p.1 t, p.2.1 t), p.2.2 t), fun c => (fun t => (c t).1.1, fun t => (c t).1.2, fun t => (c t).2),
      fun _ => rfl, fun _ => rfl⟩
  have there : IsProj regroup := by simp only [regroup, Equiv.coe_fn_mk]; fun_prop
  have back : IsProj regroup.symm := by simp only [regroup, Equiv.coe_fn_symm_mk]; fun_prop
  have search {find} (size : HasCirc find (Z ^ 23)) :=
    hard N (few.trans (Nat.le_self_pow (by omega) Z)) _ (size.comp_proj back)
  simp only [encrypt, add_zero, add_comm (G _ _), Nat.cast_pow] at search
  have decision := Noise.search_to_decision_pow (ρ := (unif (I → F2)).prod (unif (Fin N → V))) (z := Prod.snd)
    (s := Prod.fst) (e := fun ω t => G ω.1 (ω.2 t)) (fun _ => search) two_le (by simpa using few) short
  rw [Law.prod_map_snd, unif_prod_unif (Ξ := Fin N → V)] at decision
  have samples (X) : (law (encrypt G X 0)).iid (Fin N) =
      (unif (Fin N → V)).bind fun v => law fun (a : Fin N → I → F2) t => encrypt G X 0 (v t, a t) := by
    rw [Law.iid, ← law_pi_eq_pi, ← law_equiv (Equiv.arrowProdEquivProdArrow ..).symm, law_prod]
    rfl
  rw [Pseudorandom, ← law_bijective regroup.bijective]
  simp only [samples, encrypt, add_zero, add_comm (G _ _)]
  exact decision.map_proj there

/-- **Malleability.** Changing `a` and the last bit adds an affine function of the key to the message. -/
theorem encrypt_malleable (X a : I → F2) (b : F2) :
    (law fun r => encrypt G X 0 r + ((0, a), b)) = law (encrypt G X (a ⬝ᵥ X + b)) := by
  rw [← law_comp (law_add_right (0, a)) (encrypt G X _)]
  refine law_congr fun r => Prod.ext rfl ?_
  simp only [encrypt, Prod.snd_add, Prod.fst_add, add_zero, add_dotProduct]
  grind

/-! ## Together they give affine-KDM security -/

/-- An oracle that returns fresh samples under one key can be simulated from a list of samples. -/
theorem oracleIndist_of_samples {K Q R : Type} [Bits Q] [Faithful Q] [Finite Q] [Bits R] {keys : Law K} {μ : K → Law R}
    {ν : Law R} {ε : ℝ}
    (h : ∀ t ≤ Z, (keys.bind fun k => (μ k).iid (Fin t)) ≈[lazySize (len Q) (len R) Z, ε] ν.iid (Fin t)) :
    OracleIndist Z ε (keys.bind fun k => (μ k).iid Q) (ν.iid Q) := by
  intro D size
  obtain ⟨t, few, B, B_size, plays⟩ := size.exists_lazy
  have same (μ : Law R) : (μ.iid Q).pr (D · = 1) = (μ.iid (Fin t)).pr fun r => B ((), r) () = 1 :=
    congrArg (·.pr (· () = 1)) (plays μ ())
  simp only [Law.pr_bind, same]
  exact h t few _ ((IsProj.apply ()).comp_circ (B_size.comp_proj ((IsProj.const ()).prodMk .id)))

/-- In any scheme, let encryptions of zero look uniform, and let a known shift turn them into encryptions of g(X). A
shift keeps uniform strings uniform, so both oracles of the KDM game look like one with uniform answers. -/
theorem SecretKeyScheme.affineKDMSecure_of_malleable (S : SecretKeyScheme T) (two_le : 2 ≤ Z) (T_le : T ≤ Z)
    {shift : Affine S.keyLength → Str S.ciphertextLength} (free : IsProj shift)
    (malleable : ∀ X g, (law fun r => S.enc (X, 0, r) + shift g) = law fun r => S.enc (X, g.eval X, r))
    (random : ∀ t ≤ Z ^ 20,
      Pseudorandom ((unif _).bind fun X => (law fun r => S.enc (X, 0, r)).iid (Fin t)) (Z ^ 20) (1 / (Z ^ 20 : ℕ))) :
    S.AffineKDMSecure Z := by
  obtain ⟨short_key, -, short_ciphertext⟩ := S.short
  let Oracle := Affine S.keyLength × Str Z → Str S.ciphertextLength
  -- The oracle that encrypts zeros looks uniform.
  have zeros : OracleIndist (Z * T * (2 * T + 1)) (1 / (Z ^ 20 : ℕ)) (S.oracle Z fun _ _ => 0) (unif Oracle) := by
    have := short_key.trans T_le
    have := short_ciphertext.trans T_le
    rw [unif_fun]
    refine oracleIndist_of_samples fun t few => ?_
    rw [← unif_fun]
    refine Indist.mono (random t (few.trans (by monomial_bound two_le))) ?_ le_rfl
    simp only [lazySize, len_prod, len_fun, len_F2, card_fin]
    monomial_bound two_le
  -- Shifting the answers turns it into the other oracle, and leaves the uniform one as it is.
  let shifted (O : Oracle) : Oracle := fun query => O query + shift query.1
  have cheap : HasOracleCirc shifted (2 * T) := (HasOracleCirc.query.share (IsProj.id.snd.wiring.add
    (free.comp IsProj.id.fst.fst).wiring).hasOracleCirc).mono (by simp; omega)
  have real : (S.oracle Z fun _ _ => 0).map shifted = S.oracle Z fun g X => g.eval X := by
    simp only [oracle, Law.bind_eq, Law.bind_map, ← malleable]
    exact Law.bind_congr _ fun X =>
      (Law.pi_map (fun _ => law fun r => S.enc (X, 0, r)) fun (query : _ × Str Z) c => c + shift query.1).symm
  have uniform : (unif Oracle).map shifted = unif Oracle := law_add_right _
  have messages := zeros.map cheap le_rfl
  rw [real, uniform] at messages
  refine (messages.trans (zeros.symm.mono (Nat.le_mul_of_pos_right _ (by omega)) le_rfl)).mono le_rfl ?_
  have room : 2 * Z ≤ Z ^ 20 := by monomial_bound two_le
  calc _ ≤ 1 / (2 * Z : ℕ) + (1 / (2 * Z : ℕ) : ℝ) := by gcongr
    _ = _ := by push_cast; ring

/-- **Lemma 9.1.** If its key is hard to find, then the scheme is affine-KDM secure, with a polynomial loss. -/
theorem KeyIsHardToFind.affineKDMSecure [LinearBits V] (hard : KeyIsHardToFind G ((Z ^ 20) ^ 23))
    (size : HasCirc (Function.uncurry G) s) (fits : s + len V + 2 * card I + 2 ≤ T) (large : T ≤ Z) :
    (parityScheme size fits).AffineKDMSecure Z := by
  let write := asString (Ciphertext I V)
  have free : IsRenaming write := isRenaming_asString _
  have coins (f : V × (I → F2) → Str (len (Ciphertext I V))) := law_equiv (asString _).symm f
  have grows : Z ≤ Z ^ 20 := Nat.le_self_pow (by omega) Z
  refine SecretKeyScheme.affineKDMSecure_of_malleable _ (by omega) large
    (shift := fun g : Affine (card I) => write ((0, fun i => g.1 (equivFin I i)), g.2)) (free.proj.comp (by fun_prop))
    (fun (X : Str (card I)) (g : Affine (card I)) => ?_) fun t few => ?_
  · have malleable := law_comp_congr (encrypt_malleable (G := G) (X ∘ equivFin I) (g.1 ∘ equivFin I) g.2) write
    simp only [free.map_add, comp_equiv_dotProduct_comp_equiv] at malleable
    exact (coins _).trans (malleable.trans (coins _).symm)
  · have random := (hard.zeros_look_random (by omega) (by omega) few).map_proj (f := fun c i => write (c i))
      (.pi fun i => free.proj.comp (.apply i)) (law_pi_unif fun _ => law_bijective write.bijective)
    have written (X) : ((law (encrypt G X 0)).iid (Fin t)).map (fun c i => write (c i)) =
        (law fun r => write (encrypt G X 0 ((asString _).symm r))).iid (Fin t) := by
      rw [coins fun r => write (encrypt G X 0 r)]
      exact (Law.pi_map _ fun _ => write).symm
    rw [← law_restrict (equivFin I).injective] at random
    simp only [Law.bind_map, written] at random
    exact random

end OwnKey
