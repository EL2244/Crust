import LpnObfuscation.General.Shallow

/-! # A shallow cipher is a generalized weak PRF

Three XORs asks for a function with a uniform key, while the key of our cipher is drawn together with its ciphertexts. So
the uniform key serves as a one-time pad for ours. An evaluation point consists of the padded key and one ciphertext, and
the function removes the pad and decrypts. Unlike those of `LpnObfuscation.HasShallowCipher`, our ciphertexts need not look
uniform. -/

noncomputable section
namespace NoisyXor.Shallow
open Complexity Cryptography Bridges LpnObfuscation

variable {G : GateSet} {Ω X Y : Type} [Bits X] [Bits Y] [Finite Y] [Nonempty Y] {S : ℕ} {ε δ : ℝ}

/-- Given the view, the message looks uniform. -/
def Conceals (G : GateSet) (S : ℕ) (ε : ℝ) (coins : Law Ω) (view : Ω → X) (message : Ω → Y) : Prop :=
  (coins.map fun ω => (view ω, message ω)) ≈[G; S, ε] (coins.map view).prod (unif Y)

namespace Conceals
variable {coins : Law Ω} {view : Ω → X} {message message' : Ω → Y}

theorem of_rarely_ne (h : Conceals G S ε coins view message) (rare : (coins.pr fun ω => message' ω ≠ message ω) ≤ δ) :
    Conceals G S (δ + ε) coins view message' :=
  ((close_map_map coins (fun ω => (view ω, message' ω)) fun ω => (view ω, message ω)).mono
    ((coins.pr_mono fun _ ne eq => ne (congrArg _ eq)).trans rare)).indistWith.trans h

theorem rename {Z : Type} [Bits Z] [Finite Z] [Nonempty Z] (h : Conceals G S ε coins view message) {e : Y → Z}
    (wires : IsProj e) (bijective : Function.Bijective e) : Conceals G S ε coins view fun ω => e (message ω) := by
  rw [Conceals, ← law_bijective bijective]
  exact IndistWith.map_proj h (f := fun p => (p.1, e p.2)) (IsProj.id.fst.prodMk (wires.comp IsProj.id.snd))

/-- Three XORs draws everything from uniform coins. The probabilities can be rounded to such coins as finely as we like. -/
theorem exists_uniform_coins (h : Conceals G S ε coins view message) (L : ℕ) :
    ∃ (r : ℕ) (draw : Fin (r + 1) → Ω), Conceals G S (ε + 1 / 2 ^ L) (law draw) view message := by
  obtain ⟨draw, -, close⟩ := coins.exists_law_close (Fin (coins.support.card * 2 ^ (L + 1) + 1))
  have rounded : Close (1 / 2 ^ (L + 1)) (law draw) coins := close.mono <| by
    rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  refine ⟨_, draw, (((rounded.map _).indistWith.trans h).trans
    ((rounded.symm.map view).prod (.refl _)).indistWith).mono le_rfl (le_of_eq ?_)⟩
  rw [pow_succ]
  field_simp
  ring

end Conceals

variable {K C A : Type} [AddCommGroup K] [Bits K] [LinearBits K] [Finite K]
  [AddCommGroup C] [Bits C] [LinearBits C] [Finite C] [Finite A] {n w s d L : ℕ}

/-- A key and one ciphertext for each address are drawn together. If decryption is a small and shallow formula, and the
decryptions look uniform given the ciphertexts, then there is a shallow generalized weak PRF (Definition 7.1). -/
theorem weakPrf_of_cipher (address : Fin (2 ^ (4 * n + 3)) ≃ A) {coins : Law Ω} {key : Ω → K} {text : Ω → A → C}
    {decrypt : K × C → F2} (formula : HasFormula decrypt s d) (size : 4 * s ≤ 2 ^ w) (short : len K + len C ≤ 2 ^ w)
    (secure : Conceals G (2 ^ L) (1 / 2 ^ (L + 1)) coins text fun ω a => decrypt (key ω, text ω a)) :
    Quoted.ShallowWeakPrf G n w d L := by
  let M := 2 ^ (4 * n + 3)
  obtain ⟨r, draw, secure⟩ := (secure.rename (e := fun y i => y (address i)) (by fun_prop)
    (address.symm.arrowCongr (.refl F2)).bijective).exists_uniform_coins (L + 1)
  rw [show (1 / 2 ^ (L + 1) + 1 / 2 ^ (L + 1) : ℝ) = 1 / 2 ^ L by rw [pow_succ]; field_simp; norm_num] at secure
  obtain ⟨eK, hK⟩ := exists_isRenaming K
  obtain ⟨eP, hP⟩ := exists_isRenaming (K × C)
  let f := unpadAndDecrypt decrypt eK.symm eP.symm
  have shallow : HasFormula f (s * 2) d := formula.unpadAndDecrypt hK.proj_symm hP.proj_symm
  let point (ρ : Fin (r + 1)) (k : Str (len K)) (i : Fin M) := eP (key (draw ρ) + eK.symm k, text (draw ρ) (address i))
  have decrypts (ρ k i) : f (ThreeXors.append k (point ρ k i)) = decrypt (key (draw ρ), text (draw ρ) (address i)) :=
    (congrArg f (append_eq ..)).trans (unpadAndDecrypt_append decrypt eK.symm eP.symm ..)
  refine ⟨len K, len (K × C), f, by omega, by rwa [len_prod], shallow.exists_level (by omega),
    shallow.hasProgram (by omega), r, point, fun ρ i => ?_, ?_⟩
  · exact one_local (H := (point ρ · i)) (hP.proj.isShift.comp ((hK.proj_symm.isShift.const_add _).prodMk (.const _)))
  -- The padded key is uniform and independent of everything else.
  have padded := (congrArg₂ (IndistWith G _ _)
    (law_padded_key eK.symm (fun ρ => key (draw ρ))
      fun ρ => (text (draw ρ), fun i => decrypt (key (draw ρ), text (draw ρ) (address i))))
    ((law_padded_key eK.symm (fun q : Fin (r + 1) × Str M => key (draw q.1)) fun q => (text (draw q.1), q.2)).trans
      (congrArg _ (law_pair (fun ρ => text (draw ρ)) fun y : Str M => y)))).mpr (IndistWith.prod_right (unif K) secure)
  rw [law_right_comm] at padded
  have written : IsProj fun v : K × (A → C) × Str M =>
      Sum.elim (fun q : Fin M × Fin (len (K × C)) => eP (v.1, v.2.1 (address q.1)) q.2) v.2.2 :=
    .sumElim (.pi fun q => (IsProj.apply q.2).comp (hP.proj.comp (by fun_prop))) (by fun_prop)
  have uniform := (describes_finRange (r + 1)).pairs_unif (describes_bits (len K))
  refine (Quoted.ind_iff uniform (uniform.pairs_unif (describes_bits M)) _ _ _).2 ?_
  rw [Quoted.inv_eq]
  refine (congrArg₂ (IndistWith G _ _) (law_congr fun q => ?_) rfl).mp (padded.map_proj written)
  exact congrArg (Sum.elim _) (funext fun i => (decrypts q.1 q.2 i).symm)

end NoisyXor.Shallow
