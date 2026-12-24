import BlockCiphers.SchemeSecurity.HintProblem.BlocksFromDealer
import BlockCiphers.ShortWitnesses.Summation.EncodingsOfDegreeThree
import CircuitMinimization.Sums.Cipher
import CircuitMinimization.Sums.Generator
import Foundations.Bits.Renaming
import Foundations.Program.Universal

/-! # The generator as a cipher

The key of the generator is not uniform, and its seed may depend on it. To encrypt under a key k of our own, we take a fresh sample
of the generator and publish its seed, the sum of its key and k, and the message masked by its outputs. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

variable {lam t L : ℕ} (G : Generator lam t L)

/-- The outputs stay pseudorandom when the key, masked by a uniform one, is published too. -/
theorem pseudorandom_with_header {I : Type} [Fintype I] {r : I → Fin (2 ^ L)} (distinct : Function.Injective r) :
    (law fun p : G.Ω × V lam => ((p.2 + G.key p.1, G.seed p.1), fun i => G.output (r i) (G.key p.1, G.seed p.1 (r i))))
      ≈[2 ^ L, 1 / 2 ^ L] law fun p : (G.Ω × V lam) × (I → F2) => ((p.1.2 + G.key p.1.1, G.seed p.1.1), p.2) := by
  have h := Indist.shift_advice G.random (Ξ := V lam) (Φ := fun k v => ((k, v.1), fun i => v.2 (r i))) fun _ => by fun_prop
  have masked : (law fun p : G.Ω × V lam => (p.2 + G.key p.1, p.1)) = unif _ :=
    law_bijective (Equiv.bijective ⟨_, fun p => (p.2, p.1 + G.key p.2), fun p => by simp [LinearBits.add_add_cancel_right],
      fun p => by simp [LinearBits.add_add_cancel_right]⟩)
  rw [← law_comp masked] at h
  refine (h.trans (Indist.of_eq ?_)).mono le_rfl (add_zero _).le
  rw [← law_equiv (Equiv.prodAssoc ..)]
  exact (law_comp_snd (fun _ => law_restrict (Ω := F2) distinct)
    fun p : (V lam × G.Ω) × (I → F2) => ((p.1.1, G.seed p.1.2), p.2)).trans
      (law_comp_fst (fun _ => masked) fun p : (V lam × G.Ω) × (I → F2) => ((p.1.1, G.seed p.1.2), p.2)).symm

/-- The output that masks each bit of a message. They are distinct if there are enough outputs. -/
def slot (L : ℕ) (A : Str) (j : Idx A) : Fin (2 ^ L) :=
  ⟨Fintype.equivFin (Idx A) j % 2 ^ L, Nat.mod_lt _ (Nat.two_pow_pos L)⟩

theorem slot_injective {A : Str} (short : len A ≤ 2 ^ L) : Function.Injective (slot L A) := fun i j h => by
  have small (j : Idx A) := Nat.mod_eq_of_lt ((Fintype.equivFin (Idx A) j).2.trans_le (card_idx.trans_le short))
  exact (Fintype.equivFin _).injective (Fin.ext ((small i).symm.trans ((congrArg Fin.val h).trans (small j))))

def decrypt (A : Str) (v : V lam × (V lam × (Idx A → V t)) × (Idx A → F2)) : A :=
  ofBits A id fun j => G.output (slot L A j) (v.1 + v.2.1.1, v.2.1.2 j) + v.2.2 j

theorem local_decrypt (A : Str) : LocalCirc (decrypt G A) (t + lam + 1) := by
  refine (isProj_ofBits id).comp_local (.pi fun j => HasCirc.localCirc ?_)
  have free {β : Type} [Bits β] {f : V lam × (V lam × (Idx A → V t)) × (Idx A → F2) → β} (h : IsProj f) := h.hasCirc (s := 0)
  exact (((G.circuit _).comp (((free (f := (·.1)) (by fun_prop)).add (free (f := (·.2.1.1)) (by fun_prop))).prodMk
    (free (f := (·.2.1.2 j)) (by fun_prop)))).add (free (f := (·.2.2 j)) (by fun_prop))).mono (by simp)

def encryption {S : ℕ} (hS : S ≤ 2 ^ L) (A : Str) : Encryption lam S (1 / 2 ^ L) A ((t + lam + 1) * (len A + 1)) where
  Ct := .of ((V lam × (Idx A → V t)) × (Idx A → F2))
  Ω := G.Ω
  enc ω v := ((v.1 + G.key ω, fun j => G.seed ω (slot L A j)),
    fun j => G.output (slot L A j) (G.key ω, G.seed ω (slot L A j)) + bit j v.2)
  dec := decrypt G A
  shift ω := .prodMk (by fun_prop) (.pi fun j => .const_add _ (IsProj.isShift (by fun_prop)))
  correct ω k a := Faithful.inj (funext fun j => by
    simp only [decrypt, LinearBits.add_add_cancel_left]
    exact bit_ofBits ..)
  short := by simp only [len_prod, len_fun, len_F2, card_idx, Fintype.card_fin]; nlinarith
  circuit := (local_decrypt G A).hasCirc.mono (by nlinarith)
  secure a a' := by
    rcases Nat.eq_zero_or_pos (len A) with empty | pos
    · obtain rfl : a = a' := Faithful.inj (funext fun j => absurd (Fintype.card_pos_iff.2 ⟨j⟩) (by rw [card_idx]; omega))
      exact (Indist.refl _).mono le_rfl (by positivity)
    have cost : len A + 1 ≤ (t + lam + 1) * (len A + 1) := Nat.le_mul_of_pos_left _ (by omega)
    rcases le_or_gt (len A) (2 ^ L) with short | long
    · -- Either message is masked by a string that looks uniform.
      have uniform (a : A) := Indist.map_shift (pseudorandom_with_header G (slot_injective short))
        (f := fun v => ((v.1.1, fun j => v.1.2 (slot L A j)), v.2 + bits a)) (by fun_prop)
      simp only [law_map] at uniform
      have same (a : A) := law_comp_snd (fun _ => law_add_right (bits a))
        fun p : (G.Ω × V lam) × (Idx A → F2) => ((p.1.2 + G.key p.1.1, fun j => G.seed p.1.1 (slot L A j)), p.2)
      refine (((uniform a).trans (Indist.of_eq ((same a).trans (same a').symm))).trans (uniform a').symm).mono hS ?_
      rw [add_zero, ← two_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ (t + lam + 1) * (len A + 1))) (by positivity)
    · -- For a message longer than the output, the bound on the advantage is above 1.
      refine (close_one _ _).indist.mono le_rfl ?_
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 ^ L ≤ (t + lam + 1) * (len A + 1))

/-- The cipher that a generator provides. -/
def cipher {S : ℕ} (hS : S ≤ 2 ^ L) (long : 24 ≤ lam) (longer : lam * 2 ^ L ≤ 2 ^ lam) : Cipher where
  lam := lam
  t := t + lam + 1
  S := S
  ε := 1 / 2 ^ L
  on := encryption G hS
  local_dec := local_decrypt G
  long_keys := long
  lam_le := by omega
  rarely_guessed := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast longer

/-! ## Decryption by a branching program

The shares of a local sum evaluate the first lam^4 outputs under a randomized encoding of degree three. For this, one branching program
must compute all of them. We take the universal one, and publish the program of each output with its header. -/

/-- What is published for one output: the masked key, the seed, and the description of a program. -/
abbrev Header (lam t : ℕ) : Type := (V lam × V t) × (WIdx t (Idx (V lam × V t)) → F2)

theorem encodable {S y : ℕ} (G : Generator lam t L) (long : 24 ≤ lam) (lam_le : lam ≤ y) (t_le : t ≤ y) (level : L ≤ lam)
    (room : (S + 1) * y ^ 14 ≤ 2 ^ L) : Kdm.Gen' lam S (1 / 2 ^ L) (y ^ 25) := by
  have big : 24 ≤ y := long.trans lam_le
  obtain ⟨e, numbered⟩ := exists_isRenaming (Header lam t)
  have short : len (Header lam t) + 2 ≤ y ^ 4 := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, card_idx]
    monomial_bound big
  have enough : lam ^ 4 ≤ 2 ^ L := le_trans (le_trans (by monomial_bound big) (Nat.le_mul_of_pos_left (y ^ 14) S.succ_pos)) room
  choose program computes using fun r : Fin (lam ^ 4) => hasProg_iff_univ.1 (G.program (r.castLE enough) r.2)
  let f (k : V lam) (v : V (len (Header lam t))) : F2 := univProg t (e.symm v).2 (bits (k + (e.symm v).1.1, (e.symm v).1.2))
  let publish (v : V lam × (Fin (2 ^ L) → V t)) (r : Fin (lam ^ 4)) := e ((v.1, v.2 (r.castLE enough)), program r)
  have free : IsProj publish := .pi fun r => numbered.proj.comp (by fun_prop)
  refine ⟨⟨_, f, ⟨G.Ω, inferInstance, inferInstance, fun ω k => publish (k + G.key ω, G.seed ω),
    fun ω => free.isShift.comp (by fun_prop), ?_⟩, ?_⟩, ?_, long, Nat.one_le_pow _ _ (by omega)⟩
  · have := Indist.map_proj (pseudorandom_with_header G (Fin.castLE_injective enough)) (f := fun v => (publish v.1, v.2))
      ((free.comp IsProj.id.fst).prodMk IsProj.id.snd)
    rw [law_map, law_map] at this
    simp only [f, publish, Equiv.symm_apply_apply, LinearBits.add_add_cancel_left, ← computes]
    refine this.mono (le_trans ?_ room) le_rfl
    rw [mul_comm (S + 1)]
    monomial_bound big
  · have header : IsAffine fun p : (F2 × V (len (Header lam t))) × V lam => e.symm p.1.2 :=
      (numbered.proj_symm.comp IsProj.id.fst.snd).isAffine
    have := (IsAffine.id.fst.fst.hasProg).add ((hasProg_univProg t (Idx (V lam × V t))).comp_affine
      (header.snd.prodMk ((IsProj.bits IsProj.id).isAffine.comp ((IsAffine.id.snd.add header.fst.fst).prodMk header.fst.snd))))
    refine this.hasEnc.mono ((Nat.pow_le_pow_left (show _ ≤ y ^ 5 from ?_) 5).trans (pow_mul y 5 5).ge)
    simp only [card_idx, len_prod, len_fun, len_F2, Fintype.card_fin]
    monomial_bound big
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two level)

end CircuitMinimization.Sums
