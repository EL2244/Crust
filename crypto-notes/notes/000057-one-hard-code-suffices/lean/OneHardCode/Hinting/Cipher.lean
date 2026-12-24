import OneHardCode.Hinting.Tree
import OneHardCode.Hinting.Rearranging

/-!
# A one-time cipher with affine encryption, and garbling with it

The coins of an encryption are a seed of the generator with its key. Once they are fixed, encrypting only adds the message to the
output and the cipher's key to the generator's key. So a reduction can encrypt for free. This cipher takes the place of the
paper's headers and keystreams (Lemma 13.2).

The garbling of an affine function is the paper's deferred encryption, from the proof of Proposition 13.11.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 K U V T : Type} [Fintype 𝒦] [AddCommGroup K] [Finite K] [AddCommGroup U] [Module F2 U] [Finite U]
  [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup T] [Module F2 T] {size leaves degree : ℕ} {ε : ℝ}

/-- A one-time cipher with keys `K`, messages `V` and ciphertexts `T`. Encryption is a random affine map of the key and the
message. -/
structure Cipher (K V T : Type) [AddCommGroup K] [Finite K] [AddCommGroup V] [AddCommGroup T] [Module F2 T]
    (size : ℕ) (ε : ℝ) where
  enc : Law (K × V → T)
  dec : T × K → V
  dummy : Law T
  short : dim T ≤ size
  ands : Ands dec size
  affine_enc : ∀ e ∈ enc.support, Affine e
  correct : ∀ e ∈ enc.support, ∀ ζ m, dec (e (ζ, m), ζ) = m
  hides : ∀ m, ((unif K).bind fun ζ => enc.map fun e => e (ζ, m)) ∼[ε] dummy

def Cipher.mono {size' : ℕ} {ε' : ℝ} (C : Cipher K V T size ε) (larger : size ≤ size') (le : ε ≤ ε') : Cipher K V T size' ε' :=
  ⟨C.enc, C.dec, C.dummy, C.short.trans larger, C.ands.mono larger, C.affine_enc, C.correct, fun m => (C.hides m).mono le⟩

/-- **A generator gives a cipher.** Decryption has the generator's degree in the key, and is additive in the message even with a
wrong key. -/
theorem Generator.cipher (G : Generator 𝒦 (Fin (dim V)) size leaves degree ε) :
    ∃ (T : Space) (C : Cipher (𝒦 → F2) V T (size + (card 𝒦 + dim V)) ε), (∀ t, Poly degree fun ζ => C.dec (t, ζ)) ∧
      ∀ e ∈ C.enc.support, ∀ ζ ζ' m, C.dec (e (ζ, m), ζ') = C.dec (e (ζ, 0), ζ') + m := by
  obtain ⟨W, stream, short, ands, -, poly, dummy, hides⟩ := G
  choose μ near holds using hides
  choose! key holds using holds
  -- A ciphertext is a seed that hides a uniform pad, the difference of the two keys, and the padded message.
  let enc := (unif V).bind fun pad => (μ (coords V pad)).map fun seed (p : (𝒦 → F2) × V) =>
    (seed, p.1 + key (coords V pad) seed, pad + p.2)
  let dec (p : (W × (𝒦 → F2) × V) × (𝒦 → F2)) : V := (coords V).symm (stream (p.1.1, p.2 + p.1.2.1)) + p.1.2.2
  have length : dim (W × (𝒦 → F2) × V) ≤ size + (card 𝒦 + dim V) := by simpa using short
  have gates : Ands dec (size + (card 𝒦 + dim V)) :=
    (((ands.pre fun p : (W × (𝒦 → F2) × V) × (𝒦 → F2) => (p.1.1, p.2 + p.1.2.1)).post fun y => (coords V).symm y).add
      (.affine fun p : (W × (𝒦 → F2) × V) × (𝒦 → F2) => p.1.2.2)).mono (by omega)
  have linear : ∀ e ∈ enc.support, Affine e := always_bind fun _ _ => always_map fun _ _ => by affine
  have correct : ∀ e ∈ enc.support, ∀ ζ m, dec (e (ζ, m), ζ) = m := always_bind fun pad _ => always_map fun seed mem ζ m => by
    simp only [dec, add_add_cancel_left, holds _ _ mem, LinearEquiv.symm_apply_apply]
  have secure (m) : ((unif _).bind fun ζ => enc.map fun e => e (ζ, m)) ∼[ε] dummy.prod (unif _) := by
    refine (Near.bind (unif V) fun pad _ =>
      (near (coords V pad)).process' (unif (𝒦 → F2)) fun seed ζ => (seed, ζ, pad + m)).congr ?_ ?_
    · refine ((unif V).bind_congr fun pad => Law.bind_congr _ fun seed =>
        (law_shift (key (coords V pad) seed) fun ζ => (seed, ζ, pad + m)).symm).trans ?_
      unfold enc
      rearrange
    · refine (bind_shift m fun pad => dummy.bind fun seed => law fun ζ : 𝒦 → F2 => (seed, ζ, pad)).trans ?_
      rearrange
  have low (t) : Poly degree fun ζ => dec (t, ζ) := .of_affine (bits := fun ζ => stream (t.1, ζ + t.2.1))
    (F := fun ζ => (coords V).symm (stream (t.1, ζ + t.2.1)) + t.2.2) (by affine) fun i => (poly t.1 i).translate _
  have adds : ∀ e ∈ enc.support, ∀ ζ ζ' m, dec (e (ζ, m), ζ') = dec (e (ζ, 0), ζ') + m :=
    always_bind fun _ _ => always_map fun _ _ _ _ _ => by simp only [dec, add_zero, add_assoc]
  exact ⟨.of F2 (W × (𝒦 → F2) × V), ⟨enc, dec, _, length, gates, linear, correct, secure⟩, low, adds⟩

/-! ## Garbling -/

/-- A long affine function is turned into a public box and short labels, which are affine too. The labels of `u` open the value at
`u` and nothing else. -/
structure Garbling (U V Labels B : Type) [AddCommGroup U] [AddCommGroup V] [AddCommGroup Labels] [AddCommGroup B] [Module F2 B]
    (size : ℕ) (ε : ℝ) where
  garble : (U → V) → Law ((U → Labels) × B)
  blank : U → Law (Labels × B)
  insert : V →+ B
  read : B × Labels × U → V
  short : dim B ≤ size
  ands : Ands read size
  affine_labels : ∀ f, ∀ g ∈ (garble f).support, Affine g.1
  opens : ∀ u, ∀ g ∈ (blank u).support, ∀ v, read (g.2 + insert v, g.1, u) = v
  hides : ∀ f, Affine f → ∀ u, ((garble f).map fun g => (g.1 u, g.2)) ∼[ε] (blank u).map fun g => (g.1, g.2 + insert (f u))

namespace Cipher
variable (C : Cipher K V T size ε)

/-- The coefficient of bit `i` in an affine function. -/
def slope (f : U → V) (i : Fin (dim U)) : V := f ((coords U).symm (Pi.single i 1)) - f 0

/-- A uniform key, with an encryption under it. -/
def keyed (m : V) : Law (K × T) := (unif K).bind fun ζ => C.enc.map fun e => (ζ, e (ζ, m))

/-- Share the function among the bits of its argument, and encrypt the two values of each share under two keys. -/
def garble (f : U → V) : Law ((U → Fin (dim U) → K) × (Fin (dim U) × F2 → T) × V) :=
  (unif (Fin (dim U) → V)).bind fun r => (Law.pi fun p : Fin (dim U) × F2 => C.keyed (r p.1 + p.2 • slope f p.1)).map fun c =>
    (fun u i => (c (i, coords U u i)).1, fun p => (c p).2, f 0 + ∑ i, r i)

/-- A share if `u` selects it, and a dummy otherwise. -/
def shareOrDummy (u : U) (r : Fin (dim U) → V) (p : Fin (dim U) × F2) : Law (K × T) :=
  if p.2 = coords U u p.1 then C.keyed (r p.1) else C.dummy.map fun t => (0, t)

/-- Labels for `u`, with a box that they open to zero. -/
def blank (u : U) : Law ((Fin (dim U) → K) × (Fin (dim U) × F2 → T) × V) :=
  (unif (Fin (dim U) → V)).bind fun r => (Law.pi (C.shareOrDummy u r)).map fun c =>
    (fun i => (c (i, coords U u i)).1, fun p => (c p).2, ∑ i, r i)

/-- Decrypt the selected shares and add them up. -/
def read (p : ((Fin (dim U) × F2 → T) × V) × (Fin (dim U) → K) × U) : V :=
  p.1.2 + ∑ i, C.dec (p.1.1 (i, coords U p.2.2 i), p.2.1 i)

omit [Module F2 V] [Finite V] in
theorem ands_read [Finite T] : Ands (C.read (U := U)) (3 * dim U * size) := by
  have all := (Ands.affine fun p : ((Fin (dim U) × F2 → T) × V) × (Fin (dim U) → K) × U => p.1.2).add (.sum Finset.univ fun i =>
    C.ands.comp ((ands_select (fun b (t : F2 → T) => t b) (fun p => coords U p.2.2 i) fun p b => p.1.1 (i, b)).pair
      (.affine fun p => p.2.1 i)))
  refine all.mono ?_
  simp only [dim_fun, Finset.card_univ, card_fin, ZMod.card]
  linarith [Nat.mul_le_mul_left (dim U) C.short]

theorem read_blank (u : U) : ∀ g ∈ (C.blank u).support, ∀ v, C.read (g.2 + (0, v), g.1, u) = v := by
  refine always_bind fun r _ => always_map fun c mem v => ?_
  have opens (m : V) : ∀ x ∈ (C.keyed m).support, C.dec (x.2, x.1) = m :=
    always_bind fun ζ _ => always_map fun e he => C.correct e he ζ m
  have share (i) := opens (r i) _ (by simpa only [shareOrDummy, ite_true] using Law.mem_support_pi.1 mem (i, coords U u i) :
    c (i, coords U u i) ∈ _)
  simp [read, share, add_add_cancel_middle]

/-- The shares that `u` does not select are under unused keys. Those that it selects are uniform, apart from their sum. -/
theorem garble_near_blank {f : U → V} (hf : Affine f) (u : U) :
    ((C.garble f).map fun g => (g.1 u, g.2)) ∼[dim U * 2 * ε] (C.blank u).map fun g => (g.1, g.2 + (0, f u)) := by
  have each (r : Fin (dim U) → V) (p : Fin (dim U) × F2) :
      ((C.keyed (r p.1 + p.2 • slope f p.1)).map fun c => (if p.2 = coords U u p.1 then c.1 else 0, c.2)) ∼[ε]
        C.shareOrDummy u (r + fun i => coords U u i • slope f i) p := by
    by_cases active : p.2 = coords U u p.1 <;> simp only [shareOrDummy, active, ite_true, ite_false]
    exacts [.of_eq (C.hides 0).nonneg rfl, (C.hides _).map fun t => ((0 : K), t)]
  refine ((Near.bind (unif _) fun r _ => (Near.pi (each r)).map fun c =>
    (fun i => (c (i, coords U u i)).1, fun p => (c p).2, f 0 + ∑ i, r i)).congr ?_ ?_).mono (by simp)
  · simp only [garble, Law.pi_map, Law.map_map, Law.bind_map, ite_true]
  · unfold blank
    flatten
    refine Eq.trans (Law.bind_congr _ fun r => ?_) (bind_shift (fun i => coords U u i • slope f i) _)
    refine (Law.pi _).map_congr fun c => Prod.ext rfl (Prod.ext (add_zero _).symm ?_)
    have expand : f u = f 0 + ∑ i, coords U u i • slope f i := hf.expand u
    change f 0 + ∑ i, r i = ∑ i, (r i + coords U u i • slope f i) + f u
    rw [expand, Finset.sum_add_distrib]
    cancel_pairs

include C in
/-- **A cipher gives a garbling,** with one key for each bit of the argument. -/
theorem garbling [Module F2 K] [Finite T] {size' : ℕ} {ε' : ℝ} (larger : 3 * dim U * size + dim V ≤ size')
    (le : dim U * 2 * ε ≤ ε') : Nonempty (Garbling U V (Fin (dim U) → K) ((Fin (dim U) × F2 → T) × V) size' ε') := .intro
  { garble := C.garble
    blank := C.blank
    insert := .inr _ _
    read := C.read
    short := by
      simp only [dim_prod, dim_fun, card_prod, card_fin, ZMod.card]
      linarith [Nat.mul_le_mul_left (dim U) C.short, Nat.zero_le (dim U * size)]
    ands := C.ands_read.mono (by omega)
    affine_labels := fun _ => always_bind fun _ _ => always_map fun c _ => .pi fun i =>
      AffineIn.map (f := fun u => coords U u i) (by affine) (affine_of_bit fun b => (c (i, b)).1)
    opens := C.read_blank
    hides := fun _ hf u => (C.garble_near_blank hf u).mono le }

end Cipher

/-! ## The tools -/

/-- What the constructions use: a cipher for messages of every length `z`, of size `c z` and error `z ε`. Its keys have one bit
for each element of `𝒦`. -/
structure Tools (𝒦 : Type) [Fintype 𝒦] (c : ℕ) (ε : ℝ) : Prop where
  large : 8 ≤ c
  copies : card 𝒦 * card 𝒦 ≤ c
  rare : card 𝒦 * (1 / 2 : ℝ) ^ card 𝒦 ≤ ε
  cipher : ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] (z : ℕ), dim V ≤ z → 0 < z →
    ∃ T : Space, Nonempty (Cipher (𝒦 → F2) V T (c * z) (z * ε))

theorem Tools.nonneg {c : ℕ} (h : Tools 𝒦 c ε) : 0 ≤ ε := le_trans (by positivity) h.rare

/-- A garbling of the affine functions from `w` bits to `z` bits. -/
theorem Tools.garbling {c w z : ℕ} (h : Tools 𝒦 c ε) (U V : Type) [AddCommGroup U] [Module F2 U] [Finite U] [AddCommGroup V]
    [Module F2 V] [Finite V] (hU : dim U ≤ w) (hV : dim V ≤ z) (hw : 0 < w) (hz : 0 < z) :
    ∃ B : Space, Nonempty (Garbling U V (Fin (dim U) → 𝒦 → F2) B (4 * w * (c * z)) (w * 2 * (z * ε))) := by
  obtain ⟨T, ⟨C⟩⟩ := h.cipher V z hV hz
  have := h.nonneg
  have : z ≤ w * (c * z) := (Nat.le_mul_of_pos_left z (by have := h.large; omega)).trans (Nat.le_mul_of_pos_left _ hw)
  exact ⟨.of F2 ((Fin (dim U) × F2 → T) × V), C.garbling (by nlinarith [Nat.mul_le_mul_right (c * z) hU]) (by gcongr)⟩

end OneHardCode.Hinting
