import QuantumMerkle.Time.Sizes
import QuantumMerkle.Time.Access

/-!
# Computing with labels

The field is `F₂[x]` modulo the polynomial from the sieve, and an entry is cut into `k + d - 1` words of `ℓ` bits, which are
the coefficients of its affine functions. With these two choices the label of a tuple takes polylogarithmic time.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity Complexity.WordRAM Cryptography

/-! ## The two choices -/

section
variable {ℓ : ℕ} {K : Type}

/-- Word number `q` of an entry. -/
def word (σ : Entry ℓ) (q : ℕ) : Str ℓ := fun i => if lt : ℓ * q + i < entryBits ℓ then σ ⟨ℓ * q + i, lt⟩ else 0

/-- The function `f_h` has `2 ^ h + 1` coefficients, which follow the `2 ^ h + h - 1` of the earlier functions. -/
def readCoefficients (ofDigits : Str ℓ → K) (σ : Entry ℓ) (h : Fin (depth ℓ)) : K × (Fin (2 ^ h.val) → K) :=
  (ofDigits (word σ (2 ^ h.val + h - 1)), fun j => ofDigits (word σ (2 ^ h.val + h + j)))

theorem readCoefficients_bijective [Fintype K] (ofDigits : Str ℓ ≃ K) : Function.Bijective (readCoefficients ofDigits) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun σ τ eq => ?_, ?_⟩
  · have words (d : ℕ) (le : d ≤ depth ℓ) : ∀ q < 2 ^ d + d - 1, word σ q = word τ q := by
      induction d with
      | zero => nofun
      | succ d ih =>
        intro q lt
        obtain ⟨constant, linear⟩ := Prod.ext_iff.1 (congrFun eq ⟨d, le⟩)
        rcases lt_trichotomy q (2 ^ d + d - 1) with before | rfl | after
        · exact ih (by omega) q before
        · exact ofDigits.injective constant
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ d + d ≤ q by omega)
          exact ofDigits.injective (congrFun linear ⟨j, show j < 2 ^ d by omega⟩)
    funext (i : Fin (_ * ℓ))
    have lt : i.val < entryBits ℓ := i.2
    have same := congrFun (words _ le_rfl _ i.divNat.2) i.modNat
    simp only [word, Fin.divNat, Fin.modNat, Nat.div_add_mod, dite_eq_left lt] at same
    exact same
  · have count (d : ℕ) : ∑ h : Fin d, (2 ^ h.val + 1) = 2 ^ d + d - 1 := by
      induction d with
      | zero => rfl
      | succ d ih =>
        have := d.two_pow_pos
        simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, ih, Fin.val_last]
        omega
    have card : Fintype.card K = 2 ^ ℓ := by simpa using Fintype.card_congr ofDigits.symm
    rw [card_entry, entryBits, pow_mul', ← count, ← Finset.prod_pow_eq_pow_sum, Fintype.card_pi]
    simp [card, pow_succ']

/-- A setup whose field operations and coefficients can be computed from bits. -/
structure Representation (ℓ : ℕ) where
  setup : Setup ℓ
  ofDigits : Str ℓ ≃+ setup.Label
  ofDigits_mul : ∀ u v, ofDigits (mulCoordinates (bin ℓ (modulus ℓ)) u v) = ofDigits u * ofDigits v
  coefficients_eq : ∀ σ, setup.coefficients σ = readCoefficients ofDigits σ

theorem nonempty_representation (pos : 0 < ℓ) : Nonempty (Representation ℓ) := by
  have : Fact (Irreducible (monicWith (bin ℓ (modulus ℓ)))) := ⟨(modulus_spec pos).2⟩
  let K := AdjoinRoot (monicWith (bin ℓ (modulus ℓ)))
  let ofDigits : Str ℓ ≃+ K := .ofBijective _ (ofCoordinates_bijective (bin ℓ (modulus ℓ)))
  let _ : Fintype K := .ofEquiv _ ofDigits.toEquiv
  exact ⟨{
    setup :=
      { Label := K
        card_label := by simpa using Fintype.card_congr ofDigits.toEquiv.symm
        coefficients := .ofBijective _ (readCoefficients_bijective ofDigits.toEquiv) }
    ofDigits
    ofDigits_mul := ofCoordinates_mul (θ := AdjoinRoot.root _) (by simp)
    coefficients_eq := fun _ => rfl }⟩

end

namespace Size
variable (p : Size)

def representation : Representation p.ℓ := (nonempty_representation (Nat.zero_lt_of_lt p.large)).some

/-- The setup that the programs use. -/
def setup : Setup p.ℓ := p.representation.setup

/-- The label with the given coordinates. -/
def ofDigits : Str p.ℓ ≃+ p.setup.Label := p.representation.ofDigits

/-- The labels are numbered from `0` to `m - 1`. -/
def nthLabel : Fin (2 ^ p.ℓ) ≃ p.setup.Label := (binEquiv p.ℓ).trans p.ofDigits.toEquiv

/-- A label is stored as its number. -/
instance : Scalar p.setup.Label := ⟨fun x => p.nthLabel.symm x, Fin.val_injective.comp p.nthLabel.symm.injective⟩

end Size

/-! ## The operations -/

variable {Γ : Type} [Stored Γ] {p : Γ → Size} {x y : ∀ a, (p a).setup.Label} {n h : Γ → ℕ} {β : Γ → Type}
  [∀ a, Probe (β a)]

theorem quick_nthLabel {i : ∀ a, Fin (2 ^ (p a).ℓ)} (hi : Quick i) : Quick fun a => (p a).nthLabel (i a) :=
  hi.ofToNat fun a => congrArg Fin.val ((p a).nthLabel.symm_apply_apply _)

private theorem quick_transpose {A : ∀ a, Fin (n a) → Str (h a)} (hA : Quick A) :
    Quick fun z : Σ z : Σ a, Fin (h a), Fin (n z.1) => A z.1.1 z.2 z.1.2 := by fast

theorem Accessible.restrict {F : ∀ a, (p a).setup.Table (h a)} {z : ∀ a, (p a).setup.Tuple (h a)} (hF : Accessible F)
    (width : Quick fun a => 2 ^ h a) (hz : Accessible z) : Accessible fun a => (p a).setup.restrict (F a) (z a) :=
  .lam width (hz.entry.pair (hF.weaken.app₂ (.pair (.scalar .var) hz.entry)))

namespace Known
variable (hp : Known p)
include hp

theorem ofDigits {s : ∀ a, Str (p a).ℓ} (hs : Quick s) : Quick fun a => (p a).ofDigits (s a) :=
  (quick_num hp.m (.app _ _ hs.weaken .var)).ofToNat fun a => congrArg num ((p a).ofDigits.symm_apply_apply _)

theorem digits (hx : Quick x) : Quick fun a => (p a).ofDigits.symm (x a) :=
  (hp.ℓ.array (f := fun a => bin (p a).ℓ (Scalar.toNat (x a))) (fast_binDigit hx.toNat.weaken Fast.var.finVal)).congr
    fun _ => (bin_num _).symm

/-- To compute a label, compute each of its coordinates. -/
theorem of_coordinates (h : Quick fun z : Σ a, Fin (p a).ℓ => (p z.1).ofDigits.symm (x z.1) z.2) : Quick x :=
  (hp.ofDigits (s := fun a => (p a).ofDigits.symm (x a)) (hp.ℓ.array h)).congr fun _ => by simp

theorem zero : Quick fun a => (0 : (p a).setup.Label) := hp.of_coordinates ((Fast.const 0).congr fun _ => by simp)

theorem add (hx : Quick x) (hy : Quick y) : Quick fun a => x a + y a :=
  hp.of_coordinates (((Fast.const 2).addZMod (.app _ _ (hp.digits hx).weaken .var)
    (.app _ _ (hp.digits hy).weaken .var)).congr fun _ => by simp)

theorem sub (hx : Quick x) (hy : Quick y) : Quick fun a => x a - y a :=
  hp.of_coordinates (((Fast.const 2).subZMod (.app _ _ (hp.digits hx).weaken .var)
    (.app _ _ (hp.digits hy).weaken .var)).congr fun _ => by simp)

theorem sum {f : ∀ a, Fin (n a) → (p a).setup.Label} (hn : Few n) (hf : Quick fun z : Σ a, Fin (n a) => f z.1 z.2) :
    Quick fun a => ∑ i, f a i := by
  have rows : Quick fun a i => (p a).ofDigits.symm (f a i) := hn.array (hp.weaken.digits hf)
  refine hp.of_coordinates ?_
  simp only [map_sum, Finset.sum_apply]
  exact hn.weaken.parity (quick_transpose rows)

/-- A product is a sum of multiples of one factor by powers of `x`. -/
theorem mul (hx : Quick x) (hy : Quick y) : Quick fun a => x a * y a := by
  have shift : Quick fun z : Σ a, Str (p a).ℓ => timesRoot (bin (p z.1).ℓ (modulus (p z.1).ℓ)) z.2 := by
    have := hp.modulus
    have := hp.ℓ.quick
    have entry {n : ℕ} (c v : Str n) (j : Fin n) :
        timesRoot c v j = ∑ i : Fin n, v i * if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -c j := by
      rw [timesRoot, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by by_cases lt : i.val + 1 < n <;> simp [lt, Pi.single_apply, Fin.ext_iff]
    refine hp.weaken.ℓ.array ?_
    simp only [entry, bin]
    exact hp.weaken.weaken.ℓ.parity (by fast)
  have multiples : Quick fun a (i : Fin (p a).ℓ) =>
      (timesRoot (bin (p a).ℓ (modulus (p a).ℓ)))^[i] ((p a).ofDigits.symm (y a)) :=
    hp.ℓ.array ((hp.weaken.ℓ.of_le Fast.var.finVal fun z => z.2.2.le).iterate _ (hp.digits hy).weaken
      (quick_comp shift (φ := fun z : Σ z : Σ a, Fin (p a).ℓ, Str (p z.1).ℓ => ⟨z.1.1, z.2⟩) (by fast))
      (.const 2) fun _ _ _ _ => (ZMod.val_lt _).le)
  refine (hp.ofDigits (s := fun a => mulCoordinates (bin (p a).ℓ (modulus (p a).ℓ)) ((p a).ofDigits.symm (x a))
    ((p a).ofDigits.symm (y a))) (hp.ℓ.array ?_)).congr fun a => ?_
  · simp only [mulCoordinates, Finset.sum_apply]
    exact hp.weaken.ℓ.parity ((Fast.const 2).mulZMod (.app _ _ (hp.digits hx).weaken.weaken .var)
      (quick_transpose multiples))
  · exact (((p a).representation.ofDigits_mul ..).trans
      (congrArg₂ _ ((p a).ofDigits.apply_symm_apply _) ((p a).ofDigits.apply_symm_apply _))).symm

/-- The number of leaves of a subtree. -/
theorem width (hh : Quick h) (le : ∀ a, h a ≤ depth (p a).ℓ) : Few fun a => 2 ^ h a :=
  hp.k.of_le (quick_two_pow hh hp.k.quick le) fun a => Nat.pow_le_pow_right Nat.two_pos (le a)

theorem coefficient {σ : ∀ a, Entry (p a).ℓ} (hσ : Accessible σ) (hn : Quick n) :
    Quick fun a => (p a).ofDigits (word (σ a) (n a)) := by
  have index : Quick fun z : Σ a, Fin (p a).ℓ => (p z.1).ℓ * n z.1 + z.2 :=
    (hp.ℓ.quick.mulNat hn).weaken.addNat Fast.var.finVal
  exact hp.ofDigits (hp.ℓ.array (.dite (.ltNat index hp.entryBits.quick.weaken)
    ((hσ.comp Fast.self.subtypeVal.sigmaFst).app index.restrict.finMk).quick (.const 0)))

theorem affine {σ : ∀ a, Entry (p a).ℓ} {z : ∀ a, (p a).setup.Tuple (h a)} (hh : Quick h) (lt : ∀ a, h a < depth (p a).ℓ)
    (hσ : Accessible σ) (hz : Accessible z) : Quick fun a => (p a).setup.affine (σ a) (z a) := by
  have width := hp.width hh fun a => (lt a).le
  have start := width.quick.addNat hh
  refine (hp.add (hp.coefficient hσ (start.subNat (.const 1)))
    (hp.sum (f := fun a j => (p a).ofDigits (word (σ a) (2 ^ h a + h a + j)) * z a j) width
      (hp.weaken.mul (hp.weaken.coefficient hσ.weaken (start.weaken.addNat Fast.var.finVal))
        hz.entry.quick))).congr fun a => ?_
  rw [Setup.affine, dite_eq_left (lt a), show (p a).setup.coefficients (σ a) = _ from (p a).representation.coefficients_eq _]
  rfl

/-- The label of a tuple takes polylogarithmic time. -/
theorem label {C : ∀ a, (p a).setup.Candidate (h a)} (hh : Quick h) (lt : ∀ a, h a < depth (p a).ℓ) (hC : Accessible C) :
    Quick fun a => (p a).setup.label (C a) :=
  have width := hp.width hh fun a => (lt a).le
  have tuple : Accessible fun a j => (C a j).1 := .lam width.quick hC.entry.fst
  hp.sum width (hp.weaken.affine hh.weaken (fun z => lt z.1) hC.entry.snd tuple.weaken)

/-! ## Tables -/

theorem table {F : ∀ a, Fin (n a) × (p a).setup.Label → β a} (hn : Quick n)
    (h : Accessible fun z : Σ a, Fin (n a) × (p a).setup.Label => F z.1 z.2) : Accessible F := by
  refine Accessible.same (x := fun a => Function.curry (F a)) (.lam hn (.lamOf hp.weaken.m (fun z j => ?_)
    (h.comp (φ := fun z : Σ z : Σ a, Fin (n a), (p z.1).setup.Label => ⟨z.1.1, z.1.2, z.2⟩) (by fast))))
  exact ⟨fun ⟨x, eq⟩ => eq ▸ ((p z.1).nthLabel.symm x).2,
    fun lt => ⟨(p z.1).nthLabel ⟨j, lt⟩, congrArg Fin.val ((p z.1).nthLabel.symm_apply_apply _)⟩⟩

end Known
end QuantumMerkle.Time
