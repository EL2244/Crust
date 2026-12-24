import Vrf.Lattice.Proof.Altered.KeysSteps
import Vrf.Lattice.Proof.Correct.Main
/-! # A clash needs different inputs and equal results in some layer -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Lattice.Streams Unpred Vrf.Math Vrf.Math.Negacyclic
variable {P : Params}

/-- What the chain uses of the parameters, beside the shares. -/
structure Shape (P : Params) : Prop where
  (sized : P.Sized) (long : Long P) (prime : P.q.Prime)
  digits : 2 ≤ P.L1.logB ∧ 2 ≤ P.L2.logB ∧ 0 < P.L1.step ∧ 0 < P.L2.step ∧ 64 ≤ P.T ∧ 2 * P.Z < 2 ^ 9 ∧ 9 + 2 ≤ P.L1.logq ∧
    P.L1.logB * P.L1.ℓ + 2 + 2 ≤ P.L2.logq
  norm : (256 * P.p ^ 2) ^ 256 < P.q ^ (2 * (192 + 1)) ∧ 3 * P.L2.B ^ P.L2.ℓ ≤ P.p ∧ 16 < P.q
abbrev Body (P : Params) := Fin P.body → Fin 256
/-- c, z and the results of layers 1 and 2, as Verify reads them. -/
def dc (K : Head P) (b : Body P) : Fin P.T → ℤ := (decode P.tables K (List.ofFn b)).1.1
def dz (K : Head P) (b : Body P) : Vec P.n0 := (decode P.tables K (List.ofFn b)).1.2.1
def dm (K : Head P) (b : Body P) : Vec P.n1 := middle P.tables K (List.ofFn b)
def ds (K : Head P) (b : Body P) : Vec P.n2 := (decode P.tables K (List.ofFn b)).1.2.2
theorem second_eq {α β γ : Type} (C : StateM ℕ α) (Z : StateM ℕ β) (F F' : α → β → StateM ℕ γ) (M : ℕ) :
    (StateT.run (m := Id) (do let c ← C; let z ← Z; pure (c, z, ← F c z)) M).1.2.1 =
      (StateT.run (m := Id) (do let c ← C; let z ← Z; pure (c, z, ← F' c z)) M).1.2.1 := rfl
/-- z is read without the key. -/
theorem dz_congr (K K' : Head P) (b : Body P) : dz K b = dz K' b := by
  unfold dz decode
  exact second_eq _ _ (fun c z => stretch K (hinted P.L1.step) (hinted P.L2.step) (low c) z)
    (fun c z => stretch K' (hinted P.L1.step) (hinted P.L2.step) (low c) z) _
theorem exists_body {b : Bytes} (h : b.length = P.body) : ∃ b' : Body P, b = List.ofFn b' :=
  ⟨fun i => b[i.val]'(i.2.trans_eq h.symm), List.ext_getElem (by simp [h]) fun _ _ _ => by simp⟩

section
variable (y : State P) (b : Body P) (K : Head P) (K7 : Binding P)
def Hit0 : Prop := Differ K7 (dc K b) y.1 (fan K (low (dc K b)) (ds K b)) (y.expand K)
def Hit1 : Prop := MaskedHit P.L1 9 K.K1 (low y.1) y.2.1 (dz K b) y.2.2.1
def Hit2 : Prop := MaskedHit P.L2 (P.L1.logB * P.L1.ℓ + 2) K.K2 (low y.1) (y.middle K) (dm K b) y.2.2.2
def Hit3 : Prop := FanHit P.q P.Δ 1 K.K3 (low y.1) (fun _ => ds K b) fun _ => y.stretch K
def Hit4 : Prop := FanHit P.q P.Δ 4 K.K4 (low y.1) (fan3 K (low y.1) (ds K b)) (fan3 K (low y.1) (y.stretch K))
def Hit5 : Prop := FanHit P.q P.Δ 16 K.K5 (low y.1) (fan4 K (low y.1) (ds K b)) (fan4 K (low y.1) (y.stretch K))
def Hit6 : Prop := FanHit P.q P.Δ 64 K.K6 (low y.1) (fan5 K (low y.1) (ds K b)) (fan5 K (low y.1) (y.stretch K))
def Hit7 : Prop := BindHit K7 y.1 (fan K (low y.1) (ds K b)) (fan K (low y.1) (y.stretch K))
end

theorem result_close (h : CutRange) {M : Masked} {n : ℕ} {m m' : Blocks (M.ℓ + 1) n} (t : TameFor M m) (t' : TameFor M m') (φ φ' i k) :
    |(Coding.result M m φ - Coding.result M m' φ') i k| < 3 * M.B ^ M.ℓ := by
  have a := h M n m φ i k; have a' := h M n m' φ' i k
  have w := abs_le.1 (t (Fin.last _) i k); have w' := abs_le.1 (t' (Fin.last _) i k)
  simp only [cut, Coding.digits_masked, Masked.width, Fin.val_last, lt_self_iff_false, if_false] at a a' w w'
  rw [abs_lt]; change _ < Coding.result M m φ i k - Coding.result M m' φ' i k ∧ Coding.result M m φ i k - _ < _
  omega
theorem nonzero_of {n s : ℕ} {z z' : Vec n} (ne : z ≠ z') (h : ∀ i k, |(z' - z) i k| < 2 ^ s) : Cosets.Nonzero (2 ^ s) (z' - z) := by
  by_contra u
  simp only [Cosets.Nonzero, not_exists, not_not] at u
  exact ne (sub_eq_zero.1 (funext fun i => Digest.Poly.ext fun k => Int.eq_zero_of_abs_lt_dvd (u i k) (by exact_mod_cast h i k))).symm

theorem loose_cover {K : Head P} {K7 : Binding P} (h : Loose K K7) : ∃ u : Body P × Body P,
    Differ K7 (dc K u.1) (dc K u.2) (fan K (low (dc K u.1)) (ds K u.1)) (fan K (low (dc K u.2)) (ds K u.2)) := by
  obtain ⟨b, b', l, l', ne, e⟩ := h
  obtain ⟨b, rfl⟩ := exists_body l; obtain ⟨b', rfl⟩ := exists_body l'
  exact ⟨(b, b'), fun j => ⟨abs_decode_c _ _ j, abs_decode_c _ _ j⟩, ne, e⟩
theorem clash_cover (mir : Mirror) (same : SameBody) (small : Small) (range : CutRange) (hP : Shape P) {K : Head P} {K7 : Binding P}
    {y : State P} (hy : Fine y) (h : Clash K K7 y) : ∃ b, Hit0 y b K K7 ∨ Hit1 y b K ∨ Hit2 y b K ∨ Hit3 y b K ∨ Hit4 y b K ∨
      Hit5 y b K ∨ Hit6 y b K ∨ Hit7 y b K K7 := by
  obtain ⟨b, l, zero, e, ne⟩ := h
  obtain ⟨y', bd, tame, enc⟩ := mir P K b hP.sized l zero
  have dec := (Coding.decodes P K y' b hP.sized bd enc).2
  have mid := Coding.middle_body hP.sized bd enc
  have hints := (Coding.bodyFits P K y' hP.sized bd).2 (by rw [enc]; rfl)
  obtain ⟨b, rfl⟩ := exists_body l
  obtain ⟨d1, d2, -, -, hT, hZ, -, -⟩ := hP.digits
  have sz := hP.sized
  refine ⟨b, by_contra fun u => ?_⟩
  simp only [not_or, Hit0, Hit1, Hit2, Hit3, Hit4, Hit5, Hit6, Hit7, dc, dz, dm, ds, dec, mid, cells] at u e
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := u
  have ec : y'.1 = y.1 := by_contra fun n => h0 ⟨fun j => ⟨bd.1 j, hy.1.1 j⟩, n, e⟩
  rw [ec] at e
  have on {n} {z z' : Vec n} (ne : z ≠ z') (h : ∀ i k, |(z - z') i k| ≤ P.p) : Onto 64 (red P.q (z - z')) :=
    small P.q P.p 192 64 n _ hP.prime hP.norm.1 le_rfl (sub_ne_zero.2 ne) h
  have near {n} {z z' : Vec n} (a : ∀ i k, 0 ≤ z i k ∧ z i k ≤ P.p) (a' : ∀ i k, 0 ≤ z' i k ∧ z' i k ≤ P.p) (i k) : |(z - z') i k| ≤ P.p := by
    have := a i k; have := a' i k; rw [abs_le]; change _ ≤ z i k - z' i k ∧ z i k - z' i k ≤ _; omega
  have e7 (j : Fin P.T) := by_contra fun n => h7 ⟨⟨j, on n (near (fan_range sz _ _ _ _) (fan_range sz _ _ _ _))⟩, e⟩
  have e6 (j) (hj : j < 64) := by_contra fun n =>
    h6 ⟨⟨j, hj, on n (near (fan5_range sz _ _ _ _) (fan5_range sz _ _ _ _))⟩, fun j hj => e7 ⟨j, by omega⟩⟩
  have e5 (j) (hj : j < 16) := by_contra fun n =>
    h5 ⟨⟨j, hj, on n (near (fan4_range sz _ _ _ _) (fan4_range sz _ _ _ _))⟩, fun j hj => e6 j (by omega)⟩
  have e4 (j) (hj : j < 4) := by_contra fun n =>
    h4 ⟨⟨j, hj, on n (near (fan3_range sz _ _ _ _) (fan3_range sz _ _ _ _))⟩, fun j hj => e5 j (by omega)⟩
  have e3 : y'.stretch K = y.stretch K := by_contra fun n => h3 ⟨⟨0, one_pos, on n fun i k => by
    rw [Coding.stretch_eq, Coding.stretch_eq]
    exact (result_close range tame.2 hy.2.1.2 ..).le.trans (by exact_mod_cast hP.norm.2.1)⟩, fun j hj => e4 j (by omega)⟩
  have e2 : y.middle K = y'.middle K := by_contra fun n => h2 ⟨nonzero_of n fun i k => by
      rw [Coding.middle_eq, Coding.middle_eq]
      refine (result_close range tame.1 hy.2.1.1 ..).trans_le ?_
      rw [Masked.B, pow_add, pow_mul]; push_cast; have : (0 : ℤ) < (2 ^ P.L1.logB) ^ P.L1.ℓ := by positivity
      omega,
    y'.2.2.2, ec ▸ hints.2, by rw [← Coding.stretch_eq, ← e3, Coding.stretch_eq, ec]⟩
  have e1 : y.2.1 = y'.2.1 := by_contra fun n => h1 ⟨nonzero_of n fun i k => by
      have := abs_le.1 (bd.2 i k); have := abs_le.1 (hy.1.2 i k)
      rw [abs_lt]; change _ < y'.2.1 i k - y.2.1 i k ∧ y'.2.1 i k - y.2.1 i k < _; omega,
    y'.2.2.1, ec ▸ hints.1, by rw [← Coding.middle_eq, e2, Coding.middle_eq, ec]⟩
  exact ne ((same P K y y' sz d1 d2 hy.2.1 hints ec.symm e1 e2 e3.symm).trans enc)
end Vrf.Lattice.Altered
