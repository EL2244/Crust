import ThreeXors.Background.Circuits.RunningDescriptions
import ThreeXors.PublicKeys.CompressingObfuscator.CircuitForOneCopy
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies
import ThreeXors.PublicKeys.CompressingObfuscator.PolynomialTimeLocalEncoding
import Foundations.PolyTime.Search.First

/-! # The compressing obfuscator in polynomial time

A form of Proposition 14.6 for families of parameters. A polynomial-time compression scheme (`UTexts`) and a
pseudorandom generator give a polynomial-time obfuscator with error 1/4 (`exists_ptime_compressing_obfuscator`). The
correctness and security are proved in `IndependentCopies`; this file chooses the local encoding and adds the running
times. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e small : α → Unif.Tree} {n₁ n₂ n c Z₁ : α → ℕ} {Ω K K' A R T : α → Type} [∀ a, Bits (Ω a)]
  [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)]
  [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, AddCommGroup (K a)] [∀ a, LinearBits (K a)]
  [∀ a, Finite (K a)] [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))] [∀ a, AddCommGroup (K' a)]
  [∀ a, LinearBits (K' a)] [∀ a, Finite (K' a)] [∀ a, Bits (A a)] [∀ a, Coded (A a)] [∀ a, Coded (Idx (A a))]
  [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)]
  [∀ a, Finite (R a)] [∀ a, Bits (T a)] [∀ a, Coded (T a)] [∀ a, Coded (Idx (T a))] [∀ a, AddCommGroup (T a)]
  [∀ a, LinearBits (T a)] {G : ∀ a, V (n a) → V (n a) × F2}
  {X : ∀ a, SeededTexts (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (T a)}

section Parts
variable (texts : UTexts e X Z₁)
include texts

omit [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)] [∀ a, AddCommGroup (K a)]
  [∀ a, LinearBits (K a)] [∀ a, Finite (K a)] [∀ a, AddCommGroup (K' a)] [∀ a, LinearBits (K' a)] [∀ a, Finite (K' a)]
  [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)] [∀ a, Finite (R a)] [∀ a, AddCommGroup (T a)]
  [∀ a, LinearBits (T a)] in
/-- A polynomial-time compression scheme has sizes (Z₀, Z₁, Z₂) with `Z₀` polynomial, and the circuits for the work on
its seeds are written in polynomial time. -/
private theorem UTexts.exists_sized : ∃ Z₀ Z₂ : α → ℕ, PBound e Z₀ ∧ UCirc e (fun a => (X a).aux) Z₀ ∧
    UCirc e (fun a => (X a).columns) Z₀ ∧ ∀ a, (X a).Sized (Z₀ a) (Z₁ a) (Z₂ a) := by
  obtain ⟨rows, cols, points, ⟨hΩ, hK, hK', hA, -, hT⟩, coin, columns, aux, good, read, make, lens⟩ := texts
  have tables : PSpace e fun a => V (n₂ a) → F2 :=
    .arrow (.words cols (points.two_pow_of_le fun _ => Nat.le_add_left ..)) (.const F2)
  have point := (PSpace.cube rows).prod (.cube cols)
  -- Every polynomial-time map has circuits of polynomial size, written in polynomial time.
  obtain ⟨s₁, bd₁, aux⟩ := aux.uCirc (f := fun a => (X a).aux) (hK.prod hK') hA
  obtain ⟨s₂, bd₂, columns⟩ := columns.uCirc (f := fun a => (X a).columns) hK' tables
  obtain ⟨s₃, bd₃, coin⟩ := PTime.uCirc (f := fun a (p : K' a × Ω a) => (X a).coin p.1 p.2) coin (hK'.prod hΩ) tables
  obtain ⟨s₄, -, good⟩ := good.uCirc (f := fun a => (X a).good) (hK.prod point) (.const F2)
  obtain ⟨s₅, -, read⟩ := read.uCirc (f := fun a => (X a).read) ((hK.prod hT).prod point) (.const F2)
  refine ⟨fun a => s₁ a + s₂ a + s₃ a + (len (K a) + len (K' a) + len (A a)), fun a => s₄ a + s₅ a,
    ((bd₁.add bd₂).add bd₃).add
      (((PTime.len hK.idx).pbound.add (PTime.len hK'.idx).pbound).add (PTime.len hA.idx).pbound),
    aux.mono fun a => by omega, columns.mono fun a => by omega, fun a => ?_⟩
  dsimp only
  exact ⟨(aux.hasCirc a).mono (by omega), (columns.hasCirc a).mono (by omega),
    fun o => ((coin.hasCirc a).comp_proj (f := fun k => (k, o)) (by fun_prop)).mono (by omega), by omega,
    make.hasCirc a, lens a, (good.hasCirc a).mono (by omega), (read.hasCirc a).mono (by omega)⟩

omit [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)] [∀ a, AddCommGroup (K a)]
  [∀ a, LinearBits (K a)] [∀ a, Finite (K a)] [∀ a, AddCommGroup (K' a)] [∀ a, LinearBits (K' a)] [∀ a, Finite (K' a)]
  [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)] [∀ a, Finite (R a)] [∀ a, AddCommGroup (T a)]
  [∀ a, LinearBits (T a)] in
/-- The evaluator, which finds and reads the first usable sample, runs in polynomial time. -/
private theorem UTexts.exists_first {m s k D : α → ℕ} {dec : ∀ a, V (k a) → V (s a)} (hs : PTime e s)
    (hk : PTime e k) (hD : PTime e D) (hdec : PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) :
    ∃ first : ∀ a, AllTexts (K a) (K' a) (T a) (m a) (n₁ a) (n₂ a) (k a) (D a) × V (m a) × V (n₁ a) × V (n₂ a) →
      V (s a), (PTime (ext e fun a => AllTexts (K a) (K' a) (T a) (m a) (n₁ a) (n₂ a) (k a) (D a) × V (m a) ×
        V (n₁ a) × V (n₂ a)) fun p => first p.1 p.2) ∧ ∀ a, (X a).ReadsFirst (dec a) (first a) := by
  obtain ⟨rows, cols, -, -, -, columns, -, good, read, -, -⟩ := texts
  have add := ((PSpace.cube rows).prod (.cube cols)).pAdd
  let P (a) := AllTexts (K a) (K' a) (T a) (m a) (n₁ a) (n₂ a) (k a) (D a) × V (m a) × V (n₁ a) × V (n₂ a)
  obtain ⟨first, time, eq⟩ := PDec.exists_ptime_first (e := ext e P) (n := fun p => 3 * D p.1 ^ 2)
    (p := fun p j => (X p.1).usable (p.2.1 j, p.2.2) = 1) (f := fun p j => (X p.1).value (dec p.1) (p.2.1 j, p.2.2))
    (b := fun _ => 0) (by ptime) (by unfold SeededTexts.usable; ptime) (by unfold SeededTexts.value; ptime) (by ptime)
  exact ⟨fun a p => first ⟨a, p⟩, time, fun a p => eq ⟨a, p⟩⟩

end Parts

/-- **A compressing obfuscator** (a form of Proposition 14.6). It has size Y (Z₀ + 2^m Z₁ + 1), where the overhead `Y`
is polynomial in the small parameters. The cost `Z₀` of the work on the seeds is fixed before the number 2^m of slices,
so that `m` can be chosen to amortize it. -/
theorem exists_ptime_compressing_obfuscator (le : PTree e small) (texts : UTexts e X Z₁) (rows : PTime small n₁)
    (cols : PTime small n₂) (step : UStep small G c) :
    ∃ Z₀, PBound e Z₀ ∧ ∀ {m s D : α → ℕ}, PTime small m → PTime small s → PTime small D →
      (PBound e fun a => 2 ^ m a) →
      ∃ (r b Y : α → ℕ) (O : ∀ a, Obf (m a + (n₁ a + n₂ a)) (s a) (r a) (b a)), PBound small Y ∧
        (UObf e O fun a => Y a * (Z₀ a + 2 ^ m a * Z₁ a + 1)) ∧ ∀ a ν, 0 < D a → (X a).Correct (D a) ν →
          (Y a * ν ≤ 1 → (O a).Errs (1 / 4)) ∧ ∀ S S' ε, (X a).Secure S ε → Pseudorandom S ε (G a) →
            S' + Y a * (Z₀ a + 2 ^ m a * Z₁ a + 1) ≤ S → (O a).Hides S' (Y a * 2 ^ (m a + (n₁ a + n₂ a)) * ε) := by
  obtain ⟨Z₀, Z₂, hZ₀, aux, columns, sized⟩ := texts.exists_sized
  refine ⟨Z₀, hZ₀, fun {m s D} hm hs hD contexts => ?_⟩
  -- Encode locally the map that evaluates a description at a translated point. This is polynomial in the small
  -- parameters, and `N` bounds all of them.
  let Y (a) := (V (4 * (m a + (n₁ a + n₂ a) + s a + s a) ^ 2) × (V (n₁ a) × V (n₂ a)) × V (m a) × V (n₁ a)) × V (n₂ a)
  have universal : PTime (ext small Y) fun p => shifted runCut p.2 := by
    have add := ((PSpace.cube rows).prod (.cube cols)).pAdd
    unfold shifted runCut
    ptime [Kdm.ptime_run]
  obtain ⟨r, k, w, dec, hr, hk, hw, hdec, Z, hZ, wires⟩ :=
    exists_ptime_local_encoding (X := Y) (g := fun _ => shifted runCut) step (by unfold Y; ptime) hs universal
  let N (a) := m a + (n₁ a + n₂ a) + s a + D a + 2 + (r a + k a) + Z a
  have hN : PBound small fun a => N a ^ 12 := by unfold N; ptime
  have bounds (a) : m a + (n₁ a + n₂ a) + s a + D a + 2 ≤ N a ∧ r a + k a ≤ N a ∧ Z a ≤ N a := by
    unfold N
    omega
  clear_value N
  -- All that follows may take time polynomial in the size of a table.
  replace hm := hm.pull id le
  replace hs := hs.pull id le
  replace hD := hD.pull id le
  replace hr := hr.pull id le
  replace hk := hk.pull id le
  replace hw := hw.pull id le
  replace hdec := hdec.pull _ (le.ext_map (φ := id) _)
  simp only [id] at hm hs hD hr hk hw hdec
  -- Take the evaluator, and write the coins and the samples as strings.
  obtain ⟨first, reader, reads⟩ := texts.exists_first (m := m) hs hk hD hdec
  obtain ⟨rows, cols, points, ⟨hΩ, hK, hK', -, hR, hT⟩, -, -, -, -, -, make, -⟩ := texts
  have hZ : Listed e fun a => V (m a) := .words hm contexts
  have hW : Listed e fun a => V (n₁ a) := .words rows (points.two_pow_of_le fun _ => Nat.le_add_right ..)
  have coins : PSpace e fun a => AllCoins (Ω a) (K a) (K' a) (R a) (m a) (n₁ a) (n₂ a) (r a) (k a) (D a) := by ptime
  have strings : PSpace e fun a => AllTexts (K a) (K' a) (T a) (m a) (n₁ a) (n₂ a) (k a) (D a) := by ptime
  obtain ⟨φ, -, hφ, -⟩ := coins.idx.exists_isRenaming
  obtain ⟨ψ, hψ, hψ', -⟩ := strings.idx.exists_isRenaming
  -- The obfuscator of Construction 14.5, with the overhead N^12.
  refine ⟨_, _, fun a => N a ^ 12, fun a => (X a).obf (w a) (φ a) (ψ a) (first a), hN,
    ⟨by ptime, hs, .len coins.idx, .len strings.idx,
      ⟨_, ?_, fun a => (sized a).maker_le (bounds a).1 (bounds a).2.1⟩, ?_⟩,
    fun a ν pos correct => ⟨fun rare => correct.errs_obf pos (reads a) (wires a).1 (by have := bounds a; omega)
      (by have := bounds a; omega) rare, fun S S' ε secure random room => ?_⟩⟩
  -- Its circuit consists of 3D² circuits for one sample.
  · have copy := uCirc_copy aux columns make (PSpace.cube rows).read (PSpace.cube cols).read (PSpace.cube hm).read hZ hw
    have pick : UProj (ext e fun a => Fin (3 * D a ^ 2))
        fun j (p : V (4 * (m j.1 + (n₁ j.1 + n₂ j.1) + s j.1 + s j.1) ^ 2) × V _) => (p.1, (φ j.1).symm p.2 j.2) := by
      ptime
    exact hψ.comp_circ (.pi_const (s := fun a => Z₀ a + Z₀ a + Fintype.card (V (m a)) * (k a * Z₁ a)) (by ptime)
      ((copy.pull _ ptree_ext).comp_proj pick))
  -- Its evaluator runs in polynomial time.
  · have unpack : PTime (ext e fun a => V (len (AllTexts (K a) (K' a) (T a) (m a) (n₁ a) (n₂ a) (k a) (D a))))
        fun p => (ψ p.1).symm p.2 :=
      (hψ'.pull _ ptree_ext).eval ((PSpace.cube (.len strings.idx)).read.pull _ ptree_ext)
        (strings.pull _ ptree_ext) .var
    unfold SeededTexts.obf cut Pke.left Pke.right
    ptime
  -- It is secure, because `S` also covers the reduction for the local encoding.
  · obtain ⟨few, lens, hZ⟩ := bounds a
    have two : 2 ≤ N a := by omega
    have work : N a ^ 3 * (Z₀ a + 2 ^ m a * Z₁ a + 1) + Z a ≤ N a ^ 12 * (Z₀ a + 2 ^ m a * Z₁ a + 1) := by
      generalize Z₀ a + 2 ^ m a * Z₁ a = σ
      monomial_bound two
    have := secure.coin.nonneg
    dsimp only at room
    exact secure.hides_obf (sized a) correct.zero (hψ.isProj a) (fun x x' same =>
      ((wires a).2 S _ ε random (by omega) x x' same).mono le_rfl (by gcongr)) (by omega) lens room

end Pke.IndependentFactors
