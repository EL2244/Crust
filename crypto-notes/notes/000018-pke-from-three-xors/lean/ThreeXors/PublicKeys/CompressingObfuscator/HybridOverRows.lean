import ThreeXors.PublicKeys.CompressingObfuscator.CompressingLocalEncodings
import Foundations.Prob.SharedCirc

/-! # Changing the description one row at a time

The hybrid argument of Proposition 14.6(c). A compressed slice hides whatever the local encodings at its points hide
(`indist_sheet`). A single row is short enough to be hardwired into the programs. Its coins can then be replaced by
uniform bits, and its data can be changed one column at a time. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys.SeededTexts

variable {W I Ω K K' A R T B : Type} [Fintype W] [Fintype I] [Finite Ω] [Zero Ω] [Finite K] [Nonempty K] [Finite K']
  [Nonempty K'] [Finite R] [Nonempty R] [Bits W] [Bits I] [Bits Ω] [Bits K] [Bits K'] [Bits A]
  [Bits R] [Bits T] [Bits B] {X : SeededTexts W I Ω K K' A R T} {r e S S' Z₀ Z₁ Z₂ : ℕ} {ε δ : ℝ}
  {w : Wires (B × I) r e} (secure : X.Secure S ε) (sized : X.Sized Z₀ Z₁ Z₂)
include secure sized

/-- Step 1, which allows a row to be hardwired. Two lists of programs with the same tables have indistinguishable
compressed encodings, even under one shared seed. -/
private theorem indist_compressed_of_same_tables {k' : K'} {P P' : Fin e → Cellwise W I Ω}
    (same : ∀ j, (P j).table (X.coin k') = (P' j).table (X.coin k')) (le : S' + e * Z₁ + Z₀ ≤ S) :
    (law fun q : K × (Fin e → R) => ((q.1, X.aux (q.1, k')), fun j => X.make (X.aux (q.1, k'), P j) (q.2 j)))
      ≈[S', e * ε]
      law fun q : K × (Fin e → R) => ((q.1, X.aux (q.1, k')), fun j => X.make (X.aux (q.1, k'), P' j) (q.2 j)) := by
  have circ (P : Cellwise W I Ω) (ρ) : HasCirc (fun p : K × A => X.make (p.2, P) ρ) Z₁ :=
    sized.make.comp_proj (f := fun p : K × A => ((p.2, P), ρ)) (by fun_prop)
  have aux := (sized.aux.comp_proj (f := fun q : K × T => (q.1, k')) (by fun_prop)).share
    (IsProj.hasCirc (s := 0) (f := fun q : (K × T) × A => ((q.1.1, q.2), q.1.2)) (by fun_prop))
  simpa only [Fintype.card_fin] using Indist.sharedKey_circ (key := fun k => (k, X.aux (k, k')))
    (X := fun j p => X.make (p.2, P j)) (Y := fun j p => X.make (p.2, P' j))
    (fun j => (secure.make _ _ _ (same j)).map aux le) (fun _ => circ _) (fun _ => circ _) (by rw [Fintype.card_fin])

/-- Step 2. In a hardwired row, the pseudorandom coins can be replaced by uniform ones. -/
private theorem indist_row_uniform_coins (b : B)
    (le : S' + e * (Fintype.card I * 5) + r * (Fintype.card I + Z₀) + Z₀ ≤ S) :
    (law fun q : K' × (Fin r → Ω) => ((q.1, X.columns q.1), w.row b (X.columns q.1) fun c => X.coin q.1 (q.2 c)))
      ≈[S', r * ε] law fun q : K' × (Fin r → I → F2) => ((q.1, X.columns q.1), w.row b (X.columns q.1) q.2) := by
  -- Given the seed and the selected columns, a reduction can compute both the uniform and the pseudorandom coins.
  have circ (τ : I → F2) : HasCirc (fun p : K' × (I → F2) => p.2 * τ) (Fintype.card I + Z₀) :=
    IsProj.hasCirc <| .pi fun i => by
      simp only [Pi.mul_apply, mul_comm _ (τ i)]
      fun_prop
  have coin (o : Ω) : HasCirc (fun p : K' × (I → F2) => p.2 * X.coin p.1 o) (Fintype.card I + Z₀) :=
    (((sized.coin o).comp_proj IsProj.id.fst).share (HasCirc.pi_const fun i =>
      (IsProj.hasCirc (s := 0) (f := fun q : (K' × (I → F2)) × (I → F2) => q.1.2 i) (by fun_prop)).mul
        (IsProj.hasCirc (s := 0) (f := fun q : (K' × (I → F2)) × (I → F2) => q.2 i) (by fun_prop)))).mono (by omega)
  have columns := (sized.columns.comp_proj IsProj.id.fst).share
    (IsProj.hasCirc (s := 0) (f := fun q : (K' × (I → F2)) × (I → F2) => ((q.1.1, q.2), q.1.2)) (by fun_prop))
  -- Replace the `r` strings of coins one at a time, and compute the row from them.
  have coins := Indist.sharedKey_circ (key := fun k => (k, X.columns k))
    (X := fun (_ : Fin r) p ω => p.2 * X.coin p.1 ω) (Y := fun _ p τ => p.2 * τ)
    (fun _ => secure.coin.map columns le) (fun _ => coin) (fun _ => circ)
    (s' := S' + e * (Fintype.card I * 5)) (by simp)
  have rows := (IsProj.id.fst.hasCirc (s := 0)).prodMk ((w.hasCirc_row b).comp_proj
    (f := fun q : (K' × (I → F2)) × (Fin r → I → F2) => (q.1.2, q.2)) (by fun_prop))
  simpa only [law_map, Wires.row_mul, Fintype.card_fin] using coins.map rows (s' := S') (by omega)

/-- Step 3. With uniform coins the encodings in a row are independent, so the row data `b` can be changed to `b'` if the
encoding at each column hides the difference. -/
private theorem indist_row {b b' : B} (hidden : ∀ i, law (w.enc (b, i)) ≈[S', δ] law (w.enc (b', i)))
    (le : S' + e * (Fintype.card I * 5) + r * (Fintype.card I + Z₀) + Z₀ ≤ S) :
    (law fun q : K' × (Fin r → Ω) => ((q.1, X.columns q.1), w.row b (X.columns q.1) fun c => X.coin q.1 (q.2 c)))
      ≈[S', r * ε + Fintype.card I * δ + r * ε]
      law fun q : K' × (Fin r → Ω) => ((q.1, X.columns q.1), w.row b' (X.columns q.1) fun c => X.coin q.1 (q.2 c)) := by
  refine ((indist_row_uniform_coins secure sized b le).trans (.law_prod fun k => ?_)).trans
    (indist_row_uniform_coins secure sized b' le).symm
  have := (Indist.pi hidden).map_proj (f := fun y => ((k, X.columns k), fun j i => X.columns k i * y i j)) (by fun_prop)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, law_map, law_map] at this
  rwa [← law_equiv (Equiv.piComm fun _ _ => F2), ← law_equiv (Equiv.piComm fun _ _ => F2) fun _ => (_, w.row b' _ _)]

variable (zero : ∀ k', X.coin k' 0 = 0)
include zero

/-- The data of a single row `x` can be changed: hardwire the row, change it, and undo the hardwiring. -/
private theorem indist_sheet_of_one_row {a a' : W → B} {x : W} (off : ∀ y ≠ x, a' y = a y)
    (hidden : ∀ i, law (w.enc (a x, i)) ≈[S' + e * Z₁ + Z₀, δ] law (w.enc (a' x, i)))
    (le : S' + e * Z₁ + Z₀ + e * (Fintype.card I * 5) + r * (Fintype.card I + Z₀) + Z₀ ≤ S) :
    (law fun q : (K × K') × _ => (X.seeds q.1, X.sheet w a (X.seeds q.1).2 q.2))
      ≈[S', 2 * (e + r) * ε + Fintype.card I * δ]
      law fun q : (K × K') × _ => (X.seeds q.1, X.sheet w a' (X.seeds q.1).2 q.2) := by
  classical
  -- Draw the seeds `σ` of the row apart from the other seeds `ω`, so that the coins are `(ω, (k', σ), k, ρ)`.
  let Coins := (W → Fin r → Ω) × (K' × (Fin r → Ω)) × K × (Fin e → R)
  let view (k : K × (Fin e → R)) (k' : K' × (I → F2)) (P : Fin e → Cellwise W I Ω) :=
    (((k.1, k'.1), X.aux (k.1, k'.1), k'.2), fun j => X.make (X.aux (k.1, k'.1), P j) (k.2 j))
  -- In the hybrid `patched b`, the row `x` is hardwired with the values that the data `b` give.
  let patched (b : B) (q : Coins) := view q.2.2 (q.2.1.1, X.columns q.2.1.1) fun j =>
    (w.program a (X.columns q.2.1.1) q.1 j).patch x
      (w.row b (X.columns q.2.1.1) (fun c => X.coin q.2.1.1 (q.2.1.2 c)) j)
  -- Hardwiring changes no table, so each side is close to its hybrid.
  have patch {a' : W → B} (off : ∀ y ≠ x, a' y = a y) :
      (law fun q : (K × K') × _ => (X.seeds q.1, X.sheet w a' (X.seeds q.1).2 q.2)) ≈[S', e * ε]
        law (patched (a' x)) := by
    rw [← law_comp (isPart_update x).fst.snd.law_set, ← law_equiv (Ω' := Coins)
      ⟨fun q => (((q.2.2.1, q.2.1.1), q.1, q.2.2.2), q.2.1.2), fun q => (q.1.2.1, (q.1.1.2, q.2), q.1.1.1, q.1.2.2),
        fun _ => rfl, fun _ => rfl⟩]
    refine .law_prod fun ω => .law_prod fun k' => ?_
    have := indist_compressed_of_same_tables secure sized (S' := S')
      (Wires.table_patch (w := w) (flag := X.columns k'.1) (ω := ω) (zero k'.1) off k'.2) (by omega)
    exact this.map_proj (f := fun y => (((y.1.1, k'.1), y.1.2, X.columns k'.1), y.2)) (by fun_prop)
  -- The two hybrids are computed from the hardwired row in the same way.
  have row : law (patched (a x)) ≈[S', _] law (patched (a' x)) := .law_prod fun ω => .law_prod' fun k => by
    have aux := sized.aux.comp_proj (f := fun y : (K' × (I → F2)) × (Fin e → I → F2) => (k.1, y.1.1)) (by fun_prop)
    have texts := HasCirc.pi_const fun j => sized.make.comp_proj
      (f := fun y : ((K' × (I → F2)) × (Fin e → I → F2)) × A =>
        ((y.2, (w.program a y.1.1.2 ω j).patch x (y.1.2 j)), k.2 j)) (by unfold Cellwise.patch; fun_prop)
    exact (indist_row secure sized hidden le).map
      (f := fun y => view k y.1 fun j => (w.program a y.1.2 ω j).patch x (y.2 j))
      (aux.share ((IsProj.hasCirc (s := 0) (f := fun y => ((k.1, y.1.1.1), y.2, y.1.1.2)) (by fun_prop)).prodMk texts))
      (by rw [Fintype.card_fin]; omega)
  exact (((patch fun _ _ => rfl).trans row).trans (patch off).symm).mono le_rfl (le_of_eq (by ring))

/-- A compressed slice hides the data of its rows to the extent that the encodings at its points do. -/
theorem indist_sheet {a a' : W → B}
    (hidden : ∀ x i, law (w.enc (a x, i)) ≈[S' + e * Z₁ + Z₀, δ] law (w.enc (a' x, i)))
    (le : S' + e * Z₁ + Z₀ + e * (Fintype.card I * 5) + r * (Fintype.card I + Z₀) + Z₀ ≤ S) :
    (law fun q : (K × K') × _ => (X.seeds q.1, X.sheet w a (X.seeds q.1).2 q.2))
      ≈[S', Fintype.card W * (2 * (e + r) * ε + Fintype.card I * δ)]
      law fun q : (K × K') × _ => (X.seeds q.1, X.sheet w a' (X.seeds q.1).2 q.2) := by
  classical
  have := Indist.chain_insert 0 (H := fun U : Finset W =>
      law fun q : (K × K') × _ => (X.seeds q.1, X.sheet w (U.piecewise a a') (X.seeds q.1).2 q.2))
    (fun x U hx _ => indist_sheet_of_one_row secure sized zero (x := x) (fun y hy => by simp [Finset.piecewise, hy])
      (by simpa [hx] using hidden x) le) Finset.univ
  simpa [-smul_add] using this

end Pke.Keys.SeededTexts
