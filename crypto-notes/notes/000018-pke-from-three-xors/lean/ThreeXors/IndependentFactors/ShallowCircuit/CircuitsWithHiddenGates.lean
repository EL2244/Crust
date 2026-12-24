import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.GeneralTheorem.Parameters.PaddedCircuits
import ThreeXors.IndependentFactors.Shifts.Reduction.InvarianceFromHintProblem
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.HintProblem.LabelsFromOutputBlocks
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! # Hard circuit pairs

Definition 16.12 and Proposition 16.14. In a `Hidden` pair of circuits, a few numbers fix everything except the gates.
The schemes depend only on these numbers, and the gates are advice for the reduction. A shallow weak pseudorandom
function and a hard hint problem give gates for which the pair is hard (`circU`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Schemes
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Finset Pke.IndependentFactors.Pass
  Pke.IndependentFactors.Time Unif Pke.WeakPrfs Pke.WeakPrfs.Lin

/-- The gates of a circuit pair (Definition 16.12). The label circuit has `2 ^ g` public bits and as many hidden bits,
and a label consists of `R` keys. The pad circuit has keys and evaluation points of `2 ^ w` bits. -/
structure Hidden (R w g : ℕ) : Type where
  /-- The label circuit. -/
  lab : Layered (Fin (2 ^ g)) (Fin (2 ^ g)) (Fin (2 ^ g * (R * 2 ^ w + 1)))
  /-- The pad circuit, which computes the weak pseudorandom function. -/
  pad : Layered (Fin (2 ^ w)) (Fin (2 ^ w)) (Fin (2 * 2 ^ w + 2 ^ w))
  lab_inp : lab.inp = cyclicInput (Nat.two_pow_pos _)
  pad_inp : pad.inp = cyclicInput (Nat.two_pow_pos _)

/-- The circuit pair with these gates and with its outputs at level `d`. -/
def Hidden.circ {R w g : ℕ} (H : Hidden R w g) (d : ℕ) : Circuits R :=
  paddedPair R d (Nat.two_pow_pos w) (Nat.two_pow_pos g) H.lab H.pad

/-- The pair whose gates are all zero, which stands in where only the shape matters. -/
def Hidden.zero (R w g : ℕ) : Hidden R w g := ⟨⟨_, fun _ _ _ _ => .inr 0⟩, ⟨_, fun _ _ _ _ => .inr 0⟩, rfl, rfl⟩

/-- The shape of the pair is computable in polynomial time, whatever its gates are. -/
theorem uCircuits_hidden {α : Type} {e : α → Unif.Tree} {R : ℕ} {w g d : α → ℕ} (H : ∀ a, Hidden R (w a) (g a))
    (hw : PTime e fun a => 2 ^ w a) (hg : PTime e fun a => 2 ^ g a) (hd : PTime e d) :
    UCircuits e fun a => (H a).circ (d a) :=
  uCircuits_padded hw hg ((PTime.const 2).mulNat hw) hd (fun a => (H a).lab_inp) fun a => (H a).pad_inp

/-- The last claim of Proposition 16.14: the dimensions and depths of the pair add up to at most 4^g − 2. The first part
bounds a power of 4^g, with an exponent proportional to the depth, by `2 ^ u`. -/
theorem Hidden.fits {R w g c D u : ℕ} (H : Hidden R w g) (keys : w + (R + 6) ≤ g) (levels : 4 * (D + 11) + 10 ≤ 2 ^ g)
    (hu : 2 * g * (c * (2 * (D + 11) + 1)) ≤ u) :
    ((2 ^ g) ^ 2 - (2 * (D + 11) + 2) + 2 * (D + 11) + 2) ^ (c * (2 * (D + 11) + 1)) ≤ 2 ^ u ∧
      (H.circ (D + 11)).Fits ((2 ^ g) ^ 2 - (2 * (D + 11) + 2)) (2 * (D + 11)) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have wide := keys_le ((pow_add ..).ge.trans (pow keys)) levels
  have size := size_le (Nat.two_pow_pos _) wide
  refine ⟨?_, Nat.le_sub_of_add_le (by dsimp only [Hidden.circ, paddedPair]; omega),
    show 2 ≤ D + 11 by omega, show 2 ≤ D + 11 by omega, show D + 11 + (D + 11) ≤ _ by omega⟩
  rw [add_assoc, Nat.sub_add_cancel (by omega), ← pow_mul, ← pow_mul]
  exact pow (le_trans (le_of_eq (by ring)) hu)

/-- **Proposition 16.14,** with depth D + 11 in place of D + 5. A shallow generalized weak pseudorandom function and a
hard hint problem give a hard circuit pair with half as many bits of security. The function and the labels of
Proposition 16.11 are each written as a layered circuit and enlarged to the prescribed shape. -/
theorem circU (R : ℕ) : ∃ k₁ y₀ : ℕ, 2 ≤ k₁ ∧ ∀ {n w D y g L : ℕ},
    y₀ ≤ y → w + R ≤ y → k₁ * y ≤ g → k₁ * y ≤ n → k₁ * y ≤ L → HasWeakPrf n w D (2 * L) → HintHardAt y (2 * L) →
    ∃ H : Hidden R w g, HardCircuit (H.circ (D + 11)) (4 ^ n) (2 ^ L) (lv L) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨k, y₀, y₁, labels⟩ := Lin.labels
  refine ⟨k + 12, y₀, by omega, fun {n w D y g L} hy hw hg hn hL hW hint => ?_⟩
  rw [add_mul] at hg hn hL
  have wires : k * y + w + 11 ≤ g := by omega
  -- The pad circuit: write the function as a layered circuit, and enlarge it to the prescribed shape.
  have pads : ∃ pad : Layered (Fin (2 ^ w)) (Fin (2 ^ w)) (Fin (2 * 2 ^ w + 2 ^ w)),
      pad.inp = cyclicInput (Nat.two_pow_pos _) ∧ Helped (Fin (4 ^ n))
        (fun k x => pad.val x k (D + 11) ⟨0, Nat.add_pos_right _ (Nat.two_pow_pos _)⟩) (2 ^ L) (lv L) := by
    obtain ⟨κ, π, f, size, size', tower, -, weak⟩ := hW
    have hκ : κ ≤ 2 ^ w := by omega
    have hπ : π ≤ 2 ^ w := by omega
    have : Nonempty (Fin (2 ^ w)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
    obtain ⟨W, hW, Γ, top, eq⟩ := exists_layered_of_towers (Q := Fin (2 ^ w)) (I := Fin (2 ^ w)) (O := Unit)
      (φ := fun p _ => f (fun i => p.2 (i.castLE hκ)) fun i => p.1 (i.castLE hπ)) fun _ =>
        tower.comp_affine (f := fun p : V (2 ^ w) × V (2 ^ w) =>
          (fun i : Fin κ => p.2 (i.castLE hκ), fun i : Fin π => p.1 (i.castLE hπ))) (by fun_prop)
    obtain ⟨pad, first, val⟩ := Γ.exists_padded id id
      (cyclicInput_surjective (w := 2 * 2 ^ w + 2 ^ w) (Nat.two_pow_pos _) (Nat.le_add_left ..))
      (by simp only [Fintype.card_fin, Fintype.card_unit] at hW ⊢; omega) (e := D + 2) (e' := D + 11)
      (by omega) fun _ => some (top ())
    refine ⟨pad, first, ?_⟩
    simp only [val, Option.elim_some, id, eq]
    exact ((weak.cast (key := fun (k : V (2 ^ w)) i => k (i.castLE hκ)) (by fun_prop)
      (law_restrict (Fin.castLE_injective hκ)) hπ).of_card_le (by
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fun, ZMod.card]
        exact (pow_mul 2 2 n).ge.trans (pow (by omega)))).mono (pow (by omega)) (lv_le (by omega))
  -- The label circuit.
  have labs : ∃ Γ : Layered (Fin (2 ^ g)) (Fin (2 ^ g)) (Fin (2 ^ g * (R * 2 ^ w + 1))),
      Γ.inp = cyclicInput (Nat.two_pow_pos _) ∧
      ¬Solved (fun (p : V (2 ^ g) × V (2 ^ g)) j o => Γ.val p.1 p.2 (D + 11)
        (firstWires (Nat.mul_le_mul_left _ (R * 2 ^ w).le_succ) j o)) ⟨0, Nat.two_pow_pos _⟩ (2 ^ L) (lv L) := by
    obtain ⟨l, π, G, hl, hπ, tower, prog, prf⟩ := hW
    have aff {l' : ℕ} {key : V l' → V l} (hkey : IsProj key) : IsAffine fun p : V l' × V π =>
        (key p.1, fun i : Fin π => p.2 (i.castLE le_rfl)) :=
      IsProj.isAffine (.prodMk (hkey.comp IsProj.id.fst) (by fun_prop))
    -- Let the function read only a part of a longer key, and take the shallow labels of Proposition 16.11 for it.
    obtain ⟨key, hkey, ukey⟩ := exists_isProj_law_eq_unif (X := V l) (Y := V ((R + 1) * 2 ^ w))
      (by simpa using hl.trans (Nat.le_mul_of_pos_left _ R.succ_pos))
    obtain ⟨r, v, φ, v₀, size, -, towers, unsolved⟩ := labels (y := y) (m := 4 * n + 3) (L := L) (L' := 2 * L)
      (fun k x => G (key k) fun i => x (i.castLE le_rfl)) (by omega)
      (le_trans (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self) (pow hw))
      (hπ.trans (pow (by omega))) (pow (by omega)) (by omega) (by omega)
      (prf.cast hkey ukey le_rfl) (prog.comp_affine (aff hkey)) hint
    replace towers := towers _ _ (tower.comp_affine (aff hkey)) Nat.one_le_two_pow
    -- Shorten each label to `R` keys, and write the labels as a layered circuit.
    obtain ⟨cut, hcut, uniform⟩ := exists_isProj_law_eq_unif (X := Fin R × Fin (2 ^ w) → F2)
      (Y := V ((R + 1) * 2 ^ w)) (by simp [add_mul])
    have : Nonempty (Fin v) := ⟨v₀⟩
    have bound : 14 * 2 ^ w + 38 ^ 2 ≤ 2 ^ (w + 11) := by
      have := Nat.two_pow_pos (w)
      rw [pow_add]
      omega
    obtain ⟨W, hW, Γ, out, val⟩ := exists_layered_of_towers
      (φ := fun p (q : Fin v × Fin R × Fin (2 ^ w)) => cut (φ p q.1) q.2) fun q =>
        HasTowers.proj (((IsProj.apply q.2).comp hcut).comp (IsProj.apply q.1)) towers (by omega) ()
    -- Enlarge it to the prescribed shape. Neither change makes the hint problem easier.
    have room := pow wires
    have base : 2 ^ (k * y) ≤ 2 ^ g := pow (by omega)
    have narrow : W ≤ 2 ^ g * (R * 2 ^ w + 1) := by
      simp only [Fintype.card_fin, Fintype.card_prod] at hW
      rw [add_assoc, pow_add] at room
      exact hW.trans (wires_le size bound room (Nat.two_pow_pos _))
    obtain ⟨Γ', first, reduce⟩ := exists_padded_labels (e := D + 7 + 2) (e' := D + 11) Γ (fun j o => out (j, o)) v₀
      (r' := 2 ^ g) (v' := 2 ^ g) ⟨0, Nat.two_pow_pos _⟩ (by omega) (by omega) narrow le_rfl
      (cyclicInput_surjective (Nat.two_pow_pos _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      (firstWires_injective (Nat.mul_le_mul_left _ (R * 2 ^ w).le_succ))
    refine ⟨Γ', first, fun solved => unsolved (.of_cut hcut uniform ?_)⟩
    simpa only [val] using reduce _ _ solved
  obtain ⟨pad, first, weak⟩ := pads
  obtain ⟨lab, first', hard⟩ := labs
  exact ⟨⟨lab, pad, first', first⟩, weak, hard⟩

end Pke.Schemes
