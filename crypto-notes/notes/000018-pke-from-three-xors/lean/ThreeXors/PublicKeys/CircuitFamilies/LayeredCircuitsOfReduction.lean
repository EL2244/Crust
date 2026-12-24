import ThreeXors.GeneralTheorem.Parameters.PaddedCircuits
import ThreeXors.IndependentFactors.ShallowCircuit.ShallowLabelsFromHypotheses

/-! # A hard circuit pair

A form of Proposition 16.14. A shallow weak pseudorandom function of depth D and a hard hint problem give two layered
circuits of depth D + 11 and bounded size (`hard_circuit_pair_exists`). The pad circuit computes a weak pseudorandom
function, and the label circuit computes labels whose generalized hint problem is hard. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs.Lin
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Finset Pke.IndependentFactors.Pass
  Pke.IndependentFactors.Time Unif

/-- The function and the labels made from it both have few layers of quadratic polynomials. We write them as layered
circuits, and pad these to the prescribed shape. -/
theorem hard_circuit_pair_exists : HardCircuitPairsExist := fun R c => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨k, y₀, y₁, labels⟩ := labels
  refine ⟨k + 12, y₀, fun {n w D y g L u} hy hw hg hn hL levels hu hW hint => ?_⟩
  rw [add_mul] at hg hn hL
  have wires : k * y + w + 11 ≤ g := by omega
  have keys : w + (R + 6) ≤ g := by omega
  -- The pad circuit computes the function on prefixes of its key and its point.
  have pads : ∃ pad : Layered (Fin (2 ^ w)) (Fin (2 ^ w)) (Fin (2 * 2 ^ w + 2 ^ w)),
      Helped (Fin (4 ^ n)) (fun k x => pad.val x k (D + 11) ⟨0, Nat.add_pos_right _ (Nat.two_pow_pos _)⟩)
        (2 ^ L) (lv L) := by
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
    refine ⟨pad, ?_⟩
    simp only [val, Option.elim_some, id, eq]
    exact ((weak.cast (key := fun (k : V (2 ^ w)) i => k (i.castLE hκ)) (by fun_prop)
      (law_restrict (Fin.castLE_injective hκ)) hπ).of_card_le (by
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fun, ZMod.card]
        exact (pow_mul 2 2 n).ge.trans (pow (by omega)))).mono (pow (by omega)) (lv_le (by omega))
  -- The label circuit.
  have labs : ∃ Γ : Layered (Fin (2 ^ g)) (Fin (2 ^ g)) (Fin (2 ^ g * (R * 2 ^ w + 1))),
      ¬Solved (fun (p : V (2 ^ g) × V (2 ^ g)) j o => Γ.val p.1 p.2 (D + 11)
        (firstWires (Nat.mul_le_mul_left _ (R * 2 ^ w).le_succ) j o)) ⟨0, Nat.two_pow_pos _⟩ (2 ^ L) (lv L) := by
    obtain ⟨l, π, G, hl, hπ, tower, prog, prf⟩ := hW
    have aff {l' : ℕ} {key : V l' → V l} (hkey : IsProj key) : IsAffine fun p : V l' × V π =>
        (key p.1, fun i : Fin π => p.2 (i.castLE le_rfl)) :=
      IsProj.isAffine (.prodMk (hkey.comp IsProj.id.fst) (by fun_prop))
    -- Lengthen the keys to (R + 1) 2^w bits, and take labels of this length (Proposition 16.11).
    obtain ⟨key, hkey, ukey⟩ := exists_isProj_law_eq_unif (X := V l) (Y := V ((R + 1) * 2 ^ w))
      (by simpa using hl.trans (Nat.le_mul_of_pos_left _ R.succ_pos))
    obtain ⟨r, v, φ, v₀, size, -, towers, unsolved⟩ := labels (y := y) (m := 4 * n + 3) (L := L) (L' := 2 * L)
      (fun k x => G (key k) fun i => x (i.castLE le_rfl)) (by omega)
      (le_trans (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self) (pow hw))
      (hπ.trans (pow (by omega))) (pow (by omega)) (by omega) (by omega)
      (prf.cast hkey ukey le_rfl) (prog.comp_affine (aff hkey)) hint
    replace towers := towers _ _ (tower.comp_affine (aff hkey)) Nat.one_le_two_pow
    -- Cut each label into `R` keys, and write the result as a layered circuit.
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
    -- It has few enough wires to be padded to the prescribed shape.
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
    -- A solver for the padded labels would solve the problem of the original ones.
    refine ⟨Γ', fun solved => unsolved (.of_cut hcut uniform ?_)⟩
    simpa only [val] using reduce _ _ solved
  -- The two circuits together have size less than 4^g.
  obtain ⟨pad, weak⟩ := pads
  obtain ⟨lab, hard⟩ := labs
  have wide := keys_le ((pow_add ..).ge.trans (pow keys)) levels
  have size := size_le (Nat.two_pow_pos _) wide
  refine ⟨(2 ^ g) ^ 2 - (2 * (D + 11) + 2),
    ⟨_, _, _, _, _, _, D + 11, D + 11, lab, firstWires (Nat.mul_le_mul_left _ (R * 2 ^ w).le_succ),
      ⟨0, Nat.two_pow_pos _⟩, pad, ⟨0, Nat.add_pos_right _ (Nat.two_pow_pos _)⟩⟩, ?_,
    ⟨Nat.le_sub_of_add_le (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
    weak, hard⟩
  rw [add_assoc, Nat.sub_add_cancel (by omega), ← pow_mul, ← pow_mul]
  exact pow (le_trans (le_of_eq (by ring)) hu)

end Pke.WeakPrfs.Lin
