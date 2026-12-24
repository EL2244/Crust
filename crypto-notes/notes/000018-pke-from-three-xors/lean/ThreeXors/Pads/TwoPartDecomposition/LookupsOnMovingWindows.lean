import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.TwoPartFormCriterion
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies

/-! # Reading a lookup matrix as a table

The proofs of Proposition 18.26 and Theorem 18.27 read a matrix as a table. At the point x, the coordinates in the
window Z₁(x) give the address and the others give the row. Those in the windows Dᵢ(x) are the blocks of the row. The
two-part decomposition then makes this table a two-part form (`glueSt`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Halving
open Finset Notions Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators

/-- Apply the decomposition for each summand, each function index and each value of the row outside the blocks. A
player's factor ignores its block. Of the referee's factors, one ignores the address, and the other reads only the
address and the blocks, so that it is blind to `Z 0`. -/
theorem glueSt : Halving.LookupsHaveTwoPartForm := by
  intro n K b La ν e A B L _ _ R P R' P' D Z ptr lab Φ S hD hZ dRP dRP' dPR' dPP' dR'P' hν ⟨E, hζ⟩
  classical
  -- Blocks and pointers both become strings of #P + b + 1 bits.
  obtain ⟨em⟩ : Nonempty (P ↪ Fin (#P + b + 1)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨code, hcode⟩ : ∃ code : Fin n → Fin (#P + b + 1), ∀ c ∈ P, ∀ c' ∈ P, code c = code c' → c = c' :=
    ⟨fun c => if h : c ∈ P then em ⟨c, h⟩ else ⟨0, Nat.succ_pos _⟩, fun c hc c' hc' q => by
      simp only [dite_eq_left hc, dite_eq_left hc'] at q
      exact congrArg Subtype.val (em.injective q)⟩
  obtain ⟨pad, cut, hcut⟩ : ∃ (pad : V b → V (#P + b + 1)) (cut : V (#P + b + 1) → V b), ∀ v, cut (pad v) = v :=
    ⟨fun v j => if h : j.1 < b then v ⟨j.1, h⟩ else 0, fun v j => v ⟨j.1, by have := j.2; omega⟩,
      fun v => funext fun j => dite_eq_left j.2⟩
  -- A point consists of the blocks y, the rest of the row, and the address.
  let y (x : V n) (l : L) : V (#P + b + 1) := fun j => ∑ c ∈ D l x, if code c = j then x c else 0
  let rest (x : V n) : V n := fun c => if c ∈ Z 1 x ∨ ∃ l, c ∈ D l x then 0 else x c
  let address (x : V n) : V n := zeroOn (Z 1 x)ᶜ x
  let row (o : V n) (w : L → V (#P + b + 1)) : V n := fun c => o c + ∑ l, if c ∈ D l o then w l (code c) else 0
  have nP {c} (h : c ∈ P) : c ∉ P' := disjoint_left.1 dPP' h
  -- A change inside P or P' does not move the windows.
  have same {x x' : V n} {A₀ : Finset (Fin n)} (hA : ∀ c ∈ A₀, c ∈ P ∨ c ∈ P') (q : ∀ c ∉ A₀, x c = x' c) :
      (∀ l, D l x = D l x') ∧ ∀ i, Z i x = Z i x' :=
    ⟨fun l => hD.reads l x x' fun c hc => q c fun h => (hA c h).elim (disjoint_left.1 dRP hc) (disjoint_left.1 dRP' hc),
      fun i => hZ.reads i x x' fun c hc => q c fun h =>
        (hA c h).elim (disjoint_right.1 dPR' hc) (disjoint_left.1 dR'P' hc)⟩
  -- The row can be put together from the blocks and the rest.
  have D_rest (x l) : D l (rest x) = D l x := hD.reads l _ _ fun c hc => ite_eq_right fun h =>
    h.elim (fun h => disjoint_left.1 dRP' hc (hZ.subset _ _ h)) fun ⟨l', h⟩ => disjoint_left.1 dRP hc (hD.subset _ _ h)
  have y_code (x l c) (hc : c ∈ D l x) : y x l (code c) = x c :=
    (sum_eq_single_of_mem c hc fun c' hc' ne => ite_eq_right fun q =>
      ne (hcode _ (hD.subset _ _ hc') _ (hD.subset _ _ hc) q)).trans (ite_eq_left rfl)
  have row_eq (x) : row (rest x) (y x) = zeroOn (Z 1 x) x := funext fun c => by
    rw [zeroOn_apply]
    show rest x c + (∑ l, if c ∈ D l (rest x) then y x l (code c) else 0) = _
    simp only [D_rest]
    by_cases h : ∃ l, c ∈ D l x
    · obtain ⟨l, hl⟩ := h
      have h0 : rest x c = 0 := ite_eq_left (.inr ⟨l, hl⟩)
      rw [h0, zero_add, ite_eq_right fun h => nP (hD.subset _ _ hl) (hZ.subset _ _ h),
        sum_eq_single_of_mem l (mem_univ l) fun l' _ ne => ite_eq_right (disjoint_right.1 (hD.disjoint x l' l ne) hl),
        ite_eq_left hl, y_code x l c hl]
    · rw [sum_eq_zero fun l _ => ite_eq_right fun hl => h ⟨l, hl⟩, add_zero]
      by_cases hz : c ∈ Z 1 x
      · rw [ite_eq_left hz]; exact ite_eq_left (.inl hz)
      · rw [ite_eq_right hz]; exact ite_eq_right fun q => q.elim hz h
  -- Each of the three pieces reads only its own coordinates.
  have y_congr {x x' : V n} {l} (q : D l x = D l x') (q' : ∀ c ∈ D l x, x c = x' c) :
      y x l = y x' l := funext fun j => by
    show (∑ c ∈ D l x, if code c = j then x c else 0) = ∑ c ∈ D l x', if code c = j then x' c else 0
    rw [← q]
    exact sum_congr rfl fun c hc => by rw [q' c hc]
  have rest_congr {x x' : V n} (q : ∀ l, D l x = D l x') (qz : Z 1 x = Z 1 x')
      (q' : ∀ c, ¬(c ∈ Z 1 x ∨ ∃ l, c ∈ D l x) → x c = x' c) : rest x = rest x' := funext fun c => by
    show (if c ∈ Z 1 x ∨ ∃ l, c ∈ D l x then 0 else x c) = if c ∈ Z 1 x' ∨ ∃ l, c ∈ D l x' then 0 else x' c
    simp only [← q, ← qz]
    by_cases h : c ∈ Z 1 x ∨ ∃ l, c ∈ D l x
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, q' c h]
  have address_congr {x x' : V n} (qz : Z 1 x = Z 1 x') (q' : ∀ c ∈ Z 1 x, x c = x' c) :
      address x = address x' := funext fun c => by
    show zeroOn (Z 1 x)ᶜ x c = zeroOn (Z 1 x')ᶜ x' c
    rw [← qz, zeroOn_apply, zeroOn_apply]
    by_cases h : c ∈ (Z 1 x)ᶜ
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, q' c (by simpa using h)]
  -- Decompose each summand, for each function index and each value of the rest of the row.
  choose W h hb hid using fun (o : V n) (i : Fin ν) (c : V La) => hζ (Φ c) fun p w => S i (row o w) (cut p)
  let pointers (i : Fin ν) (x : V n) : Fin K → V (#P + b + 1) := fun a => pad (ptr i (address x) a)
  refine twoForm_mk (J₁ := Fin ν × Fin (2 ^ B)) (J₂ := Fin ν × V La × Fin (2 ^ A)) ?_ ?_
    (fun j l x => h (rest x) j.1 (lab j.1 (address x)) j.2 l (pointers j.1 x) (y x))
    (fun j x => (if lab j.1 (address x) = j.2.1 then 1 else 0) * E j.2.2 (pointers j.1 x) (y x))
    (fun j x => W (rest x) j.1 j.2.1 j.2.2 (y x))
    (fun j l x x' q => ?_) (fun j x x' q => ?_) (fun j x x' q => ?_) ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add 2 _ e, mul_comm]
    exact Nat.mul_le_mul_left _ hν
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    calc _ ≤ 2 ^ e * (2 ^ La * 2 ^ A) := Nat.mul_le_mul_right _ hν
      _ = _ := by rw [pow_add, pow_add]; ring
  -- A change inside D l changes only the block l, which the factor l ignores.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inl (hD.subset _ _ hc)) q
    have e₁ := rest_congr sD (sZ 1) fun c hc => q c fun h => hc (.inr ⟨l, h⟩)
    have e₂ := address_congr (sZ 1) fun c hc => q c fun h => nP (hD.subset _ _ h) (hZ.subset _ _ hc)
    have e₃ : pointers j.1 x = pointers j.1 x' := by simp only [pointers, e₂]
    show h (rest x) j.1 (lab j.1 (address x)) j.2 l (pointers j.1 x) (y x) =
      h (rest x') j.1 (lab j.1 (address x')) j.2 l (pointers j.1 x') (y x')
    rw [e₁, e₂, e₃]
    exact hb _ _ _ _ _ _ _ _ fun l' ne => y_congr (sD l') fun c hc => q c (disjoint_left.1 (hD.disjoint x l' l ne) hc)
  -- A change inside Z 0 preserves the address and the blocks.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inr (hZ.subset _ _ hc)) q
    have e₂ := address_congr (sZ 1) fun c hc => q c (disjoint_left.1 (hZ.disjoint x 1 0 (by decide)) hc)
    have e₃ : pointers j.1 x = pointers j.1 x' := by simp only [pointers, e₂]
    have e₄ : y x = y x' := funext fun l =>
      y_congr (sD l) fun c hc => q c fun h => nP (hD.subset _ _ hc) (hZ.subset _ _ h)
    show (if lab j.1 (address x) = j.2.1 then (1 : F2) else 0) * E j.2.2 (pointers j.1 x) (y x) =
      (if lab j.1 (address x') = j.2.1 then 1 else 0) * E j.2.2 (pointers j.1 x') (y x')
    rw [e₂, e₃, e₄]
  -- A change inside Z 1 preserves the blocks and the rest of the row.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inr (hZ.subset _ _ hc)) q
    have e₁ := rest_congr sD (sZ 1) fun c hc => q c fun h => hc (.inl h)
    have e₄ : y x = y x' := funext fun l =>
      y_congr (sD l) fun c hc => q c fun h => nP (hD.subset _ _ hc) (hZ.subset _ _ h)
    show W (rest x) j.1 j.2.1 j.2.2 (y x) = W (rest x') j.1 j.2.1 j.2.2 (y x')
    rw [e₁, e₄]
  -- The two-part decomposition is the required identity.
  · funext x
    simp only [Pi.add_apply, Finset.sum_apply, Finset.prod_apply, Pi.mul_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have id := hid (rest x) i (lab i (address x)) (pointers i x) (y x)
    simp only [pointers, hcut, row_eq] at id
    refine id.trans ((add_comm _ _).trans (congrArg₂ (· + ·) rfl ?_))
    rw [Fintype.sum_prod_type]
    refine (Eq.trans (sum_eq_single_of_mem (lab i (address x)) (mem_univ _) fun c _ ne => ?_) ?_).symm
    · exact sum_eq_zero fun r _ => by rw [ite_eq_right fun q => ne q.symm, zero_mul, zero_mul]
    · exact sum_congr rfl fun r _ => by rw [ite_eq_left rfl, one_mul]

end Pke.Halving
