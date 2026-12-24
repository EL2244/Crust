import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.Pads.TwoPartDecomposition.TwoPartFormCriterion
import ThreeXors.ThinTables.Tables.PointAlongCut

/-! # Pads from a matrix with a two-part identity

This is Proposition 18.26. A matrix is read as a table: at the point x, the coordinates in the set `Z 1 x` specify the
address and all others specify the row. The identity (18.5) then makes the table a two-part form, and Proposition 18.25
gives pads. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators

/-- A matrix θ that satisfies the identity (18.5) for every placement is, when read as a table, a two-part form for the
rules D and Z. The coordinates in the sets `D l x` are placed in the T blocks of the row. -/
theorem twoForm_of_identity {n T f A A' Λ : ℕ} (hT : 0 < T) {R P R' P' : Finset (Fin n)}
    {D : Fin T → V n → Finset (Fin n)} {Z : Fin 2 → V n → Finset (Fin n)} (hD : IsRule R P D) (hZ : IsRule R' P' Z)
    (dRP : Disjoint R P) (dRP' : Disjoint R P') (dPR' : Disjoint P R') (dPP' : Disjoint P P') (dR'P' : Disjoint R' P')
    (hf : #P ≤ f) (hA : A ≤ A') (θ : V n → V n → F2)
    (H : ∀ p : Fin n → Option (Fin T × Fin f), (∀ ξ ξ' i i' c, p ξ = some (i, c) → p ξ' = some (i', c) → ξ = ξ') →
      ∃ e : Fin (2 ^ A) → V n → (Fin T → V f) → F2, ∀ o : V n,
      ∃ (W : Fin (2 ^ A) → (Fin T → V f) → F2) (h : Fin (2 ^ Λ) → Fin T → V n → (Fin T → V f) → F2),
        (∀ ι i x y y', (∀ i', i' ≠ i → y i' = y' i') → h ι i x y = h ι i x y') ∧
        ∀ x y, θ (Generic.place p o y) x = (∑ c, e c x y * W c y) + ∑ ι, ∏ i, h ι i x y) :
    TwoForm D Z Λ A' fun x => θ (zeroOn (Z 1 x) x) (zeroOn (Z 1 x)ᶜ x) := by
  classical
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  -- The sets Ds of the rule give a placement. Take the functions of the identity for each of them.
  obtain ⟨position⟩ : Nonempty (P ↪ Fin f) := Function.Embedding.nonempty_of_card_le (by simpa using hf)
  let placement (Ds : Fin T → Finset (Fin n)) (c : Fin n) : Option (Fin T × Fin f) :=
    if h : c ∈ P ∧ ∃ l, c ∈ Ds l then some (h.2.choose, position ⟨c, h.1⟩) else none
  choose E W h ignores identity using fun Ds => H (placement Ds) fun c c' i i' q a a' => by
    unfold placement at a a'
    split at a
    · split at a'
      · exact congrArg Subtype.val (position.injective
          ((congrArg Prod.snd (Option.some.inj a)).trans (congrArg Prod.snd (Option.some.inj a')).symm))
      · cases a'
    · cases a
  -- A point x gives the blocks `y x`, the rest of the row, and the address: the paper's y(x), o(x) and ad(x).
  let y (x : V n) (l : Fin T) : V f := fun j => ∑ c : P, if c.1 ∈ D l x ∧ position c = j then x c else 0
  let rest (x : V n) : V n := fun c => if c ∈ Z 1 x ∨ ∃ l, c ∈ D l x then 0 else x c
  let address (x : V n) : V n := zeroOn (Z 1 x)ᶜ x
  -- A change of x inside P ∪ P' changes neither rule.
  have nP {c} (h : c ∈ P) : c ∉ P' := disjoint_left.1 dPP' h
  have same {x x' : V n} {A₀ : Finset (Fin n)} (hA : ∀ c ∈ A₀, c ∈ P ∨ c ∈ P') (q : ∀ c ∉ A₀, x c = x' c) :
      (∀ l, D l x = D l x') ∧ ∀ i, Z i x = Z i x' :=
    ⟨fun l => hD.reads l x x' fun c hc => q c fun h => (hA c h).elim
      (disjoint_left.1 dRP hc) (disjoint_left.1 dRP' hc),
    fun i => hZ.reads i x x' fun c hc => q c fun h => (hA c h).elim
      (disjoint_right.1 dPR' hc) (disjoint_left.1 dR'P' hc)⟩
  -- Placing the blocks in the rest gives back the row.
  have block_at (x l) (c : P) (hc : c.1 ∈ D l x) : y x l (position c) = x c :=
    (sum_eq_single_of_mem c (mem_univ c) fun c' _ ne => ite_eq_right fun q => ne (position.injective q.2)).trans
      (ite_eq_left ⟨hc, rfl⟩)
  have row_eq (x) : Generic.place (placement fun l => D l x) (rest x) (y x) = zeroOn (Z 1 x) x := funext fun c => by
    refine Eq.trans ?_ (zeroOn_apply _ _ _).symm
    unfold Generic.place placement
    by_cases h : c ∈ P ∧ ∃ l, c ∈ D l x
    · rw [dite_eq_left h, ite_eq_right fun q => nP h.1 (hZ.subset _ _ q)]
      exact block_at x _ ⟨c, h.1⟩ h.2.choose_spec
    · rw [dite_eq_right h]
      by_cases hz : c ∈ Z 1 x
      · rw [ite_eq_left hz]; exact ite_eq_left (.inl hz)
      · rw [ite_eq_right hz]; exact ite_eq_right fun q => q.elim hz fun ⟨l, hl⟩ => h ⟨hD.subset _ _ hl, l, hl⟩
  -- Each of the three parts depends on its own coordinates only.
  have block_eq {x x' : V n} {l} (q : D l x = D l x') (q' : ∀ c ∈ D l x, x c = x' c) : y x l = y x' l :=
    funext fun j => by
    show (∑ c : P, if c.1 ∈ D l x ∧ position c = j then x c else 0) =
      ∑ c : P, if c.1 ∈ D l x' ∧ position c = j then x' c else 0
    rw [← q]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : c.1 ∈ D l x ∧ position c = j
    · rw [ite_eq_left hc, ite_eq_left hc, q' c hc.1]
    · rw [ite_eq_right hc, ite_eq_right hc]
  have rest_eq {x x' : V n} (q : ∀ l, D l x = D l x') (qz : Z 1 x = Z 1 x')
      (q' : ∀ c, ¬(c ∈ Z 1 x ∨ ∃ l, c ∈ D l x) → x c = x' c) : rest x = rest x' := funext fun c => by
    show (if c ∈ Z 1 x ∨ ∃ l, c ∈ D l x then 0 else x c) = if c ∈ Z 1 x' ∨ ∃ l, c ∈ D l x' then 0 else x' c
    simp only [← q, ← qz]
    by_cases h : c ∈ Z 1 x ∨ ∃ l, c ∈ D l x
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, q' c h]
  have address_eq {x x' : V n} (qz : Z 1 x = Z 1 x') (q' : ∀ c ∈ Z 1 x, x c = x' c) : address x = address x' :=
    funext fun c => by
    show zeroOn (Z 1 x)ᶜ x c = zeroOn (Z 1 x')ᶜ x' c
    rw [← qz, zeroOn_apply, zeroOn_apply]
    by_cases h : c ∈ (Z 1 x)ᶜ
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, q' c (by simpa using h)]
  refine twoForm_mk (J₁ := Fin (2 ^ Λ)) (J₂ := Fin (2 ^ A)) (Fintype.card_fin _).le
    ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right two_pos hA))
    (fun j l x => h (fun l => D l x) (rest x) j l (address x) (y x))
    (fun j x => E (fun l => D l x) j (address x) (y x))
    (fun j x => W (fun l => D l x) (rest x) j (y x))
    (fun j l x x' q => ?_) (fun j x x' q => ?_) (fun j x x' q => ?_) ?_
  -- A change inside `D l x` affects only block number l, which the factor h ignores.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inl (hD.subset _ _ hc)) q
    have e₁ := rest_eq sD (sZ 1) fun c hc => q c fun h => hc (.inr ⟨l, h⟩)
    have e₂ := address_eq (sZ 1) fun c hc => q c fun h => nP (hD.subset _ _ h) (hZ.subset _ _ hc)
    show h (fun l => D l x) (rest x) j l (address x) (y x) = h (fun l => D l x') (rest x') j l (address x') (y x')
    rw [e₁, e₂, funext sD]
    exact ignores _ _ _ _ _ _ _ fun l' ne => block_eq (sD l') fun c hc =>
      q c (disjoint_left.1 (hD.disjoint x l' l ne) hc)
  -- A change inside `Z 0 x` preserves the address and the blocks, on which e depends.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inr (hZ.subset _ _ hc)) q
    have e₂ := address_eq (sZ 1) fun c hc => q c (disjoint_left.1 (hZ.disjoint x 1 0 (by decide)) hc)
    have e₄ : y x = y x' := funext fun l => block_eq (sD l) fun c hc =>
      q c fun h => nP (hD.subset _ _ hc) (hZ.subset _ _ h)
    show E (fun l => D l x) j (address x) (y x) = E (fun l => D l x') j (address x') (y x')
    rw [e₂, e₄, funext sD]
  -- A change inside `Z 1 x` preserves the rest and the blocks, on which W depends.
  · obtain ⟨sD, sZ⟩ := same (fun c hc => .inr (hZ.subset _ _ hc)) q
    have e₁ := rest_eq sD (sZ 1) fun c hc => q c fun h => hc (.inl h)
    have e₄ : y x = y x' := funext fun l => block_eq (sD l) fun c hc =>
      q c fun h => nP (hD.subset _ _ hc) (hZ.subset _ _ h)
    show W (fun l => D l x) (rest x) j (y x) = W (fun l => D l x') (rest x') j (y x')
    rw [e₁, e₄, funext sD]
  -- The identity itself.
  · funext x
    simp only [Pi.add_apply, Finset.sum_apply, Finset.prod_apply, Pi.mul_apply]
    rw [← row_eq x]
    exact (identity _ _ _ _).trans (add_comm ..)

/-- The tables of an array can be read from one matrix in such a way that no entry of the matrix is read twice. So the
array is pseudorandom if the matrix is. -/
theorem exists_distinct_entries {v n : ℕ} (h : v + v ≤ n) : ∃ addr : V v × V v → V n, ∀ Z : V n → Finset (Fin n),
    Function.Injective fun q : (V v × V v) × V n => (addr q.1, zeroOn (Z q.2) q.2, zeroOn (Z q.2)ᶜ q.2) := by
  obtain ⟨ι⟩ : Nonempty (V v × V v ↪ V n) := Function.Embedding.nonempty_of_card_le (by
    simpa [← pow_add] using Nat.pow_le_pow_right two_pos h)
  refine ⟨ι, fun Z q q' e => Prod.ext (ι.injective (congrArg Prod.fst e)) ?_⟩
  have h2 := congrArg (fun p => p.2.1) e
  have h3 := congrArg (fun p => p.2.2) e
  dsimp only at h2 h3
  rw [← zeroOn_add_zeroOn_compl (Z q.2) q.2, h2, h3, zeroOn_add_zeroOn_compl]

/-- Given the two rules, take the matrix for the block length f = #(G 1) + b, and read the array from it. -/
theorem rowsSt (Fi : TreeFitsCoordinates) (Fo : TwoPartFormsGivePads) : TwoPartIdentityGivesPads := by
  intro κ j z n T τ Λ b s ε room hb H
  have short := (Fi κ j z n room.2.2.1 room.1 room.2.1 room.2.2.2.1).short
  have ul : 2 ^ j * z ≤ 2 ^ j * (2 ^ j * z) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
  refine Fo κ j z n (τ + 1) Λ s ε (Fin T) (by rwa [Fintype.card_fin]) fun G D Z dj hD hZ => ?_
  have cG : #(G 1) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  obtain ⟨Ω, fin, ne, θ, prf, H⟩ := H (#(G 1) + b) (by omega) (by omega)
  obtain ⟨addr, inj⟩ := exists_distinct_entries (v := 4 * (2 ^ j * (2 ^ j * z))) (n := n) (by omega)
  refine ⟨Ω, fin, ne, _, (prf.restrict (inj (Z 1))).curry, fun k i => ?_⟩
  refine twoForm_of_identity room.2.2.2.2.1 hD hZ (dj (by decide)) (dj (by decide)) (dj (by decide)) (dj (by decide))
    (dj (by decide)) (Nat.le_add_right _ b) ?_ (fun o x => θ k (addr i, o, x)) fun p hp => H k p hp (addr i)
  have := Nat.mul_le_mul_left τ (Nat.add_le_add_left hb #(G 1))
  rw [add_mul τ]
  omega

end Pke.GeneralProof
