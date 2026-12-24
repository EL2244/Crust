import NearLinearGoldreich.Identity.Referee.Masks

/-! # A referee and players (Lemma 14.4)

The messages of `Referee.Masks` are written over their masks, which gives one message that is a bijective image of one
long mask. -/
noncomputable section
namespace NearLinearGoldreich
open Filter Function Pke Pke.NormalForm

/-- There is a message `M x y w`, masked by a string w of u l bits, such that every function of a string x and u strings
y, of l bits each, is a function of y and the message plus functions that each ignore one of the y. -/
def HasReferee (u l : ℕ) : Prop := ∃ M : V l → (Fin u → V l) → V (u * l) → V (u * l), (∀ x y, Injective (M x y)) ∧
  ∀ Φ : V l → (Fin u → V l) → F2, ∃ (referee : (Fin u → V l) → V (u * l) → F2) (player : Fin u → V l → V (u * l) → (Fin u → V l) → F2),
    ∀ x y w, Φ x y = referee y (M x y w) + ∑ i, player i x w (update y i 0)

theorem Referee.Masks.hasReferee {t u l : ℕ} (M : Referee.Masks t l l) (hk : M.k ≤ u) (room : M.o + M.o' * M.k ≤ u * l) :
    HasReferee u l := by
  -- The long mask consists of the masks of the messages and of further bits, which are copied.
  obtain ⟨cut⟩ : Nonempty (V (u * l) ≃ (V M.o × (Fin M.k → V M.o')) × V (u * l - (M.o + M.o' * M.k))) :=
    ⟨Fintype.equivOfCardEq (by simp [← pow_mul, ← pow_add, Nat.add_sub_cancel' room])⟩
  let ζ (x : V l) (y : Fin u → V l) (w : V M.o × (Fin M.k → V M.o')) : V M.o × (Fin M.k → V M.o') :=
    (w.1 + M.first x fun i => y (i.castLE hk), fun i => w.2 i + (M.ofString (y (i.castLE hk)) x + M.ofMask (y (i.castLE hk)) w.1))
  refine ⟨fun x y w => cut.symm (ζ x y (cut w).1, (cut w).2), fun x y w w' e => ?_, fun Φ => ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (cut.symm.injective e)
    have first : (cut w).1.1 = (cut w').1.1 := add_right_cancel (congrArg Prod.fst e₁)
    refine cut.injective (Prod.ext (Prod.ext first (funext fun i => ?_)) e₂)
    have later := congrFun (congrArg Prod.snd e₁) i
    simp only [ζ, first] at later
    exact add_right_cancel later
  · have standsIn : Referee.StandsIn (fun (p : V l × V (u * l)) y => cut.symm (ζ p.1 y (cut p.2).1, (cut p.2).2)) Prod.fst := by
      refine le_trans (Via.le_via fun ω ω' e => ?_) ((M.standsIn.team (Fin.castLE_injective hk)
        (fun ω : (V l × V (u * l)) × (Fin u → V l) => (ω.1.1, (cut ω.1.2).1)) (fun _ => ()) fun ω ω' e _ => ⟨by rw [e], rfl⟩).trans
        (sup_le_sup_right (Via.le_via fun ω ω' e => ?_) _))
      · simpa using e
      · exact Prod.ext (congrArg Prod.fst (cut.symm.injective (congrArg Prod.fst e)) :) (Prod.ext rfl (congrArg Prod.snd e :))
    obtain ⟨R, Ψ, split⟩ := Referee.standsIn_iff.1 standsIn Φ
    exact ⟨fun y m => R m y, fun i x w y => Ψ i (x, w) y, fun x y w => split (x, w) y⟩

/-- **Lemma 14.4.** The number u can be an arbitrarily small power of l. -/
theorem hasReferee (A : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ l, 0 < l → l ≤ u ^ A → HasReferee u l := by
  obtain ⟨t₀, masks⟩ := eventually_atTop.1 (Referee.exists_masks (2 * 3 * A))
  obtain ⟨u₀, root⟩ := exists_root (k := 3) (by decide) (t₀ + 2)
  refine eventually_atTop.2 ⟨u₀, fun u hu l pos le => ?_⟩
  obtain ⟨t, large, low, high⟩ := root u hu
  obtain ⟨M⟩ := masks t (by omega) l l pos (le.trans (pow_le_pow_mul high A)) le_rfl
  have cube : t + t * t ≤ u := by
    have square := Nat.le_mul_self t
    have twice := Nat.mul_le_mul_left (t * t) (show 2 ≤ t by omega)
    rw [show t ^ 3 = t * t * t by ring] at low
    omega
  refine M.hasReferee (by have := M.k_le; omega) ?_
  calc M.o + M.o' * M.k ≤ l * t + l * t * t := Nat.add_le_add M.o_le (Nat.mul_le_mul M.o'_le M.k_le)
    _ = (t + t * t) * l := by ring
    _ ≤ u * l := Nat.mul_le_mul_right l cube

end NearLinearGoldreich
