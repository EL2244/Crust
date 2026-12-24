import Vrf.Symmetric.Keys.Proof.Stages
/-! # Theorem A -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Finset Matrix
open Vrf.Math (F2 Bits)
variable {K : Type} {l m : ℕ}

theorem Stages.Binds.mono {T : Stages} [Fintype T.A₁] [Nonempty T.A₁] [Fintype T.A₂] [Nonempty T.A₂] {ε ε'} (h : T.Binds ε)
    (l : ε ≤ ε') : T.Binds ε' := fun Ω Z V τ tab => (h Ω Z V τ tab).mono l

/-- A row times a vector. -/
def dotForm (w : Bits l) : Module.Dual F2 (Bits l) where
  toFun a := a ⬝ᵥ w
  map_add' _ _ := add_dotProduct ..
  map_smul' _ _ := smul_dotProduct ..
theorem dot_inj : (dotForm (l := l)).Injective := fun x y e => funext fun i => by
  simpa [dotForm] using LinearMap.congr_fun e (Pi.single i 1)
theorem masked_full [Fintype K] {w : K → Bits l} (hw : w.Injective) (z : K → Bits m) (r : ℕ) :
    mass (unif (Matrix (Fin m) (Fin l) F2)) {M | ∃ p, 2 ^ r < {k | z k + M *ᵥ w k = p}.ncard} ≤
      Fintype.card K ^ (r + 2) / (r + 2).factorial / 2 ^ (m * (r + 1)) := by
  refine le_trans (mass_mono _ fun M ⟨p, hp⟩ => ?_) (free_le (fun k => dotForm (w k)) z univ (r + 2))
  rw [Set.ncard_eq_toFinset_card'] at hp
  obtain ⟨U, hU, free⟩ := exists_free (dot_inj.comp hw) _ hp
  exact ⟨U, mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hU).2⟩, free, p, fun k hk =>
    (Set.mem_toFinset (s := {k | z k + M *ᵥ w k = p})).1 ((mem_powersetCard.1 hU).1 hk)⟩
theorem masked_pair {w w' : Bits l} (h : w ≠ w') (z z' : Bits m) :
    mass (unif (Matrix (Fin m) (Fin l) F2)) {M | z + M *ᵥ w = z' + M *ᵥ w'} ≤ 1 / 2 ^ m := pair_le (dot_inj.ne h) z z'
theorem lift_inj : lift.Injective := fun k k' e => by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · have := ZMod.val_lt j
    simpa [lift, this] using congrFun e ⟨j.val, by omega⟩
  · have := ZMod.val_lt j
    have a : ((64 + j.val : ℕ) : ZMod 64) = j := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
    have := congrFun e ⟨64 + j.val, by omega⟩
    simp only [lift, a] at this
    rwa [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)] at this
  · have := congrFun e ⟨192 + j.val, by omega⟩
    simp only [lift] at this
    rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), dif_neg (by omega)] at this
    simpa using this
theorem card_selfKey : Fintype.card Key = 2 ^ 136 := by simp [Key, Ascon.Lane]
theorem full_number : ((Fintype.card Key : ℝ)) ^ (10 + 2) / (10 + 2).factorial / 2 ^ (160 * (10 + 1)) ≤ 1 / 2 ^ 156 := by
  set_option exponentiation.threshold 2000 in
  rw [card_selfKey]; norm_num [Nat.factorial]
theorem pair_number : (((2 ^ 10).choose 2 : ℕ) : ℝ) / 2 ^ 160 ≤ 1 / 2 ^ 141 := by norm_num [Nat.choose_two_right]
theorem masked_binds (S : Type) {C : Type} [Fintype K] [Fintype C] [Nonempty C] {m₁ m₂ : ℕ} (r : ℕ) (z₁ : C → K → Bits m₁)
    (z₂ : C → K → Bits m₂) {w : K → Bits l} (hw : w.Injective) : (masked S z₁ z₂ w).Binds
      (max (Fintype.card K ^ (r + 2) / (r + 2).factorial / 2 ^ (m₁ * (r + 1))) ((2 ^ r).choose 2 / 2 ^ m₂)) :=
  ((masked S z₁ z₂ w).binds (2 ^ r) (δ := 1 / 2 ^ m₂) (fun c => masked_full hw (z₁ c) r) (by positivity)
    fun c k k' ne => masked_pair (hw.ne ne) _ _).mono (by rw [mul_one_div])
theorem theoremA : TheoremA := ⟨fun S _ _ _ _ _ _ _ _ r z₁ z₂ _ hw => masked_binds S r z₁ z₂ hw, fun _ =>
  (masked_binds _ 10 _ _ lift_inj).mono (max_le (full_number.trans (by norm_num)) pair_number)⟩
theorem stacked_le (m l : ℕ) : mass (unif (Matrix (Fin m) (Fin l) F2)) {M | ¬ Function.Injective M.mulVec} ≤ 2 ^ l * (1 / 2 ^ m) := by
  refine le_trans (mass_mono _ (E' := fun M => ∃ w ∈ univ.erase (0 : Bits l), 0 + M *ᵥ w = 0 + M *ᵥ 0) fun M h => ?_)
    ((mass_union _ _ _ fun w hw => masked_pair (ne_of_mem_erase hw) 0 0).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 h
    exact ⟨a - b, mem_erase.2 ⟨sub_ne_zero.2 ne, mem_univ _⟩, by rw [mulVec_sub, e, sub_self, mulVec_zero]⟩
  · exact_mod_cast (card_le_univ _).trans_eq (by simp)
theorem stacked : Stacked := (stacked_le 320 200).trans (by
  rw [show 320 = 200 + 120 from rfl, pow_add]; field_simp; rfl)
end Vrf.Symmetric.Keys
