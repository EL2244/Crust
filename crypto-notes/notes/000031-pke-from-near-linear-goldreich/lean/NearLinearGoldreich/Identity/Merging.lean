import NearLinearGoldreich.Identity.Parameters
import Foundations.Circuit.Boolean

/-! # One digest for the sum (Section 13.4)

There are too few blocks to give a team to each of 2^B lists. So the lists are merged in pairs, B times over, and all
pairs of one stage use the same blocks. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {A W : Type} {L : Layout} {B d m t t' : ℕ}

/-- The number of bits by which one stage lengthens the lists. -/
def growthOfLists (L : Layout) (B d : ℕ) : ℕ := d / B ^ 3 + B ^ 12 + B ^ 19 * (L.f * L.f')

/-- Two lists are replaced by one, with no coefficients left over. -/
theorem merge_pair (P : Large L B d) (le : m ≤ d) (room : t + 2 * B ^ 12 ≤ L.T) (room' : t' + B ^ 19 * L.f ≤ L.T')
    {p : A × L.Row → Bool → V m} (hp : Early t t' p) :
    ∃ ζ : L.Row → (Bool → V m) → V (m + growthOfLists L B d), (Early (t + 2 * B ^ 12) (t' + B ^ 19 * L.f) fun ω : A × L.Row => ζ ω.2) ∧
      ∀ b, Via (fun ω => (p ω b, ω.2)) ≤ Via (fun ω => (ζ ω.2 (p ω), ω.2)) ⊔ (Low A L ((B ^ 3) ^ 4) ⊔ Lin A L) := by
  obtain ⟨u, W, tools, -⟩ := P.tools
  obtain ⟨ζ₁, early₁, first⟩ := digest_on_fresh_blocks (tools.digest m _ (by omega) le_rfl) (s := t + 2 * B ^ 12)
    (by rw [Fintype.card_bool, ← pow_mul]) room hp (z := fun _ => ()) fun _ _ _ => rfl
  replace hp := hp.mono (Nat.le_add_right t (2 * B ^ 12)) le_rfl
  obtain ⟨ζ₂, early₂, second⟩ := coefficients_on_fresh_blocks (t := t + 2 * B ^ 12) (t' := t') (s' := t' + B ^ 19 * L.f)
    (P.coefficients (Fintype.card (Bool × Fin m)) ((B ^ 3) ^ 6 * L.f) (by
      have := absorb P.large 0 9 d
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [pow_zero, one_mul] at this
      omega)) (le_of_eq (by ring)) room' (p := fun ω i => p ω i.1 i.2) (z := fun ω => ζ₁ ω.2 (p ω))
    (fun ω ω' h => by simp only [hp h]) fun ω ω' h => by simp only [hp h, early₁ h]
  obtain ⟨code, inj⟩ := exists_code (n := m + growthOfLists L B d) _ ((card_pair (card_strings (m + m / B ^ 3 + (B ^ 3) ^ 4))
    (card_strings ((B ^ 3) ^ 6 * L.f * B * L.f'))).trans_le (Nat.pow_le_pow_right two_pos (by
      have := Nat.div_le_div_right (c := B ^ 3) le
      rw [growthOfLists, show (B ^ 3) ^ 6 * L.f * B * L.f' = B ^ 19 * (L.f * L.f') by ring, show (B ^ 3) ^ 4 = B ^ 12 by ring]
      omega)))
  refine ⟨fun y p => code (ζ₁ y p, ζ₂ y fun i => p i.1 i.2), fun ω ω' h => ?_, fun b => ?_⟩
  · simp only [early₂ h, early₁.mono le_rfl (Nat.le_add_right t' (B ^ 19 * L.f)) h]
  replace first := first 1 (Submodule.one_le.2 fun _ _ _ => rfl) b
  rw [one_mul, one_mul] at first
  refine (Via.le_via (by read_off)).trans (first.trans (sup_le ?_ (le_sup_of_le_right le_sup_left)))
  refine (mul_le_mul' (Poly.mono le_rfl (bitsOf_le fun i => bit_mem_bitsOf (fun ω (i : Bool × Fin m) => p ω i.1 i.2) (b, i)))
    (Via.le_via (by read_off))).trans (second.trans (sup_le_sup (Via.le_via fun ω ω' h => ?_) le_sup_right))
  have e := Prod.mk.inj (inj (Prod.mk.inj h).1)
  exact Prod.ext e.2 (Prod.ext e.1 (Prod.mk.inj h).2)

/-- Any map from 2d bits to d bits has size 2^(3d). -/
theorem hasCirc_of_short {α : Type} [Bits α] [Faithful α] [Fintype α] (P : Large L B d) (card : Fintype.card α = 2 ^ len α)
    (short : len α ≤ 2 * d) (le : m ≤ d) (G : α → V m) : HasCirc G (2 ^ (3 * d)) := by
  have four : 4 ≤ d := by have := ((absorb_pow P.large 0 38).trans P.pow_le).trans (Nat.div_le_self ..); rw [pow_zero] at this; omega
  have exp : 4 * d ≤ 2 ^ d := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le four
    have := e.lt_two_pow_self
    rw [pow_add]
    omega
  refine (HasCirc.table G).mono ?_
  rw [card, show 3 * d = 2 * d + d by omega, pow_add, show len (V m) = m by simp]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos short) (by omega)

theorem exists_padding {n : ℕ} (le : m ≤ n) : ∃ pad : V m → V n, IsProj pad ∧ Function.Injective pad :=
  ⟨fun x i => if h : i.1 < m then x ⟨i, h⟩ else 0, IsProj.pi fun i => by by_cases h : i.1 < m <;> simp only [h, dite_true, dite_false] <;> fun_prop,
    fun x x' h => funext fun i => by simpa using congrFun h ⟨i, i.2.trans_le le⟩⟩

/-- 2^j lists are merged in j stages. -/
theorem merge [Bits A] (P : Large L B d) {p : W → A × L.Row → V m} (early : ∀ w, Early t t' (p w))
    (small : ∀ w y, HasCirc (fun x => p w (x, y)) (2 ^ (3 * d))) (j : ℕ) (S : Finset W) (few : #S ≤ 2 ^ j)
    (le : m + j * growthOfLists L B d ≤ d) (room : t + j * (2 * B ^ 12) ≤ L.T) (room' : t' + j * (B ^ 19 * L.f) ≤ L.T') :
    ∃ ζ : A × L.Row → V (m + j * growthOfLists L B d), Early (t + j * (2 * B ^ 12)) (t' + j * (B ^ 19 * L.f)) ζ ∧
      (∀ y, HasCirc (fun x => ζ (x, y)) (4 ^ j * 2 ^ (3 * d))) ∧
      ∀ w ∈ S, Via (fun ω => (p w ω, ω.2)) ≤ Via (fun ω => (ζ ω, ω.2)) ⊔ (Low A L ((B ^ 3) ^ 4) ⊔ Lin A L) := by
  classical
  induction j generalizing S with
  | zero =>
    rw [Nat.zero_mul (growthOfLists ..), Nat.zero_mul, Nat.zero_mul, pow_zero, one_mul]
    rcases S.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨fun _ => 0, fun _ _ _ => rfl, fun _ => (IsProj.const _).hasCirc, by simp⟩
    · exact ⟨p w, early w, small w, fun w' hw' => card_le_one.1 few w' hw' w hw ▸ le_sup_left⟩
  | succ j ih =>
    rw [add_one_mul, ← add_assoc] at le room room'
    rw [add_one_mul j (growthOfLists ..), ← add_assoc m, add_one_mul, add_one_mul, ← add_assoc t, ← add_assoc t']
    obtain ⟨half, sub, card⟩ := exists_subset_card_eq (Nat.div_le_self #S 2)
    choose ζ hζ circuit stands using fun b : Bool => ih (if b then half else S \ half)
      (by have := card_sdiff_of_subset sub; rw [pow_succ] at few; split <;> omega) (by omega) (by omega) (by omega)
    have both : Early _ _ fun ω b => ζ b ω := fun ω ω' h => funext fun b => hζ b h
    obtain ⟨G, hG, merged⟩ := merge_pair P (by omega) room room' both
    refine ⟨fun ω => G ω.2 fun b => ζ b ω, fun ω ω' h => ?_, fun y => ?_, fun w hw => ?_⟩
    · exact congr (hG h) (both.mono (Nat.le_add_right ..) (Nat.le_add_right ..) h)
    · refine ((hasCirc_of_short P (by simp [← pow_mul, mul_comm]) (by simp; omega) le (G y)).comp (HasCirc.pi_const fun b => circuit b y)).mono ?_
      have := Nat.le_mul_of_pos_left (2 ^ (3 * d)) (show 0 < 4 ^ j from Nat.pow_pos (by omega))
      rw [Fintype.card_bool, pow_succ', mul_assoc]
      omega
    · exact (stands (decide (w ∈ half)) w (by by_cases h : w ∈ half <;> simp [h, hw])).trans (sup_le (merged _) le_sup_right)

end NearLinearGoldreich.Shortening
