import Vrf.Ring.Quantum.Proof.IdealBase
import Vrf.Symmetric.Keys.Proof.PlantLeaf
/-! # Twins: a planting on the permutation alone, indexed by a block and a difference of keys -/
noncomputable section
namespace Vrf.Ring.QIdeal
open Common Classical Function Vrf.Ideal Vrf.Qrom Fintype Vrf.Core Vrf.Symmetric.Keys Equiv Finset
open Symmetric.Ideal (join)
open scoped ENNReal
variable {Ω B K : Type} [Fintype B] [AddCommGroup B] [Fintype K] [AddCommGroup K] (i o : K →+ B)

/-- At (x, δ), the block x + in δ gets the answer P x − out δ. -/
def twins : Simple (Perm B) Ω (B × B) where
  ι := B × K
  ω := 1 / (2 * (card B - 1 : ℕ))
  pos := by positivity
  ok _ c := c.2 ≠ 0
  alt P _ c := plantAt P (c.1 + i c.2) (P c.1 - o c.2)
  out P _ c y := ∃ k, y.1 + i k = c.1 ∧ P c.1 + o k = y.2
theorem per (n : ℝ) : (twins (Ω := Ω) i o).ω * (card K - 1 : ℕ) * n = n / 2 * ((card K - 1) / (card B - 1)) := by
  simp only [twins]
  rw [Nat.cast_sub card_pos, Nat.cast_sub card_pos]; push_cast
  generalize (card B : ℝ) - 1 = x; ring
variable {i}
theorem hard (hi : Injective i) (τ : PMF Ω) (size : card K * card B ^ 2 * (card K).choose 5 ≤ (card B).descFactorial 5) :
    Even (unif (Perm B)) (V := fun _ => B) both τ (fun P _ (y : B × B) => Twice fun k => P (y.1 + i k) + o k = y.2) 3
      ((card K - 1) / (card B - 1)) := by
  have w0 : (0 : ℝ) ≤ (card K - 1) / (card B - 1) := by
    have a := per (Ω := Ω) i o 2; have := (twins (Ω := Ω) i o).pos
    rw [div_self two_ne_zero, one_mul] at a; rw [← a]; positivity
  refine (twins i o).hard both τ w0 (fun P w y two => ?_) (fun P w z => ofReal_count (twins i o).pos ?_) (mean_const _ _).le ?_
  · refine Simple.reach_two (S := twins i o) (fun c : Unit × K × K => (y.1 + i c.2.2, c.2.1 - c.2.2)) (fun c c' e => ?_) (p := ()) two
      (card B - 1) ?_ fun k k' ne a a' => ?_
    · have e₂ := hi (add_left_cancel (congrArg Prod.fst e))
      have e₁ : c.2.1 - c.2.2 = c'.2.1 - c'.2.2 := congrArg Prod.snd e
      rw [e₂] at e₁
      exact Prod.ext rfl (Prod.ext (sub_left_injective e₁) e₂)
    · obtain ⟨k, k', ne, -⟩ := two
      have : 0 < card B - 1 := Nat.sub_pos_of_lt (one_lt_card_iff.2 ⟨_, _, hi.ne ne⟩)
      simp only [twins]; field_simp; rfl
    have keep (v : {v // v ≠ P (y.1 + i k')}) : plantAt P (y.1 + i k) v (y.1 + i k') = P (y.1 + i k') :=
      plantAt_other (fun e => ne (hi (add_left_cancel e)).symm) v.2.symm
    refine ⟨{v // v ≠ P (y.1 + i k')}, inferInstance, fun v => plantAt P (y.1 + i k) v, fun v v' e => Subtype.ext ?_, by simp,
      fun v => ⟨sub_ne_zero.2 ne, ?_, k', rfl, by rw [keep, a']⟩⟩
    · simpa using DFunLike.congr_fun e (y.1 + i k)
    · simp only [twins, keep]
      rw [show y.1 + i k' + i (k - k') = y.1 + i k by rw [map_sub]; abel]
      exact plantAt_back' (by rw [map_sub, eq_sub_of_add_eq a, eq_sub_of_add_eq a']; abel) _
  · set x₀ := src P z
    have : {c | (twins i o).ok w c ∧ both ((twins i o).alt P w c) z ≠ both P z}.ncard ≤ (card K - 1) * 2 := by
      refine (ncard_cover (univ.erase (0 : K)) (fun δ => {(x₀ - i δ, δ), (P.symm (P x₀ + o δ), δ)}) 2 (fun c hc => ⟨c.2, mem_erase.2 ⟨hc.1, mem_univ _⟩, ?_⟩)
        fun δ _ => (Set.ncard_insert_le _ _).trans (by simp)).trans_eq (by rw [card_erase_of_mem (mem_univ _), card_univ])
      rcases plantAt_ne (both_ne hc.2) with e | e
      · exact .inl (Prod.ext (eq_sub_of_add_eq e.symm) rfl)
      · exact .inr (Prod.ext (by rw [eq_symm_apply]; exact (eq_add_of_sub_eq e.symm)) rfl)
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 this) (twins i o).pos).trans_eq ?_
    rw [Nat.cast_mul, ← mul_assoc, per]; norm_num
  let Q (u : Perm B × Ω) (y : B × B) := {k | u.1 (y.1 + i k) + o k = y.2}
  refine heap_le _ _ (fun u c => (Q u c).ncard) (card K - 1) (twins i o).pos (fun u y => ?_)
    (mean_keys _ Q (x := card (B × B) * ((card K).choose 5 * (1 / (card B).descFactorial 5))) ?_ ?_) ?_
  · rw [Set.ncard_eq_toFinset_card' (Q u y)]
    refine ncard_cover _ (fun k => (fun δ => (y.1 + i k, δ)) '' (univ.erase (0 : K))) _ (fun c ⟨ne, k, e, e'⟩ =>
      ⟨k, by simpa [Q, e] using e', c.2, mem_coe.2 (mem_erase.2 ⟨ne, mem_univ _⟩), by rw [e]⟩) fun k _ => (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset, card_erase_of_mem (mem_univ _), card_univ]
  · rw [mass_eq, mean_pair]; simp only [Q, mean_const]; rw [← mass_eq]
    refine le_trans (mass_mono _ fun E ⟨c, hc⟩ => ⟨c, mem_univ c, five_of hc⟩)
      (mass_union _ _ _ fun c _ => (mass_union _ _ _ fun A hA => ?_).trans_eq (by rw [card_powersetCard, card_univ]))
    have := perm_le (x := fun k : A => c.1 + i k) (fun _ _ e => Subtype.ext (hi (add_left_cancel e))) fun k => c.2 - o k
    rw [card_coe, (mem_powersetCard.1 hA).2] at this
    rw [mass_eq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (mean_ind_mono _ fun P _ h (k : A) => eq_sub_of_add_eq (h k k.2)) this)
  · have : (_ : ℝ) ≤ _ := Nat.cast_le.2 size
    simp only [card_prod, one_div]
    push_cast at this ⊢
    rw [← mul_assoc, ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · rw [per]; push_cast; nlinarith

variable {W₀ : Ideal.World} {A G : Type} [Fintype A] {RG : G → Type}
/-- Calls of the permutation go to the left. -/
def route : (c : (ideal W₀ A B).Z ⊕ G) → Prog ((Bool × B) ⊕ (ideal W₀ A B).Z ⊕ G) (Two (fun _ => B) (Two (ideal W₀ A B).R RG)) (Two (ideal W₀ A B).R RG c)
  | .inl (.inl (.inr (.inl x))) => .ask (.inl (true, x)) .ret
  | .inl (.inl (.inr (.inr x))) => .ask (.inl (false, x)) .ret
  | c => .ask (.inr c) .ret
theorem mean_ideal (φ : (ideal W₀ A B).Ω → ℝ≥0∞) :
    mean (ideal W₀ A B).μ φ = mean (unif (A → B)) fun H => mean (unif (Perm B)) fun P => mean W₀.μ fun w => φ ((H, P), w) := by
  simp
theorem twin_le : IdealTwin := by
  intro W₀ A B K G _ _ _ _ _ RG i o E hi t size L j q d h n ⟨c, few⟩
  refine chance_le t fun s => ?_
  let tab (w : (A → B) × W₀.Ω) := join ((ideal W₀ A B).g ((w.1, 1), w.2)) s
  have := (hard o hi (pair (unif (A → B)) W₀.μ) size _ _ _ tab (fun w (l : List (A × B)) => ((l.take n).map fun c => (w.1 c.1, c.2)).toFinset) n
    fun w l => (List.toFinset_card_le _).trans (by simp)).1 (L.via route) (j * 1) q d (1 * h) (c.via fun x => by
      rcases x with ((_ | _ | _) | _) | _ <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩)
  simp only [mul_one, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  refine le_trans (ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_) this
  rw [onTable, mean_ideal, mean_comm]
  simp only [mean_pair]
  refine mean_mono _ fun P _ => mean_mono _ fun H _ => mean_mono _ fun w _ => ?_
  rw [fixed_through (join ((ideal W₀ A B).g ((H, P), w)) s) _ route fun x => by rcases x with ((_ | _ | _) | _) | _ <;> rfl,
    Symmetric.Ideal.mean_fixed_map]
  refine mean_mono _ fun l hl => ind_mono fun ⟨c, hc, k, k', ne, e⟩ => ⟨(H c.1, c.2), ?_, k, k', ne, e⟩
  rw [List.take_of_length_le (fixed_leaves few _ l hl)]
  exact List.mem_toFinset.2 (List.mem_map_of_mem hc)
end Vrf.Ring.QIdeal
