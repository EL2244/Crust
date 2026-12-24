import Vrf.Select.Main
import Vrf.Select.Witness.Chains
import Vrf.Select.Witness.Expand
/-! # Grinding by a cipher with a digest and the hash for Δ, and pins for the bounds of the chain lemma -/
noncomputable section
namespace Vrf.Select.Witness
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
attribute [-instance] Subtype.instDecidableEq

/-! ## Pins -/
/-- The factor for digests on one oracle, written out for two and three digests. -/
theorem shared_pin (W ε M : ℝ) : sharedBound W ε M 2 = (1 + 4 * ((4 * W) ^ 2 / M)) * W * (√ε + 2 * √W / √M) ^ 2 ∧
    sharedBound W ε M 3 = (1 + 12 * ((4 * W) ^ 2 / M) + 27 / 2 * ((4 * W) ^ 3 / M ^ 2)) * W * (√ε + 3 * √W / √M) ^ 2 := by
  constructor <;> simp [sharedBound, show Finset.Icc 2 3 = {2, 3} from rfl, Nat.factorial] <;> left <;> left <;> ring
/-- Twelve digests of 256 bits on one oracle, the share 2^-128 and the work 2^120: the bound lies between 1/12 and 1/11. -/
theorem shared_numbers : 1 / 12 ≤ sharedBound (2 ^ 120) (1 / 2 ^ 128) (2 ^ 256) 12 ∧
    sharedBound (2 ^ 120) (1 / 2 ^ 128) (2 ^ 256) 12 ≤ 1 / 11 := by
  have a : √((2 : ℝ) ^ 120) = 2 ^ 60 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : √((1 : ℝ) / 2 ^ 128) = 1 / 2 ^ 64 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have c : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [sharedBound, a, b, c, show Finset.Icc 2 (max 12 2) = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} from rfl]
  norm_num [Nat.factorial]
/-- On the chain of two digests a classical player with h calls wins with chance at most (h + 3)/2^128 + 3 (h + 3)²/2^257. -/
theorem classical_at (f : (Fin 2 → Pt (Fin (2 ^ 256))) → Fin (2 ^ 128)) (α : Type) (p : Prog (_ ⊕ Empty) (Two _ fun _ => Unit) α)
    (test) (script : α → _ × _) (h : ℕ) (hp : Law.Calls Sum.isLeft p h)
    (imp : Implies (fun _ => unif _) Env.closed p test fun g y => (two f).Hit g (script y).1 (script y).2) :
    passes (fun _ => unif _) Env.closed p test ≤ .ofReal ((h + 3) / 2 ^ 128 + 3 * (h + 3) ^ 2 / (2 * 2 ^ 256)) := by
  refine (digestsClassical h True _ _ _ α _ _ 2 _ (two f) _ Env.closed all all p test script ∅ (fun _ => False) _ (2 ^ 256) 0
    (by positivity) (by positivity) le_rfl (by simp [ind]) (fun _ => (two_at f).2) (two_at f).1 (fun _ => (two_ok f).2)
    (stillTabled _ _ _ _ fun x => x.elim) (by convert hp using 1; funext x; cases x <;> rfl) fun g a y b c => .inr (imp g a y b c)).trans (le_of_eq ?_)
  congr 1; simp only [if_true]; push_cast; ring

/-! ## A message, its digest h, the cipher under h at the counter i, and the hash for Δ -/
section
variable {H I R C : Type} [AddCommGroup R] [Fintype H] [Nonempty H] [Fintype I] [Nonempty I] [Fintype R] [Fintype C] [Nonempty C]
abbrev Hashes (H I C : Type) : Unit ⊕ H × I → Type := Two (fun _ => H) fun _ => C
instance (z) : Fintype (WithF (Hashes H I C) H I R z) := by rcases z with (z | z) | z <;> infer_instance
def laws : (z : Unit ⊕ H × I) → PMF (Hashes H I C z) | .inl _ => unif H | .inr _ => unif C
/-- A valid counter whose Δ is c wins. -/
def ground (T : H → I → Set (I × R)) (c : C) (π : H → Equiv.Perm (I × R)) :
    Chain (WithF (Hashes H I C) H I R) (Unit ⊕ H × I) (J := 1) fun _ => H where
  cell := Sum.elim id .inr
  uses _ _ := True
  kind z _ := z = .inl (.inl ())
  digest _ z v := match z, v with | .inl (.inl _), v => v | _, _ => Classical.arbitrary _
  want _ _ k := k.elim (fun _ => Classical.arbitrary _) Prod.fst
  lucky t m k := m 0 = .inl (.inl ()) ∧ ∃ y, k = .inr y ∧ shifted π (fun u => t (.inr u)) y.1 (y.2, 0) ∈ T y.1 y.2 ∧ t (.inl (.inr y)) = c
instance (T : H → I → Set (I × R)) (c : C) (π k) : Fintype ((ground T c π).Cell k) := Fintype.ofFinite _
/-- The player tries the counter i. -/
def tries (i : I) : Prog _ (WithCipher (Hashes H I C) (fun _ : Empty => Unit) H I R) (H × (I × R) × C) :=
  .ask (.inl (.inl (.inl ()))) fun h => .ask (.inr (h, true, i, 0)) fun y => .ask (.inl (.inl (.inr (h, i)))) fun c => .ret (h, y, c)
theorem tries_le (hH : Fintype.card H = 2 ^ 256) (hI : Fintype.card I = 2 ^ 32) (hR : Fintype.card R = 2 ^ 96)
    (T : H → I → Set (I × R)) {ρ : ℝ} (hρ : 1 / 2 ^ 32 ≤ ρ) (hT : ∀ h i, Core.mass (unif _) (T h i) ≤ ρ) (c : C) (i : I) :
    (Core.beside (Core.beside (.random laws) Env.closed) (Core.idealCipher H (I × R))).Pr
      ((fun y => y.2.1 ∈ T y.1 i ∧ y.2.2 = c) <$> tries i) ≤
    chainBound (Core.work (0 : ℕ) (0 : ℕ) ((3 : ℕ) + 1)) ((1 + 1 / 2 ^ 20) * ρ * (1 / Fintype.card C)) (2 ^ 256) 1 + Real.exp (-2 ^ 22) := by
  refine grindingAny.2 _ _ H I R _ _ _ _ 1 _ (ground T c) laws Env.closed all all all (tries i) _
    (fun _ y => (fun _ => .inl (.inl ()), .inr (y.1, i))) T (·.elim (fun _ => Classical.arbitrary _) id) id
    (fun _ t _ k => ∃ y, k = .inr y ∧ t (.inl (.inr y)) = c) 0 0 3 ρ (1 / Fintype.card C) (by positivity) hH hI hR hρ hT (fun _ => hH)
    (stillTabled _ _ _ _ fun x => x.elim)
    ((Counted.classical (p := tries i) (h := 3) ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩).mono zero_le_one le_rfl le_rfl le_rfl)
    fun π => ⟨funext fun z => by cases z <;> rfl, ⟨?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ e l => ⟨e 0 trivial ▸ l.1, l.2⟩, ?_,
      fun _ _ _ => (mean_ind_le_one ..).trans (by simp)⟩, fun _ _ _ _ _ => Subsingleton.elim .., ?_, fun t m k => ?_, fun g _ y hy t => ?_⟩
  · rintro _ _ rfl
    refine ⟨rfl, PMF.map_id _, ?_⟩
    rintro (z | z) e
    exacts [congrArg _ e, nomatch e]
  · rintro g m _ ⟨a, y, rfl, -⟩
    exact ⟨rfl, fun j _ e => by rw [Subsingleton.elim j 0, a] at e; cases e⟩
  · rintro t m _ ⟨-, y, rfl, a, b⟩
    exact ⟨rfl, rfl, a, y, rfl, b⟩
  · rcases k with x | x
    · rw [(mean_ind_eq_zero ..).2 fun _ _ ⟨_, e, _⟩ => nomatch e]; exact zero_le
    · refine (mean_ind_mono (E' := fun v : C => v = c) _ fun v _ ⟨_, e, l⟩ => by
        cases e; exact (@update_self _ _ (_) _ _ _).symm.trans l).trans ((mean_ind_eq (unif C) _).trans_le (le_of_eq ?_))
      rw [unif_apply, one_div, ENNReal.ofReal_inv_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_natCast]
  · obtain rfl : y = (g (.inl (.inl ())), π (g (.inl (.inl ()))) (i, 0 + g (.inr (g (.inl (.inl ())), i))),
        g (.inl (.inr (g (.inl (.inl ())), i)))) := by
      simpa [Env.law, Env.closed, Env.fixed, given, tries, Prog.via, route, Prog.bind, pure, lawWith] using hy
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, _, rfl, t.1, t.2⟩
end
/-- The test of lean.c at 112 bits and degree 9: 64 bits of the block lie below 2^48/9. -/
def below : Set (Fin (2 ^ 32) × Fin (2 ^ 96)) := {y | y.2.val < 2 ^ 48 / 9 * 2 ^ 32}
theorem mass_lt {I : Type} [Fintype I] [Nonempty I] (n t : ℕ) [NeZero n] (h : t ≤ n) :
    Core.mass (unif _) {y : I × Fin n | y.2.val < t} = t / n := by
  have := Finset.card_product (Finset.univ : Finset I) (Finset.univ.filter fun y : Fin n => y.val < t)
  rw [Fin.card_filter_val_lt, Finset.card_univ, min_eq_right h] at this
  rw [mass_unif, show Finset.card _ = Fintype.card I * t from this ▸ congrArg _ (by ext y; simp), Fintype.card_prod, Fintype.card_fin]
  have : (Fintype.card I : ℝ) ≠ 0 := by simp
  push_cast; field_simp
theorem mass_below : Core.mass (unif _) below ≤ 1 / (9 * 2 ^ 16) := by
  refine (mass_lt _ _ (by norm_num)).trans_le ?_
  norm_num
/-- The premises of GrindPageAny hold together there. With nine lucky challenges of 2^112, the share is (1 + 2^-20)/2^128. -/
theorem ground_at (c : Fin (2 ^ 112)) (i : Fin (2 ^ 32)) :
    (Core.beside (Core.beside (.random laws) Env.closed) (Core.idealCipher (Fin (2 ^ 256)) (Fin (2 ^ 32) × Fin (2 ^ 96)))).Pr
      ((fun y => y.2.1 ∈ below ∧ y.2.2 = c) <$> tries i) ≤
      chainBound 4 ((1 + 1 / 2 ^ 20) * (1 / (9 * 2 ^ 16)) * (1 / 2 ^ 112)) (2 ^ 256) 1 + Real.exp (-2 ^ 22) ∧
    ((1 + 1 / 2 ^ 20) * (1 / (9 * 2 ^ 16)) * (9 / 2 ^ 112) : ℝ) = (1 + 1 / 2 ^ 20) / 2 ^ 128 := by
  refine ⟨(tries_le (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) (fun _ _ => below) (by norm_num)
    (fun _ _ => mass_below) c i).trans_eq ?_, by norm_num⟩
  rw [Fintype.card_fin, show Core.work (0 : ℕ) (0 : ℕ) ((3 : ℕ) + 1) = 4 by simp [Core.work]; norm_num]
  norm_num
end Vrf.Select.Witness
