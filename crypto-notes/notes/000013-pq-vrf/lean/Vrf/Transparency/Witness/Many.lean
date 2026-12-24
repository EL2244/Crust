import Vrf.Transparency.Main.Many
import Vrf.Transparency.Main.Tight
import Vrf.Transparency.Main.IdealCipher
import Vrf.Transparency.Witness.Ideal
/-! # Many keys, planted labels and the ideal cipher: premises hold, and broken variants lose -/
set_option exponentiation.threshold 400
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Core Vrf.Early Vrf.Transparency.Ideal Fintype
variable {F K : Type} [Fintype F]

/-- A family that ignores its argument loses with one pair. -/
theorem constant_loses [Nonempty F] (y : F) : manyWeak Env.closed (fun (_ : Unit) _ => y)
    ((fun w : Fin 1 → F × F => (w 0).2 = y) <$> call (Sum.inr ())) = 1 - 1 / card F := by
  simp only [manyWeak, via_map, via_call, pr_eq_out, out, lawWith_sample, mean_lawWith_map, mean_map, newPairs, mean_bind,
    mean_const, ind_true, ENNReal.toReal_one]
  erw [mean_unif_congr (Equiv.funUnique (Fin 1) (F × F)) fun w => ind (w.2 = y)]; rw [mean_unif_prod]
  simp [mean_ind_eq]

section
variable [Field F] [AddCommGroup K] [Fintype K] (inn out : K →+ F)
/-- Plants every image of a key, reads `P` at `β`, and looks for a label that differs from the value by an image of a key. -/
def sweep : Prog ((Bool × F) ⊕ Empty ⊕ Plant F (card K)) (Two (fun _ => F) (Two (fun _ => Unit) (Plant.Reply 0))) Prop := do
  let U : Plant F (card K) := (false, ⟨Finset.univ.image inn, Finset.card_image_le⟩)
  let w : U.Reply 0 ← call (Sum.inr (Sum.inr U)); let y : F ← call (Sum.inl (true, w.1.2))
  pure (∃ u, w.2.1 u - y ∈ out.range)
/-- Labels that leave `α` out. -/
def noAlpha (E : K → Equiv.Perm F) {d : ℕ} (c : Plant F d) : PMF (c.Reply 0) := do
  let k ← unif K; let a ← unif (Fˣ × F); pure (a, fun u => label E ⟨c.1, k, 1, a.2⟩ u, nofun)
/-- Without `α`, one call to `P` wins, at a size where the bound with `α` is below 2^-61. -/
theorem no_alpha_loses (P : Equiv.Perm F) : 1 - (card K * Nat.card out.range : ℝ) / card F ≤
    Env.closed.Pr ((fixing P (sweep inn out)).via fun | .inl c => call c | .inr c => sample (noAlpha (keyed inn out P) c)) -
    Env.closed.Pr ((fixing P (sweep inn out)).via fun | .inl c => call c | .inr c => sample (unif (c.Reply 0))) := by
  simp only [sweep, fixing, via_bind, via_call, via_pure, pure_bind, pr_eq_out, out_sample, both, out_pure, mean_const, if_true]
  gcongr
  · refine le_of_eq ?_
    simp only [noAlpha, Bind.bind, Pure.pure, mean_bind, mean_pure]
    rw [mean_congr (g' := fun _ => 1) _ fun k _ => (mean_congr _ fun a _ =>
      ind_pos ⟨⟨inn (-k), by simp [-map_neg]⟩, k, by simp [label, add_right_comm]⟩).trans (mean_const ..)]
    simp
  · refine (ENNReal.toReal_mono (b := card K * ((Nat.card out.range : ℕ) / card F)) (by finiteness [card_ne_zero (α := F)]) ?_).trans_eq
      (by simp [mul_div_assoc])
    simp only [mean_unif_prod]
    refine mean_le _ fun a _ => mean_le _ fun b _ => (mean_comm ..).trans_le (mean_le _ fun _ _ => ?_)
    refine (mean_ind_mono _ fun v _ h => by simpa using h).trans ((mean_ind_exists_le Finset.univ ..).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun u _ => mean_coord out.range u (fun _ => P b) fun _ _ => rfl).trans ?_))
    rw [nsmul_eq_mul]; gcongr; simpa using Finset.card_image_le (s := Finset.univ) (f := inn)
theorem sweep_bound (s : Sized 128 inn out) :
    |ideally fun P => planted Env.closed (keyed inn out P) (fixing P (sweep inn out))| ≤ 1 / 2 ^ 61 := by
  have hi : Nat.card inn.range = 2 ^ 128 := by
    rw [← s.key, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr (AddMonoidHom.ofInjective s.inj).toEquiv).symm
  refine ((tight_planted _ _ _ _ _ _ inn out _ (sweep inn out) 1 1 ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
    ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩).1 1 1 le_rfl le_rfl one_lt_card).trans ?_
  simp only [loadBound, crowd, hi, s.image, s.block, s.key, Nat.reduceAdd, Nat.choose_two_right]; norm_num
end

/-- Blocks of 128 bits take a padding of 126-bit inputs. -/
theorem paddingBits : ∃ _ : Block.Padding (Fin 126 → ZMod 2) (Fin 128 → ZMod 2), card (Fin 128 → ZMod 2) = 2 ^ 128 :=
  ⟨⟨fun x => Fin.cons 0 (Fin.cons 0 x), Fin.cons 1 0, Fin.cons 1 1,
    fun _ _ h => by simpa using h, fun h => by simpa using congrFun h 1, fun x => by simp⟩, by simp⟩
/-- A cipher that ignores the key does not bind. -/
theorem keyless_cipher {X S B : Type} [AddCommGroup B] [Fintype B] [Fintype S] [Nonempty S] (p : Block.Padding X B) (s : S) :
    ∃ a, (Block.labelling (fun _ : Bool => 1) p).opens a false ∧ (Block.labelling (S := S) (fun _ : Bool => 1) p).opens a true :=
  ⟨⟨s, p.r₀, p.r₁, 0⟩, by simp [Block.labelling]⟩
/-- With a single key, one call to the ideal cipher wins. -/
theorem one_key_loses (x : F) : (Block.ideally fun E : Unit → Equiv.Perm F => prp Env.closed (fun k x => pure (E k x))
    (Block.fixing E (do let y : F ← call (Sum.inr (Sum.inr x)); let y' : F ← call (Sum.inl ((), true, x)); pure (y = y')))) =
    1 - 1 / card F := by
  have : Nonempty F := ⟨x⟩
  have (y : F) : mean (unif (Equiv.Perm F)) (fun π => ind (π x = y)) = (card F : ENNReal)⁻¹ := by
    simpa using Vrf.Ideal.perm_count {(x, y)} (by simp) (by simp)
  simp [prp, Block.fixing, pr_eq_out, out, mean_lawWith_map, lawWith_sample, both, this, Block.ideally, mul_div_cancel₀]
end Vrf.Transparency.Witness
