import Vrf.Transparency.Main.Tight
import Vrf.Transparency.Witness.Ideal
/-! # The bound by loads: its first term is met, it holds up to 2^126 pairs, and planted points are not free -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency.Witness.Tight
open Classical Common Vrf.Core Vrf.Early Vrf.Transparency.Ideal Fintype
open scoped ENNReal

section
variable {B K : Type} [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K] (inn out : K →+ B)
/-- Tries the listed keys on one pair. -/
def tries (w : B × B) : List K → Prog ((Bool × B) ⊕ Empty ⊕ Unit) (Two (fun _ => B) (Two (fun _ => Unit) fun _ => B × B)) Prop
  | [] => pure False
  | k :: l => do let y : B ← call (Sum.inl (true, w.1 + inn k)); (y + out k = w.2 ∨ ·) <$> tries w l
def search (l : List K) : Prog ((Bool × B) ⊕ Empty ⊕ Unit) (Two (fun _ => B) (Two (fun _ => Unit) fun _ => B × B)) Prop := do
  let w : B × B ← call (Sum.inr (Sum.inr ())); tries inn out w l
omit [Fintype B] [Fintype K] in
theorem fixing_tries (P : Equiv.Perm B) (w : B × B) (l : List K) :
    fixing P (tries inn out w l) = pure (∃ k ∈ l, keyed inn out P k w.1 = w.2) := by
  induction l with
  | nil => simp [tries, fixing]
  | cons k l ih => simp only [fixing] at ih; simp only [tries, fixing, via_bind, via_call, pure_bind, via_map, ih]; simp [both]
omit [Fintype B] [Fintype K] in
theorem search_calls (l : List K) : Law.Calls Sum.isLeft (search inn out l) l.length ∧
    Law.Calls (· matches .inr (.inr _)) (search inn out l) 1 := by
  refine ⟨⟨by simp, fun w => ?_⟩, by simp, fun w => ?_⟩ <;> induction l with
  | nil => trivial
  | cons k l ih => exact ⟨by simp, fun _ => calls_map _ ih⟩
/-- A search through `q` keys, with `q` calls and one pair, has an advantage of about `q` over the number of keys. -/
theorem search_wins (l : List K) (h : l.Nodup) : (l.length : ℝ) / card K - l.length / card B ≤
    ideally fun P => weakPrf Env.closed (fun k => keyed inn out P k) (fixing P (search inn out l)) := by
  have : Nonempty B := ⟨0⟩
  rw [← ideally_const (B := B) (_ - _)]
  refine Finset.sum_le_sum fun P _ => div_le_div_of_nonneg_right ?_ (by positivity)
  have e := fixing_tries inn out P
  simp only [fixing] at e
  simp only [weakPrf, search, fixing, via_bind, via_call, via_pure, e, pr_eq_out, out_sample, bind_map_left, out_pure,
    mean_const, mean_unif_prod]
  gcongr
  · refine le_of_eq_of_le ?_ (ENNReal.toReal_mono (a := mean (unif K) fun k => ind (k ∈ l))
      (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (mean_mono _ fun k _ => le_mean _ fun a _ => ind_mono fun g => ⟨k, g, rfl⟩))
    rw [mean_unif, ← List.toFinset_card_of_nodup h]
    simp only [ind, ← List.mem_toFinset, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
  · refine (ENNReal.toReal_mono (b := l.length * (card B : ℝ≥0∞)⁻¹) (by finiteness [card_ne_zero (α := B)])
      (mean_le _ fun a _ => ?_)).trans_eq (by simp [div_eq_mul_inv])
    refine (mean_ind_mono _ (E' := fun b => ∃ k ∈ l.toFinset, b = keyed inn out P k a) fun b _ ⟨k, g, e⟩ => ⟨k, List.mem_toFinset.2 g, e.symm⟩).trans ((mean_ind_exists_le ..).trans
      ((Finset.sum_le_card_nsmul _ _ (card B : ℝ≥0∞)⁻¹ fun k _ => by simp [mean_ind_eq]).trans ?_))
    rw [nsmul_eq_mul]; gcongr; exact List.toFinset_card_le _
/-- With as many pairs as calls, the bound is near 1/2 at 2^126. -/
theorem reach (s : Sized 128 inn out) : loadBound inn out (2 ^ 126) (2 ^ 126) (2 ^ 56) 2 2 ≤ 0.502 := by
  have hi : Nat.card inn.range = 2 ^ 128 := by
    rw [← s.key, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr (AddMonoidHom.ofInjective s.inj).toEquiv).symm
  have c : (((2 ^ 126 : ℕ).choose (2 + 1) : ℕ) : ℝ) ≤ 2 ^ 378 / 6 :=
    (Nat.choose_le_pow_div (α := ℝ) ..).trans_eq (by norm_num [Nat.factorial])
  simp only [loadBound, crowd, hi, s.image, s.block]
  generalize (((2 ^ 126 : ℕ).choose (2 + 1) : ℕ) : ℝ) = x at *
  norm_num; linarith
end

variable {F : Type} [Field F] [Fintype F]
/-- Planted values from a subfield `S` all fall into one class modulo `H` if `H` is a space over `S` and holds `α`. The chance is about
the share of one class, whatever their number. -/
theorem planted_together (S : Subfield F) (H : Submodule S F) (l : List S) (β : F) :
    ((Nat.card H - 1 : ℕ) : ℝ≥0∞) / (card F - 1 : ℕ) ≤
      mean (unif Fˣ) fun a => ind (load H.toAddSubgroup β (l.map fun u : S => a * u + β) = l.length) := by
  refine le_of_eq_of_le ?_ (mean_ind_mono _ (E := fun a : Fˣ => a.1 ∈ H) fun a _ h => ?_)
  · rw [mean_unif, card_units]; congr 1
    have : (Finset.univ.filter fun a : Fˣ => a.1 ∈ H).card = ((Finset.univ.filter (· ∈ H)).erase 0).card :=
      Finset.card_bij (fun a _ => a.1) (by simp) (fun _ _ _ _ => Units.ext) fun b hb => ⟨.mk0 b (by simp at hb; exact hb.1), by simpa using (by simpa using hb : _ ∧ b ∈ H).2, rfl⟩
    simp [ind, this, Nat.card_eq_fintype_card, card_subtype]
  · rw [load, List.countP_map, List.countP_eq_length]
    exact fun u _ => by simpa [mul_comm a.1] using show u * a.1 ∈ H from H.smul_mem u h
omit [Fintype F] in
/-- A distinguisher that calls `P`, hashes an input, names a value and asks for its label meets the premises of the planted generation. -/
theorem premises {X S Z : Type} {V : Z → Type} (x : X) (u : F) : ∃ D : Prog _ (Two (fun _ : Bool × F => F)
      (Tell.Reply (Hashes (Alternating.KeyHash S F) (X ⊕ F) F V) F (Alternating.Pub S F))) Prop,
    Law.Calls Sum.isLeft D 1 ∧ Law.Calls (fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false) D 3 ∧
    Law.Calls (· matches .inr (.pass (.inl (.inr (.inr _))))) D 1 ∧ ¬ Law.Calls (· matches .inr (.pass (.inl (.inr (.inr _))))) D 0 ∧
    (∀ P, Early (fixing P D) []) ∧ Law.Calls (· matches .inr (.pass (.inl (.inl _)))) D 0 :=
  ⟨do let _ ← call (Sum.inr (Tell.pass (Sum.inl (Sum.inr (Sum.inr u))))); let v : F ← call (Sum.inr (Tell.pass (Sum.inl (Sum.inr (Sum.inl x)))))
      let y : F ← call (Sum.inr (Tell.label (Sum.inr u))); let z : F ← call (Sum.inl (true, v)); pure (y = z),
    by simp [Early, seen, Law.Calls, fixing, call, bind, Prog.bind, Prog.via, Pure.pure]⟩
end Vrf.Transparency.Witness.Tight
