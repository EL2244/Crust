import Vrf.Transparency.Main.Ideal
/-! # Ideal permutation: the premises hold together, and broken variants lose -/
set_option exponentiation.threshold 400
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Core Vrf.Early Vrf.Transparency.Ideal Fintype
variable {B K : Type} [AddCommGroup K] [Fintype K]

/-- A field of 2^320 elements carries Ascon's maps, and a share of 160 bits. -/
theorem field : ∃ (F : Type) (_ : Field F) (_ : Fintype F), CharP F 2 ∧
    (∃ inn out : Ascon.Key (ZMod 2) →+ F, Sized 128 inn out) ∧
    (∃ inn out : Ascon.Key (ZMod 2) × (Fin 8 → ZMod 2) →+ F, Sized 136 inn out) ∧
    ∃ short : F →+ (Fin 160 → ZMod 2), card F = 2 ^ 320 ∧ Nat.card short.ker = 2 ^ 160 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := Fintype.ofFinite (GaloisField 2 320)
  have d := GaloisField.finrank 2 (n := 320) (by decide)
  let e : Ascon.State (ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 320 := .ofFinrankEq _ _ (by simp [d, Module.finrank_pi_fintype])
  let e' : GaloisField 2 320 ≃ₗ[ZMod 2] (Fin 160 → ZMod 2) × (Fin 160 → ZMod 2) := .ofFinrankEq _ _ (by simp [d])
  have s := ascon_sized.1 _ e.toAddEquiv
  let short := (AddMonoidHom.fst _ _).comp e'.toAddEquiv.toAddMonoidHom
  refine ⟨_, inferInstance, inferInstance, inferInstance, ⟨_, _, s.1⟩, ⟨_, _, s.2⟩, short, s.1.block, ?_⟩
  have := card_split short
  rw [s.1.block, AddMonoidHom.range_eq_top.2 (Prod.fst_surjective.comp e'.surjective), AddSubgroup.card_top] at this
  simp only [Nat.card_eq_fintype_card, card_fun, ZMod.card, card_fin] at this ⊢
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) ((pow_add 2 160 160).symm.trans this)).symm

section
variable [AddCommGroup B] [Fintype B] (inn : K →+ B)
omit [AddCommGroup B] in
theorem ideally_const (c : ℝ) : ideally (B := B) (fun _ => c) = c := by
  simp [ideally, mul_div_cancel₀]
/-- Inverts the second half of a pair, and looks for a key between the result and the first half. -/
def invert : Prog ((Bool × B) ⊕ Empty ⊕ Unit) (Two (fun _ => B) (Two (fun _ => Unit) fun _ => B × B)) Prop := do
  let w : B × B ← call (Sum.inr (Sum.inr ())); let x : B ← call (Sum.inl (false, w.2)); pure (x - w.1 ∈ inn.range)
/-- With no key on the output side, one pair and one call win. -/
theorem bare_output_loses : 1 - (Nat.card inn.range : ℝ) / card B ≤
    ideally fun P => weakPrf Env.closed (fun k => keyed inn 0 P k) (fixing P (invert inn)) := by
  have : Nonempty B := ⟨0⟩
  rw [← ideally_const (B := B) (1 - _)]
  refine Finset.sum_le_sum fun P _ => div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [weakPrf, invert, fixing, via_bind, via_call, via_pure, pure_bind, pr_eq_out, out_sample, both, bind_map_left, out_pure,
    mean_const, mean_unif_prod]
  simp only [keyed_apply, AddMonoidHom.zero_apply, add_zero, Bool.false_eq_true, if_false, Equiv.symm_apply_apply,
    add_sub_cancel_left, AddMonoidHom.mem_range, exists_apply_eq_apply, ind_true, mean_const, ENNReal.toReal_one]
  gcongr
  refine (ENNReal.toReal_mono (b := (Nat.card inn.range : ℕ) / card B) (by simp [ENNReal.div_eq_top])
    (mean_le _ fun a _ => ?_)).trans_eq (by simp)
  rw [mean_unif_equiv P.symm fun x => ind (∃ k, inn k = x - a)]
  exact mean_range inn a
omit [Fintype K] in
/-- Maps that ignore the key do not bind. -/
theorem keyless_unbound {k k' : K} (h : k ≠ k') : (ideally fun P : Equiv.Perm B => Env.closed.Pr
    ((fun r : B × K × K => r.2.1 ≠ r.2.2 ∧ keyed 0 0 P r.2.1 r.1 = keyed 0 0 P r.2.2 r.1) <$> fixing P (pure (0, k, k')))) = 1 := by
  simp [fixing, pr_eq_out, h, ideally_const]
end

section
variable {F Sh : Type} [Field F] [Fintype F] [AddCommGroup Sh] (cut : F → K) (P : Equiv.Perm F)
omit [Fintype F] in
/-- They give a public key all keys. -/
theorem keyless_many (short : F →+ Sh) {m : ℕ} (h : m < card K) : ¬ (cipher 0 0 cut short P).Few m := fun f => by
  have := f 0 (P 0)
  simp [cipher, Set.encard, ENat.card_eq_coe_fintype_card] at this; omega
omit [Fintype K] in
/-- Shares that keep no bit always sum to zero. -/
theorem empty_share (inn out : K →+ F) {ε : ℝ} (h : ε < 1) : ¬ (cipher inn out cut (0 : F →+ Sh) P).Sums 1 ε := fun f => by
  have := f {0} (by simp) (by simp)
  simp [cipher, Anchored.Cipher.G, mass] at this; linarith
end
/-- Without the inverse, four links cancel under each affine map. -/
theorem affine_cancels {L W : Type} [AddCommGroup L] [Module (ZMod 2) L] [Field W] [Algebra (ZMod 2) W] (a b : L)
    (γ : (L →ₗ[ZMod 2] W) × W) : ([0, a, b, a + b].map fun l => γ.1 l + γ.2).sum = 0 := by
  have : CharP W 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  simp; linear_combination (γ.1 a + γ.1 b + 2 * γ.2) * CharTwo.two_eq_zero (R := W)
end Vrf.Transparency.Witness
