import Region.RegionChildText
import Region.FoldTableDefs
import UnpinnedLevels.UnpinnedTextAccepted
/-! The parts of the region child's text that make no call: block sums, claim, ring weight. -/
set_option maxRecDepth 8000
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField Finset
open TowerProofs (mle eqT)
attribute [local irreducible] Wp mad dot ev ltS
variable {ρ : Env} {B : ℕ → Cu → Prop} {q : Rq}
theorem lt_snoc {x r : List FF} (l : r.length = x.length) (a b : FF) {n} (m : n ≤ 2 ^ x.length) : ltS (x ++ [a]) (r ++ [b]) n = (1 + a) * (1 + b) * ltS x r n ∧
    ltS (x ++ [a]) (r ++ [b]) (2 ^ x.length + n) = (1 + a) * (1 + b) * ltS x r (2 ^ x.length) + a * b * ltS x r n := by
  have f : ∀ n ≤ 2 ^ x.length, ltS (x ++ [a]) (r ++ [b]) n = (1 + a) * (1 + b) * ltS x r n := fun n m => by
    rw [ltS, ltS, mul_sum]; refine sum_congr rfl fun i u => ?_; have := (mem_range.1 u).trans_le m
    erw [TowerProofs.eqT_add _ _ rfl this 0, TowerProofs.eqT_add _ _ l this 0]; simp [eqT, CharTwo.sub_eq_add]; ring
  refine ⟨f n m, ?_⟩
  rw [ltS, sum_range_add, ← ltS, f _ le_rfl, ltS.eq_1 x r n, mul_sum]; refine congrArg _ (sum_congr rfl fun i u => ?_); have := (mem_range.1 u).trans_le m
  rw [show 2 ^ x.length + i = i + 2 ^ x.length * 1 by omega, TowerProofs.eqT_add _ _ rfl this, TowerProofs.eqT_add _ _ l this]; simp [eqT]; ring
variable (ρ q) in
def Bk (v : FF) (x r : List FF) (y : E × E × E × E) : Prop := ev ρ y.1 = v * (eqT (x.drop q.s) 0 * eqT (r.drop q.s) 0) ∧ ev ρ y.2.1 = ltS x r (q.b0 % 2 ^ x.length) ∧ ev ρ y.2.2.1 = ltS x r (q.b1 % 2 ^ x.length) ∧ ev ρ y.2.2.2 = ltS x r (2 ^ x.length)
theorem wp_blks (v : FF) (l : List (E × E)) : ∀ (x r : List FF) y, r.length = x.length → Bk ρ q v x r y → Wp ρ B (blks q l x.length y) (Bk ρ q v (x ++ vs ρ (l.map (·.1))) (r ++ vs ρ (l.map (·.2)))) := by
  induction l with
  | nil => exact fun _ _ _ _ h => .pure (by simpa [vs] using h)
  | cons a l ih =>
    obtain ⟨a, b⟩ := a; rintro x r y e ⟨h1, h2, h3, h4⟩; unfold blks; wp wp_mul a b with p, hp
    have p0 : ev ρ (a + b + O + p) = (1 + ev ρ a) * (1 + ev ρ b) := by simp only [ev_add, ev_O, hp]; ring
    have f : ∀ (n : ℕ) u, ev ρ u = ltS x r (n % 2 ^ x.length) → Wp ρ B (if n.testBit x.length then dot [(a + b + O + p, y.2.2.2), (p, u)] else mad (a + b + O + p) u) fun z => ev ρ z = ltS (x ++ [ev ρ a]) (r ++ [ev ρ b]) (n % 2 ^ (x.length + 1)) := fun n u k => by
      have s := lt_snoc e (ev ρ a) (ev ρ b) (Nat.mod_lt n (Nat.two_pow_pos x.length)).le; rw [Nat.mod_pow_succ, ← Nat.toNat_testBit]
      exact .ite (fun c => (wp_dot0 _).mono fun _ z => by rw [z, c, Bool.toNat_true, mul_one, add_comm (_ % _), s.2, dv_cons, dv_cons, dv_nil, p0, hp, h4, k, add_zero]) fun c => (wp_mul ..).mono fun _ z => by
        rw [z, Bool.eq_false_iff.2 c, Bool.toNat_false, mul_zero, add_zero, s.1, p0, k]
    refine Wp.bind (Ψ := fun u => ev ρ u = v * (eqT ((x ++ [ev ρ a]).drop q.s) 0 * eqT ((r ++ [ev ρ b]).drop q.s) 0)) (.ite (fun c => (wp_mul ..).mono fun _ z => ?_) fun c => .pure ?_) fun u k => ?_
    · rw [z, h1, p0, List.drop_append_of_le_length c, List.drop_append_of_le_length (e ▸ c)]; simp [eqT_zero]; ring
    · rw [h1, List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
    wp f _ _ h2 with u1, k1; wp f _ _ h3 with u2, k2; wp wp_mul .. with u3, k3
    have := ih (x ++ [ev ρ a]) (r ++ [ev ρ b]) (u, u1, u2, u3) (by simp [e]) (by
      rw [Bk, List.length_append, List.length_singleton]; refine ⟨k, k1, k2, ?_⟩
      rw [k3, h4, pow_succ, mul_two, (lt_snoc e _ _ le_rfl).2]; simp only [ev_add, ev_O]; linear_combination (-(ev ρ a * ev ρ b * ltS x r (2 ^ x.length))) * CharTwo.two_eq_zero (R := FF))
    simpa only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append, List.map_cons, vs_cons] using this
attribute [local irreducible] mle in
theorem wp_rgR {rw : List E} (c : List FF) (l : c.length = rw.length) (β α : FF) (n) : ∀ j cv b a y, vs ρ cv = c.map (· ^ 2 ^ (j - 1)) → ev ρ b = β ^ 2 ^ (j - 1) → (j < 32 → ev ρ a = α ^ 2 ^ (j - 1)) →
    Wp ρ B (rgR rw n j cv b a y) fun z => ev ρ z = ev ρ y + ∑ i ∈ range n, mle (vs ρ rw) fun u => ((if j + i < 32 then α else β) * eqT c u) ^ 2 ^ (j + i) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ => .pure (by simp)
  | succ n ih =>
    intro j cv b a y h1 h2 h3
    have f : ∀ x, Wp ρ B (if j = 0 then pure x else mad x x) fun z => ∀ u, ev ρ x = u ^ 2 ^ (j - 1) → ev ρ z = u ^ 2 ^ j := fun x =>
      .ite (fun e => .pure (by subst e; exact fun _ => id)) fun e => (wp_mul ..).mono fun _ z u k => by rw [z, k, ← pow_add, ← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    unfold rgR; wp wp_mp _ fun x _ => f x with cv', k1; wp f b with b', k2
    refine Wp.bind (Ψ := fun z => j < 32 → ev ρ z = α ^ 2 ^ j) (.ite (fun e => (f a).mono fun _ z _ => z _ (h3 e)) fun e => .pure (absurd · e)) fun a' k3 => ?_
    replace k1 : vs ρ cv' = c.map (· ^ 2 ^ j) := by
      clear l ih; induction k1 generalizing c with
      | nil => cases c; rfl; cases h1
      | cons p _ i => cases c; cases h1; exact congrArg₂ _ (p _ (List.cons.inj h1).1) (i _ (List.cons.inj h1).2)
    wp wp_prod _ with u, e1; wp wp_mad .. with y', e2
    refine (ih (j + 1) cv' b' a' y' k1 (k2 _ h2) fun m => k3 (by omega)).mono fun z e => ?_
    have : ev ρ u = mle (vs ρ rw) fun u => eqT c u ^ 2 ^ j := by rw [e1, eqPad_prod (by simpa [l] using (congrArg List.length k1).le), k1, funext (Fr.eqT_fr j c)]
    rw [e, e2, sum_range_succ', this]; simp only [add_assoc j, add_comm 1, add_zero, mul_pow, mle_m]; split
    · rw [k3 ‹_›]; ring
    · rw [k2 _ h2]; ring
end RecursiveVerifier.NodeText.WideChildren
