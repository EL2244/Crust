import MainLines.TreeAcceptance
/-! No declared integers; sizes; the simplest case; using witnesses. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine
open Car Sys Space
variable {S : Sys}
namespace Main
variable (M : Main S) (ok : S.OK)
include ok
omit ok in
theorem need_card {Q cb : ℕ} (hQ : ∀ H, M.t.nq H ≤ Q) (hc : ∀ id, #(S.slots id) ≤ cb) (H : M.Run) : #(M.Need H) ≤ cb * Q := by
  refine (card_le_mul_card_image (f := fun a : S.Item => a.rc.q 0) _ cb fun q hq => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · obtain ⟨a0, -, rfl⟩ := mem_image.mp hq
    refine (card_le_card_of_injOn (·.c) (fun a ha => ?_) fun a ha a' ha' e => M.need_one H a (mem_filter.mp ha).1 a'
      (mem_filter.mp ha').1 ((mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm) e).trans (hc a0.rc.id)
    exact (Rec.of_q (mem_filter.mp ha).2).1 ▸ slot_mem (mem_filter.mp ha).1
  · refine (card_le_card (t := ((M.L H).map (·.1.1)).toFinset) fun q hq => ?_).trans ((List.toFinset_card_le _).trans ?_)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
      obtain ⟨b, hb⟩ := (M.need_ok H a ha).2.2.1
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hb)
    · simpa [Tree.qlog] using (M.t.log_length H).trans (hQ H)
end Main

theorem flat {β : Type} [AddCommMonoid β] (R : List S.Rec) (g : S.Rec → S.Sl → β) :
    (R.flatMap fun r => if S.leaf r.id then [] else (S.slots r.id).toList.map (g r)).sum =
    (R.map fun r => if S.leaf r.id then 0 else ∑ c ∈ S.slots r.id, g r c).sum := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]; split_ifs <;> simp
theorem pow_three {N : ℕ} (h : 6 ≤ N) : (1 + 1 / (N : ℝ)) ^ (N + 1) ≤ 3 := by
  by_cases s : N < 10
  · interval_cases N <;> norm_num
  have n : (10 : ℝ) ≤ N := by exact_mod_cast not_lt.mp s
  have a : (1 + 1 / (N : ℝ)) ^ N ≤ Real.exp 1 := (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le
    (Real.add_one_le_exp _)) N).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; field_simp)
  have b : 1 / (N : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) n
  rw [pow_succ]
  nlinarith [Real.exp_one_lt_d9, mul_le_mul a (add_le_add_right b 1) (by positivity) (Real.exp_pos 1).le]
/-- l_j = 2 k_j and ν_j = 6 N; k_1 is r.k1 + 1. -/
def _root_.TapeTheorems.RP.Simple {K : Type} (r : RP K) (N : ℕ) : Prop := r.l1 = 2 * (r.k1 + 1) ∧ r.l2 = 2 * (r.k2 + 1) ∧
  r.l3 = 2 * ((r.k1 + 1) * (r.k2 + 1)) ∧ r.ν1 = 6 * N ∧ r.ν2 = 6 * N ∧ r.ν3 = 6 * N
theorem simple_reader {K : Type} [Field K] [Fintype K] {r : RP K} {N : ℕ} (h : r.Simple N) (hN : 6 ≤ N) :
    r.α ≤ 1 / N ∧ r.ζ ≤ 108 * N ^ 2 / Fintype.card K ∧ r.n ≤ 12 * N * ((r.k1 + 2) * (r.k2 + 2)) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  have n : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have β : ∀ k : ℕ, RP.β (2 * k) k ≤ 2 := fun k => by
    rw [RP.β, show 2 * k + 1 - k = k + 1 by omega, div_le_iff₀ (by positivity)]; push_cast; linarith
  have β1 := β (r.k1 + 1); have β2 := β (r.k2 + 1); have β3 := β ((r.k1 + 1) * (r.k2 + 1))
  simp only [RP.α, RP.ζ, RP.n, a, b, c, d, e, f]
  push_cast
  refine ⟨?_, div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (N : ℝ)]) (Nat.cast_nonneg _), by nlinarith⟩
  rw [← add_div, ← add_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
/-- The setting of the simplest case. -/
structure Simplest (S : Sys) (sz : S.Ty → S.Hd → S.Sl → ℕ) (N cb ℓ k1 k2 r t : ℕ) (F ε : ℝ) : Prop where
  N6 : 6 ≤ N
  sz_le : ∀ id hd c, S.allowed id hd → sz id hd c ≤ N
  rule : ∀ id hd c R, S.rule id hd c R →
    (R.map fun r => if S.leaf r.id then 0 else ∑ c' ∈ S.slots r.id, (1 + sz r.id r.hd c')).sum ≤ sz id hd c
  α : ∀ id hd c, S.α id hd c = 1 / N
  wn : ∀ id hd c, S.wn id hd c = (1 + 1 / N) ^ (sz id hd c + 1)
  rp : ∀ id hd c, (S.rp id hd c).Simple N ∧ (S.rp id hd c).k1 + 1 ≤ k1 ∧ (S.rp id hd c).k2 + 1 ≤ k2
  full : S.W' = S.W
  types : ∀ id, #(S.slots id) ≤ cb ∧ S.ℓ id ≤ ℓ ∧ S.last id + 1 ≤ r ∧ S.t id ≤ t ∧ ∀ i, S.ε id i ≤ ε
  (F0 : 0 ≤ F) (F_le : ∀ id hd c, S.F id hd c ≤ F) (ε0 : 0 ≤ ε)
  wb3 : 3 ≤ S.wb
  wbL : ∀ id, S.leaf id → 1 + (S.v id : ℝ) / (S.e id + 1) ≤ S.wb
theorem fold_le (l : List ℝ) {b : ℝ} (b0 : 0 ≤ b) (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact b0
  | cons a l ih => exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem Simplest.max {sz N cb ℓ k1 k2 r t F ε} (h : Simplest S sz N cb ℓ k1 k2 r t F ε) (ok : S.OK) {T : ℝ} (T0 : 0 ≤ T) :
    S.Max (S.Λ T (1 + fun id hd c => (1 + 1 / (N : ℝ)) ^ sz id hd c - 1) (S.F + fun id hd c => (1 + 1 / (N : ℝ)) ^ sz id hd c - 1))
      (cb * (3 * (ε + T / S.W) + 1 * (S.wb * ℓ * T / S.W) + 1 * (3 * (108 * N ^ 2 / Fintype.card S.K) +
        12 * N * ((k1 + 1) * (k2 + 1)) * T * (1 / S.W + (F + 2) * (S.wb * (r + t + 3) / S.W))))) := by
  have W0 := ok.W0; have F0 := h.F0; have ε0 := h.ε0
  have wb0 : 0 ≤ S.wb := by linarith [h.wb3]
  have one : 1 ≤ 1 + 1 / (N : ℝ) := le_add_of_nonneg_right (by positivity)
  refine ⟨by positivity, fun id hd al i _ => (mul_le_of_le_one_left (sum_nonneg fun c _ => Main.Λ0 ok T0
    (fun _ _ _ => by simp; positivity) (fun _ _ _ => add_nonneg (Main.F0 _ _ _) (sub_nonneg.mpr (one_le_pow₀ one))) _ _ _ _)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans ((sum_le_card_nsmul _ _ _ fun c _ => ?_).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.types id).1) (by positivity))))⟩
  have p : ∀ j ≤ N + 1, (1 + 1 / (N : ℝ)) ^ j ≤ 3 := fun j hj => (pow_le_pow_right₀ one hj).trans (pow_three h.N6)
  have p0 := p _ ((h.sz_le id hd c al).trans (Nat.le_succ _))
  have a1 : S.w id hd c ≤ 3 := by
    unfold Sys.w; split_ifs; exacts [by norm_num, h.wn _ _ _ ▸ p _ (Nat.succ_le_succ (h.sz_le id hd c al))]
  obtain ⟨-, a2, a3⟩ := simple_reader (h.rp id hd c).1 h.N6
  have a4 : (S.rp id hd c).n ≤ 12 * N * ((k1 + 1) * (k2 + 1)) := a3.trans (by
    have : ((S.rp id hd c).k1 + 2 : ℝ) ≤ k1 + 1 := by exact_mod_cast Nat.succ_le_succ (h.rp id hd c).2.1
    have : ((S.rp id hd c).k2 + 2 : ℝ) ≤ k2 + 1 := by exact_mod_cast Nat.succ_le_succ (h.rp id hd c).2.2
    gcongr)
  have a5 : S.Ξ id hd c ≤ S.wb * (r + t + 3) / S.W := fold_le _ (by positivity) (List.forall_mem_map.mpr fun j _ => by
    have b1 : (S.last j + 1 : ℝ) ≤ r := by exact_mod_cast (h.types j).2.2.1
    have b2 : (S.t j : ℝ) ≤ t := by exact_mod_cast (h.types j).2.2.2.1
    have b3 : (if S.leaf j then 1 + (S.v j : ℝ) / (S.e j + 1) else 1) ≤ S.wb := by
      split_ifs with l; exacts [h.wbL j l, by linarith [h.wb3]]
    rw [h.full, ← add_div]
    refine div_le_div_of_nonneg_right ?_ W0.le
    nlinarith [mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ S.t j + 2), h.wb3, Nat.cast_nonneg (α := ℝ) r])
  have a6 := ok.wb id hd c al
  have a7 := h.F_le id hd c
  have := Main.w0 ok id hd c; have := Main.wh0 ok id hd c; have := ok.ε0 id i; have := Main.F0 id hd c
  have := Main.Ξ0 id hd c; have := (S.rp id hd c).ζ0; have := (S.rp id hd c).n0
  have := sub_nonneg.mpr (one_le_pow₀ one (n := sz id hd c))
  simp only [Sys.Λ, h.full, Pi.add_apply, Pi.one_apply, add_sub_cancel]
  gcongr
  exacts [(h.types id).2.2.2.2 i, ind_le_one _, (h.types id).2.1, ind_le_one _, by linarith]
end TapeTheorems.CompiledLine
