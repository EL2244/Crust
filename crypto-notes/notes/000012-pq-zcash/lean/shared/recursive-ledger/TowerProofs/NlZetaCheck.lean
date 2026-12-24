import TowerProofs.NlChecks
/-! GeneratorTree.H2: the check on g2 at zeta. -/
open Finset Polynomial
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier.GeneratorTree
open NL FamilyFormats CellTableRel
theorem s4_val {s : NL} (cb : s.CB = cbQ) {tv ρ q} (h : q < 4) (t) : den tv ρ (s.s4T q t) = TowerProofs.om cbQ (BitVec.toNat (den tv ρ t) / 2 ^ (16 * q) % 2 ^ 16) := by
  rw [s4T, den_view, SlotProgramsModel.apl_sum, show ((Array.range 4).map _).getD q #[] = mat fun i => if i / 16 = q then s.CB (i % 16) else 0 by simp [h], TowerProofs.om, cb]
  rw [← sum_subset (range_mono (show 16 ≤ 32 by omega)) fun i _ n => if_neg (by rw [Nat.testBit_mod_two_pow, decide_eq_false (mem_range.not.1 n)]; simp)]
  refine (sum_of_injOn (16 * q + ·) (fun _ _ _ _ e => Nat.add_left_cancel e) (fun i m => mem_range.2 (by have := mem_range.1 m; beta_reduce; omega)) (fun i m n => ?_) fun i m => ?_).symm
  · rw [mat_get _ (mem_range.1 m), if_neg fun e : i / 16 = q => n ⟨i % 16, by simpa using Nat.mod_lt _ (by omega), by beta_reduce; omega⟩, ite_self]
  · have := mem_range.1 m
    rw [mat_get _ (by omega), if_pos (show (16 * q + i) / 16 = q by omega), show (16 * q + i) % 16 = i by omega, Nat.testBit_mod_two_pow, decide_eq_true this, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm i]; rfl
theorem ten_prod (f : ℕ → Q) : ∀ n a i, ten ((List.range' a n).map fun k => (1, f k)) i = ∏ b ∈ range n, if i.testBit b then f (a + b) else 1
  | 0, _, _ => rfl
  | n + 1, a, i => by
    rw [List.range'_succ, List.map_cons, ten, ten_prod f n, prod_range_succ', mul_comm]
    refine congrArg₂ (· * ·) (prod_congr rfl fun b _ => by rw [Nat.testBit_succ, Nat.add_right_comm]; rfl) ?_
    rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e]
theorem h2 {π : FamilyFormats.Par} {s : NL} (S : s.Sh) (dU d0 ρ) : H2 π s dU d0 ρ := fun h mh ch g2 m2 c2 b0 b1 G G2 e => by
  have rp : ∀ k (x : Q), Nat.repeat (fun y => y * y + y) k x = σ^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.repeat, ih, Function.iterate_succ_apply', σ, pow_two, add_comm]
  have ad : ∀ k, (∀ x y : Q, σ^[k] (x + y) = σ^[k] x + σ^[k] y) ∧ σ^[k] 0 = 0 := fun k => by
    induction k with
    | zero => exact ⟨fun _ _ => rfl, rfl⟩
    | succ k ih => simp only [Function.iterate_succ_apply', ih.1, ih.2, σ, CharTwo.add_sq]; exact ⟨fun _ _ => by ring, by ring⟩
  simp only [c2T, show s.kd / 16 = s.HH from rfl] at e
  have lH : s.HH ≤ 120 := by have := S.num; omega
  generalize hz : ((NL.R 8).map fun k => [1, Tm.view (mat fun i => Nat.repeat (fun y => y * y + y) k (Q.of (2 ^ i))) (co h 0)]) = zf at e
  have F : List.Forall₂ (fun x y => (cx π ρ).dl x = [y.1, y.2]) zf ((List.range 8).map fun k => (1, σ^[k] ((cx π ρ).D (co h 0)))) :=
    hz ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun k _ => congrArg (fun x => [1, x])
      ((Q.apl_congr _ _ fun i l => (mat_get _ l).trans (rp ..)).trans ((apl_map (ad k).1 (ad k).2 _ _ _).symm.trans (congrArg _ (Q.apl_id _))))))
  have l8 : zf.length = 8 := F.length_eq
  have lo := Cx.bt_eq F 7 0 4 (by omega) (by omega); have hi := Cx.bt_eq F 7 4 8 (by omega) (by omega)
  generalize (cx π ρ).D (co h 0) = ζ at *
  have X : ∀ i < 16, ∀ j < 16, (cx π ρ).D (g (bt zf 0 4) j) * (cx π ρ).D (g (bt zf 4 8) i) = (XP (16 * i + j)).eval ζ := fun i a j b => by
    rw [bt, show (cx π ρ).D _ = _ from lo.2 j b, show (cx π ρ).D _ = _ from hi.2 i (by omega), XP_16, show (16 * i + j) / 16 = i by omega, show (16 * i + j) % 16 = j by omega, XP_ev 4 _ _ b, XP_ev 4 i _ (by omega), mul_comm]
    exact congrArg₂ (· * ·) ((ten_prod (fun k => σ^[k] ζ) 4 4 i).trans (prod_congr rfl fun b _ => by rw [Nat.add_comm, Function.iterate_add_apply])) ((ten_prod (fun k => σ^[k] ζ) 4 0 j).trans (by simp only [Nat.zero_add]))
  generalize hy : ((NL.R (s.HH + 7)).map fun i => s.s4T 3 (g2.1.toArray.getD (4 * i + 3) 0) + g ((NL.R s.HH).map (ms h)) i) = z at e
  have Z : ∀ a, (cx π ρ).D (g z a) = (if a < s.HH + 7 then algebraMap F16 Q (dF m2 (15 + 16 * a)) else 0) + if a < s.HH then dK mh a else 0 := fun a => by
    rw [← hy]; by_cases c : a < s.HH + 7
    · rw [if_pos c, show g _ a = s.s4T 3 (g g2.1 (4 * a + 3)) + g ((NL.R s.HH).map (ms h)) a by simp [g, NL.R, c], Cx.D_add]
      refine congrArg₂ (· + ·) ((s4_val S.cb (by omega) _).trans ?_) ?_
      · obtain ⟨r, rfl⟩ := G2.msg; have := G2.len
        rw [dF]; simp only [show (15 + 16 * a) / 4 = 4 * a + 3 by omega, show (15 + 16 * a) % 4 = 3 by omega]
        rw [show den _ _ _ = _ from Cx.D_g .., ← List.getD_append _ r _ _ (by rw [Cx.dl_len]; omega)]; rfl
      · split
        · next d => rw [G.ms (by omega)]; simp [g, NL.R, d]
        · next d => simp [g, NL.R, d]
    · simp [g, NL.R, c, show ¬ a < s.HH by omega]
  rw [Cx.D_ipk _ _ ((s.HH + 22) / 16) (by simp [NL.R]), sum_congr rfl (g := fun i => ∑ j ∈ range 16, (cx π ρ).D (g z (16 * i + j)) * (XP (16 * i + j)).eval ζ) fun i m => by
    rw [show g _ i = ipk (sl z (16 * i) 16) (bt zf 0 4) by simp [g, NL.R, mem_range.1 m], Cx.D_ipk _ _ 16 (by simp [sl]), sum_mul]
    exact sum_congr rfl fun j n => by rw [mul_assoc, X i (by have := mem_range.1 m; omega) j (mem_range.1 n)]; simp [g, sl, List.getElem?_take, mem_range.1 n]] at e
  have : ∀ (f : ℕ → Q) a, ∑ i ∈ range a, ∑ j ∈ range 16, f (16 * i + j) = ∑ p ∈ range (16 * a), f p := fun f a => by
    induction a with
    | zero => rfl
    | succ a ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
  rw [this fun p => (cx π ρ).D (g z p) * (XP p).eval ζ, sum_congr rfl fun p m => by rw [Z p, add_mul, ite_mul, ite_mul, zero_mul], sum_add_distrib, ← sum_filter, ← sum_filter, CharTwo.add_eq_zero,
    show (range (16 * ((s.HH + 22) / 16))).filter (· < s.HH + 7) = range (s.HH + 7) by ext; simp; omega, show (range (16 * ((s.HH + 22) / 16))).filter (· < s.HH) = range s.HH by ext; simp; omega] at e
  simpa only [cmb, SP.BK, P0, spQ, XP_map, eval_finset_sum, eval_mul, eval_C] using e
#print axioms h2
end TowerProofs.ReferenceVerifier.GeneratorTree
