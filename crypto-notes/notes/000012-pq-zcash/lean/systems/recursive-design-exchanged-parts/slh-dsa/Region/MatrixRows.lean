import Region.MatrixDefs
/-! M2: linearity, bits, support; rows on the forms give Holds. -/
open Finset Classical
namespace RegionReader
open TowerField CompiledCircuits TowerProofs RecursiveVerifier
open TowerProofs.HiddenFolds (ek)
variable {d : ByteArray} {g : ℕ → ℕ → FF}
section
variable {α β : Type} {z : α} {z' : β} {ad : α → α → α} {ad' : β → β → β} (R : α → β → Prop) (h0 : R z z') (ha : ∀ a b c e, R a b → R c e → R (ad a c) (ad' b e))
include h0 ha
theorem sum_rel {f g} : ∀ n, (∀ i < n, R (f i) (g i)) → R (sum z ad n f) (sum z' ad' n g)
  | 0, _ => h0
  | n + 1, h => by simp only [sum, List.range_succ, List.foldl_append]; exact ha _ _ _ _ (sum_rel n fun i l => h i (by omega)) (h n (by omega))
theorem nd_rel {φ ψ} (i) : (∀ j ≤ i, ∀ t ∈ lfs d j, R (φ t.1 t.2.1 t.2.2) (ψ t.1 t.2.1 t.2.2)) → R (nd d z ad φ i) (nd d z' ad' ψ i) := by
  induction i using Nat.strong_induction_on with | _ i ih =>
  intro h; have k := h i le_rfl; rw [nd, nd.eq_1 d z']; unfold lfs at k; dsimp only at k ⊢; split_ifs at k ⊢ with a b c
  exacts [k (_, _, _) (List.mem_singleton_self _), sum_rel R h0 ha _ fun j l => k _ (List.mem_map_of_mem (List.mem_range.2 l)), ha _ _ _ _ (ih _ c.1 fun j l => h j (by omega)) (ih _ c.2 fun j l => h j (by omega)), h0]
end
variable {ι : Type} (S : Finset ι) (a : ι → FF)
theorem nd_sum (φ : ι → ℕ → K → ℕ → FF) (j) : ∑ i ∈ S, a i * nd d 0 (· + ·) (φ i) j = nd d 0 (· + ·) (fun y m o => ∑ i ∈ S, a i * φ i y m o) j := by
  rw [← nd_rel (z := (0 : ι → FF)) (ad := (· + ·)) (φ := fun y m o i => φ i y m o) (fun f b => ∑ i ∈ S, a i * f i = b) (by simp) (by rintro f _ g _ rfl rfl; simp [mul_add, sum_add_distrib]) j fun _ _ _ _ => rfl]
  refine sum_congr rfl fun i _ => congrArg _ ?_; apply nd_rel fun b (f : ι → FF) => b = f i; exacts [rfl, by rintro _ f _ g rfl rfl; rfl, fun _ _ _ _ => rfl]
theorem form_sum (G : ι → ℕ → ℕ → FF) (u lr x) : ∑ i ∈ S, a i * form d (G i) u lr x = form d (fun y c => ∑ i ∈ S, a i * G i y c) u lr x := by
  unfold form; split_ifs
  · simp only [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun r _ => ?_; split; swap; simp
    rw [nd_sum]; congr; funext y m o; simp only [lf, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun l _ => by split <;> simp
  · simp
theorem F_eq (u lr x) : F d g u lr x = form d (fun y c => if y < 2 ^ (8 + s d) ∧ c < 64 then g y c else 0) u lr x := by
  simp only [F, ip]; rw [← sum_product', sum_congr rfl fun _ _ => mul_comm _ _]; unfold M2; rw [form_sum]; refine congrArg (form d · u lr x) (funext₂ fun y c => ?_)
  rw [sum_congr rfl (g := fun p => if (c, y) = p then g y c else 0) fun p _ => by
    by_cases e : (c, y) = p; subst e; simp; rw [if_neg e, if_neg fun u => e (Prod.ext u.2 u.1), mul_zero], sum_ite_eq]
  simp only [mem_product, mem_range, and_comm]
theorem M2_bit {u} (h : u < 3) (lr x lc y) : Bit (M2 d u lr x lc y) := by
  rw [M2, form, if_pos h]; refine Bit.sum _ fun r _ => ?_; split; swap; exact .inl rfl
  exact nd_rel (z' := ()) (ad' := fun _ _ => ()) (ψ := fun _ _ _ => ()) (fun a _ => Bit a) (.inl rfl) (fun _ _ _ _ => Bit.add) _ fun _ _ _ _ => Bit.sum _ fun _ _ => by dsimp only; split_ifs <;> simp [Bit]
variable (h : wf d = true)
include h
theorem wf_sp : (0 < b0 d ∧ b1 d ≤ 2 ^ s d) ∧ (∀ i < nn d, ∀ t ∈ lfs d i, inR d t.1 = true ∧ t.2.2 < 64) ∧ ∀ r < nr d, (∀ k < 3, side d r k < nn d) ∧ inR d (adr d r) = true ∧ ∀ q < nr d, adr d q = adr d r → q = r := by
  simp only [wf, Bool.and_eq_true, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange, Fin.forall_iff, decide_eq_true_eq, true_imp_iff] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  refine ⟨a.2.2, fun i l => (b i l).2, fun r l => ⟨fun k y => ?_, ?_, fun q m e => ?_⟩⟩
  · have := (c r l).1; interval_cases k; exacts [this.1, this.2.1, this.2.2]
  · have := (c r l).2.1; rw [inR, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, adr, b1, b0]; omega
  · rw [← (c r l).2.2, ← (c q m).2.2, show rq d q = rq d r by unfold adr at e; omega]
theorem in_lt {y} (a : inR d y = true) : y < 2 ^ (8 + s d) := by have := (wf_sp h).1; simp only [inR, Bool.and_eq_true, decide_eq_true_eq] at a; rw [pow_add]; omega
/-- no bit row outside the region -/
theorem M2_out {u x} (a : u < 3) (b : inR d x = false) (lr c y) : M2 d u lr x c y = 0 := by
  rw [M2, form, if_pos a]; exact sum_eq_zero fun r m => if_neg fun e => by rw [← e, ((wf_sp h).2.2 r (mem_range.1 m)).2.1] at b; cases b
variable {w : ℕ → K}
local notation "Fw" => F d fun y c => cd (ek (w y)) c
theorem F_row {u lr r} (a : u < 3) (l : lr < 64) (m : r < nr d) : Fw u lr (adr d r) = bF ((nv d w (side d r u)).getLsbD lr) := by
  obtain ⟨-, p, q⟩ := wf_sp h; replace q := q r m
  rw [F_eq, form, if_pos a, sum_eq_single_of_mem r (mem_range.2 m) fun j x n => if_neg fun e => n (q.2.2 j (mem_range.1 x) e), if_pos rfl]
  refine nd_rel (fun a (b : K) => a = bF (b.getLsbD lr)) (by simp [bF]) (by rintro _ b _ c rfl rfl; rw [BitVec.getLsbD_xor, bF_xor]) _ fun j x t y => ?_
  obtain ⟨i, o⟩ := p j (x.trans_lt (q.1 u a)) t y; have := in_lt h i
  rw [lf, sum_eq_single_of_mem ((lr + 64 - t.2.2) % 64) (mem_range.2 (by omega)) fun c x n => if_neg fun e => n (by have := mem_range.1 x; omega), BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt o,
    show ∀ z : K, (if lr < t.2.2 then z.getLsbD (64 - t.2.2 + lr) else decide (lr < 64) && z.getLsbD (lr - t.2.2)) = z.getLsbD ((lr + 64 - t.2.2) % 64) from fun z => by
      rw [decide_eq_true l, Bool.true_and]; split <;> congr 1 <;> omega, BitVec.getLsbD_and, if_pos (And.intro this (by omega)), cd_ek]
  simp only [show ((lr + 64 - t.2.2) % 64 + t.2.2) % 64 = lr by omega, and_true]; generalize BitVec.getLsbD _ _ = x, BitVec.getLsbD _ _ = y; cases x <;> cases y <;> rfl
/-- THE ROWS: the region's relation, and the block rows outside it -/
theorem holds {C} {N : Fr FF C} (c : N.cd = cd) (n : s d ≤ N.nb) {x} (r : (fx d N).Rel x fun y => ek (w y)) :
    (∀ k < 2 ^ (N.nb - s d), Holds d fun y => w (y + 2 ^ (8 + s d) * k)) ∧ ∀ j < 2 ^ N.nb, ¬ (b0 d ≤ j % 2 ^ s d ∧ j % 2 ^ s d < b1 d) → ∀ q < 16384, N.bl (fun y => ek (w y)) 0 q j * N.bl (fun y => ek (w y)) 1 q j = N.bl (fun y => ek (w y)) 2 q j := by
  obtain ⟨a, -⟩ := r; have z := (wf_sp h).1
  have f : ∀ k u l y, (fx d N).fm (fun y => ek (w y)) k (M2 d u l y) = F d (fun y c => cd (ek ((fun y => w (y + 2 ^ (8 + s d) * k)) y)) c) u l y := fun _ _ _ _ => by rw [Fx.fm, c]; rfl
  refine ⟨fun k p r m => BitVec.eq_of_getLsbD_eq fun l u => ?_, fun j l o q m => ?_⟩
  · have i := ((wf_sp h).2.2 r m).2.1; rw [inR, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at i
    have v : adr d r / 256 < 2 ^ s d := by omega
    have := a (adr d r / 256 + 2 ^ s d * k) (by show _ < 2 ^ N.nb; rw [show N.nb = s d + (N.nb - s d) by omega, pow_add]; nlinarith) (256 * l + adr d r % 256) (by omega)
    simp only [Fx.bl, dm v, i, and_self, if_true, zero_add, f, show (256 * l + adr d r % 256) / 256 = l by omega, show (256 * l + adr d r % 256) % 256 + 256 * (adr d r / 256) = adr d r by omega] at this
    rw [F_row h (by omega) u m, F_row h (by omega) u m, F_row h (by omega) u m] at this; rw [BitVec.getLsbD_and, bF_and this]
  · have e : ∀ u < 3, (fx d N).bl (fun y => ek (w y)) u q j = N.bl (fun y => ek (w y)) u q j := fun u y => by
      have i : inR d (q % 256 + 256 * (j % 2 ^ s d)) = false := by rw [inR, show (q % 256 + 256 * (j % 2 ^ s d)) / 256 = j % 2 ^ s d by omega]; simpa using o
      simp [Fx.bl, o, Fx.fm, ip, M2_out h y i]
    rw [← e 0 (by omega), ← e 1 (by omega), ← e 2 (by omega)]; exact a j l q m
#print axioms holds
end RegionReader
