import TowerProofs.TwoStageCells
/-! A finer count. If an old entry forbids one value to a new input, and a second one only when their colours differ, Q calls cost (1 - 1/2k) Q^2 with k colours. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
section
variable {Ent C : Type} [Fintype C] (col : Ent → C)
noncomputable def pot (D : Finset Ent) : ℝ := #D ^ 2 - (∑ c, (#{e ∈ D | col e = c} : ℝ) ^ 2) / 2
theorem pot_insert {D n} (h : n ∉ D) : pot col D + (#D + #{e ∈ D | col e ≠ col n}) ≤ pot col (insert n D) := by
  have a : ∑ c, (#{e ∈ insert n D | col e = c} : ℝ) ^ 2 = ∑ c, ((#{e ∈ D | col e = c} : ℝ) ^ 2 + if col n = c then 2 * (#{e ∈ D | col e = c} : ℝ) + 1 else 0) := sum_congr rfl fun c _ => by
    rw [filter_insert]; split
    · rw [card_insert_of_notMem fun m => h (mf.mp m).1]; push_cast; ring
    · ring
  have b : (#{e ∈ D | col e = col n} + #{e ∈ D | col e ≠ col n} : ℝ) = #D := by exact_mod_cast card_filter_add_card_filter_not _
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)] at a
  rw [pot, pot, a, card_insert_of_notMem h]; push_cast; linarith
theorem pot_mono (D n) : pot col D ≤ pot col (insert n D) := by
  by_cases h : n ∈ D
  · rw [insert_eq_of_mem h]
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (pot_insert col h)
theorem pot_nonneg (D) : 0 ≤ pot col D := by
  induction D using Finset.induction_on with
  | empty => simp [pot]
  | insert n D _ ih => exact ih.trans (pot_mono col D n)
theorem pot_le [Nonempty C] (D) : pot col D ≤ (1 - 1 / (2 * Fintype.card C)) * #D ^ 2 := by
  have a := sq_sum_le_card_mul_sum_sq (s := (univ : Finset C)) (f := fun c => (#{e ∈ D | col e = c} : ℝ))
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := col) fun _ _ => mem_univ _, card_univ] at a
  have k : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  rw [pot, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
omit [Fintype C] in
theorem hue_card {T : Type} (D : Finset Ent) (c) (f : Ent → Finset T) (h : ∀ e ∈ D, #(f e) ≤ 2 ∧ (col e = c → #(f e) ≤ 1)) : (#(D.biUnion f) : ℝ) ≤ #D + #{e ∈ D | col e ≠ c} := by
  rw [← Nat.cast_add, card_filter, card_eq_sum_ones D, ← sum_add_distrib]
  exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun e m => by split; exacts [(h e m).1, (h e m).2 (not_not.mp ‹_›)]))
end
namespace Ideal
variable {Qy Ent α : Type} (I : Ideal Qy Ent)
theorem cost_pot {b : Finset Ent → Qy → ℝ} {Ψ : Finset Ent → ℝ} {u : ℝ} {M : ℕ} (ω) (hb : ∀ D q, #D < M → b D q + Ψ D ≤ u + Ψ (insert (I.ans ω q) D)) (p : OP Qy Ent α) (D)
    (hM : #D + (p.calls (I.ans ω)).length ≤ M) : I.cost b ω p D + Ψ D ≤ (p.calls (I.ans ω)).length * u + Ψ (I.log ω p D) ∧ #(I.log ω p D) ≤ #D + (p.calls (I.ans ω)).length := by
  induction p generalizing D with
  | ret => simp [cost, OP.calls, log]
  | ask q k ih =>
    simp only [OP.calls, List.length_cons] at hM
    have c := card_insert_le (I.ans ω q) D
    have h1 := ih (I.ans ω q) (insert (I.ans ω q) D) (by omega)
    have h3 := hb D q (by omega)
    simp only [cost, log, OP.calls, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith [h1.1], by omega⟩
end Ideal
namespace Pw.Two
variable {In0 In Out Qy C α : Type} [Fintype Out] [Nonempty Out] [Fintype C] [Nonempty C] {ρ : ℝ} {M : ℕ} {P : Pw In0 Out ρ M} (t : P.Two In Qy) {R : Finset (In × Out × Out) → Prop}
theorem fwd1 {D q z} {β : ℝ} (hD : 2 * #D + 2 ≤ M) (ρ1 : 1 ≤ ρ) (hz : ∀ ω, t.src ω q = z) (f2 : ∀ e ∈ t.flat D, e.1 ≠ t.emb z)
    (tot : (#{c | R (insert (z, c) D) ∨ t.Late D z c.1} : ℝ) ≤ β * Fintype.card (Out × Out)) : (#{ω ∈ t.ideal.con D | R (insert (t.ideal.ans ω q) D)} : ℝ) ≤ ρ ^ 2 * β * #(t.ideal.con D) := by
  · have N0 : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos
    have fc := t.flat_card D
    have key := fiber_bound {ω ∈ t.ideal.con D | R (insert (t.ideal.ans ω q) D)} (P.fw · (t.emb z)) univ
      (fun y => (#{c | R (insert (z, y, c) D) ∨ t.Late D z y} : ℝ) * (ρ / Fintype.card Out * (ρ / Fintype.card Out * #(P.con (t.flat D))))) (fun _ _ => mem_univ _) fun y _ => by
      have h1 : (#(P.con (insert (t.emb z, y) (t.flat D))) : ℝ) ≤ ρ / Fintype.card Out * #(P.con (t.flat D)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ N0]; exact P.fwd _ _ y (by omega) f2
      have sub : ∀ ω ∈ ({ω ∈ {ω ∈ t.ideal.con D | R (insert (t.ideal.ans ω q) D)} | P.fw ω (t.emb z) = y} : Finset P.Ω),
          ω ∈ P.con (insert (t.emb z, y) (t.flat D)) ∧ R (insert (z, y, P.fw ω (t.sq z y)) D) := fun ω m => by
        simp only [mem_filter, con_eq] at m
        refine ⟨P.mem_con.mpr ((forall_mem_insert _ _ _).mpr ⟨m.2, P.mem_con.mp m.1.1⟩), ?_⟩
        have := m.1.2; simp only [hz, fw, m.2] at this; exact this
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
      by_cases l : t.Late D z y
      · refine (Nat.cast_le.mpr (card_le_card fun ω m => (sub ω m).1)).trans ?_
        rw [filter_true_of_mem fun _ _ => Or.inr l, card_univ, ← mul_assoc, mul_div_cancel₀ _ N0.ne']
        exact le_mul_of_one_le_left (by positivity) ρ1
      · refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ⟨(sub ω m).1, mf.mpr ⟨mem_univ _, .inl (sub ω m).2⟩⟩))
          (P.set _ (t.sq z y) _ (by have := card_insert_le (t.emb z, y) (t.flat D); omega) fun e me k => l ?_)
        rcases mem_insert.mp me with rfl | me
        · exact .inl k.symm
        · rcases mem_union.mp me with me | me <;> obtain ⟨e', m', rfl⟩ := mem_image.mp me
          exacts [.inr ⟨e', m', .inl k.symm⟩, .inr ⟨e', m', .inr k.symm⟩]
    refine key.trans ?_
    rw [card_filter, Fintype.sum_prod_type, Fintype.card_prod] at tot
    simp only [← card_filter] at tot
    rw [← sum_mul, ← Nat.cast_sum, con_eq]
    refine (mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by congr)) tot) (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp
/-- the bound with colours of inputs; a backward call matters only if it meets a well-formed input -/
theorem hue (col : In → C) {u p : ℝ} {Q : ℕ} (ρ1 : 1 ≤ ρ) (hu : 0 ≤ u) (hp : 0 ≤ p) (wf : In → Prop)
    (qry : ∀ q, (∃ z, ∀ ω, t.src ω q = z) ∨ ∀ D, #D < M → (#{ω ∈ P.con D | (∀ e ∈ D, e.1 ≠ t.emb (t.src ω q)) ∧ wf (t.src ω q)} : ℝ) ≤ ρ * u * #(P.con D))
    (hf : ∀ D z, ¬ R D → (∀ e ∈ D, e.1 ≠ z) → (#{c | R (insert (z, c) D) ∨ t.Late D z c.1} : ℝ) ≤ (u + p * (#D + #{e ∈ D | col e.1 ≠ col z})) * Fintype.card (Out × Out))
    (inert : ∀ D z c, (¬ wf z ∨ ∃ z' y, t.sq z' y = t.emb z) → (∀ e ∈ D, e.1 ≠ z) → R (insert (z, c) D) → R D)
    {D0} (h0 : ¬ R D0) (hM : 2 * (#D0 + Q) ≤ M) (A : OP Qy (In × Out × Out) α) (hQ : ∀ ω, (A.calls (t.ideal.ans ω)).length ≤ Q) :
    t.ideal.PrC D0 (fun ω => R (t.ideal.log ω A D0)) ≤ ρ ^ 2 * (Q * u + p * ((1 - 1 / (2 * Fintype.card C)) * (#D0 + Q) ^ 2)) := by
  have k : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos
  have k0 : (0 : ℝ) ≤ 1 - 1 / (2 * Fintype.card C) := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  let w : Finset (In × Out × Out) → Qy → ℝ := fun D q => if h : ∃ z, (∀ ω, t.src ω q = z) ∧ ∀ e ∈ D, e.1 ≠ z then #D + #{e ∈ D | col e.1 ≠ col h.choose} else 0
  have w0 : ∀ D q, 0 ≤ w D q := fun D q => by simp only [w]; split <;> positivity
  have h := t.ideal.lazy R (fun D q => if #D < #D0 + Q then ρ ^ 2 * (u + p * w D q) else 1) (fun D q => by have := w0 D q; split <;> positivity) (fun D q n => by
    have := w0 D q; have fc := t.flat_card D
    split; swap
    · rw [one_mul]; exact Nat.cast_le.mpr (card_filter_le _ _)
    have new : ∀ ω ∈ t.ideal.con D, R (insert (t.ideal.ans ω q) D) → (∀ e ∈ D, e.1 ≠ t.src ω q) ∧ (∀ e ∈ t.flat D, e.1 ≠ t.emb (t.src ω q)) ∧ wf (t.src ω q) := fun ω c r => by
      have f : ∀ e ∈ D, e.1 ≠ t.src ω q := fun e me k => by
        have : t.ideal.ans ω q = e := Prod.ext k.symm (show t.fw ω (t.src ω q) = e.2 from k ▸ (Ideal.mem_con _).mp c e me)
        rw [this, insert_eq_of_mem me] at r; exact n r
      refine ⟨f, fun e me k => ?_, by_contra fun x => n (inert D _ _ (.inl x) f r)⟩
      rcases mem_union.mp me with me | me <;> obtain ⟨e', m', rfl⟩ := mem_image.mp me
      exacts [f e' m' (t.inj k), n (inert D _ _ (.inr ⟨_, _, k⟩) f r)]
    rcases qry q with ⟨z, hz⟩ | h
    · by_cases ex : ∃ ω ∈ t.ideal.con D, R (insert (t.ideal.ans ω q) D)
      swap
      · rw [filter_false_of_mem fun ω c r => ex ⟨ω, c, r⟩, card_empty, Nat.cast_zero]; positivity
      obtain ⟨ω0, c0, r0⟩ := ex
      obtain ⟨f1, f2, -⟩ := new ω0 c0 r0
      rw [hz] at f1 f2
      have x : ∃ z, (∀ ω, t.src ω q = z) ∧ ∀ e ∈ D, e.1 ≠ z := ⟨z, hz, f1⟩
      refine t.fwd1 (by omega) ρ1 hz f2 ?_
      simp only [w, dif_pos x]; rw [(x.choose_spec.1 ω0).symm.trans (hz ω0)]; exact hf D z n f1
    · refine le_trans (Nat.cast_le.mpr (card_le_card fun ω c => mf.mpr ⟨t.con_eq D ▸ (mf.mp c).1, (new ω (mf.mp c).1 (mf.mp c).2).2⟩)) ((h (t.flat D) (by omega)).trans ?_)
      rw [con_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith) (le_add_of_nonneg_right (by positivity)) hu (by positivity)) (by positivity)) A D0 h0
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h.trans ?_)
  rw [mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun ω _ => ?_
  have q := hQ ω
  obtain ⟨a, b⟩ := t.ideal.cost_pot (b := fun D q => if #D < #D0 + Q then ρ ^ 2 * (u + p * w D q) else 1) (Ψ := fun D => ρ ^ 2 * p * pot (col ·.1) D) (u := ρ ^ 2 * u) (M := #D0 + Q) ω (fun D q l => by
    have : pot (col ·.1) D + w D q ≤ pot (col ·.1) (insert (t.ideal.ans ω q) D) := by
      simp only [w]; split
      · next x =>
        have y : t.ideal.ans ω q ∉ D := fun m => x.choose_spec.2 _ m (x.choose_spec.1 ω)
        rw [← x.choose_spec.1 ω]; convert pot_insert (fun e : In × Out × Out => col e.1) y
      · rw [add_zero]; exact pot_mono ..
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ ρ ^ 2 * p by positivity)
    rw [if_pos l]; linarith) A D0 (by omega)
  have c := mul_le_mul_of_nonneg_left ((pot_le (col ·.1) (t.ideal.log ω A D0)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show (_ : ℝ) ≤ #D0 + Q by exact_mod_cast b.trans (by omega)) 2) k0)) (show 0 ≤ ρ ^ 2 * p by positivity)
  have d := mul_nonneg (show 0 ≤ ρ ^ 2 * p by positivity) (pot_nonneg (fun e : In × Out × Out => col e.1) D0)
  have e := mul_le_mul_of_nonneg_right (show ((A.calls (t.ideal.ans ω)).length : ℝ) ≤ Q by exact_mod_cast q) (show 0 ≤ ρ ^ 2 * u by positivity)
  linarith
end Pw.Two
/-- the cells that matter have a digest among the values charged to old entries, or lie in a set of density u -/
theorem hue_dens {In Out C : Type} [Fintype Out] {σ : Sig In Out} {p u : ℝ} (p0 : 0 ≤ p) (hp : ∀ x d, (#{y | σ.dg (x, y) = d} : ℝ) ≤ p * Fintype.card Out) (col : In → C) {D : Finset (In × Out)} {z} (f : In × Out → Finset σ.Dg)
    (h : ∀ e ∈ D, #(f e) ≤ 2 ∧ (col e.1 = col z → #(f e) ≤ 1)) {E Nw : Out → Prop} {_ : DecidablePred E} (hB : (#{y | Nw y} : ℝ) ≤ u * Fintype.card Out) (s : ∀ y, E y → Nw y ∨ ∃ e ∈ D, σ.dg (z, y) ∈ f e) :
    (#{y | E y} : ℝ) ≤ (u + p * (#D + #{e ∈ D | col e.1 ≠ col z})) * Fintype.card Out := by
  have h3 := add_le_add hB ((Sig.hit_card hp z (D.biUnion f)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hue_card (col ·.1) D _ f h) p0) (by positivity)))
  rw [← Nat.cast_add] at h3
  refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by ring)))
  simp only [mem_union, mf, mem_univ, true_and, mem_biUnion] at m ⊢; exact s c m
#print axioms Pw.Two.hue
end TowerProofs
