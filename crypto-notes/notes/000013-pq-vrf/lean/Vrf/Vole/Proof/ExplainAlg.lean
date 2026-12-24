import Vrf.Vole.Statement.Explain
import Vrf.Vole.Proof.CompleteRun
/-! # On tables with the hidden entries the prover sends the simulated proof -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V}

theorem add_cancel2 {M : Type} [AddCommGroup M] [Module F2 M] (x y : M) : x + y + y = x := by rw [add_assoc, add_self2, add_zero]
theorem sum_hidden {t t' : S.Tapes} {c : S.Chal} (i) (h : ∀ j, j ≠ part c i → t i j = t' i j) (h0 : (t' i (part c i)).2 = 0) :
    ∑ j, (t i j).2 = (t i (part c i)).2 + ∑ j, (t' i j).2 := by
  rw [← add_sum_erase _ _ (mem_univ (part c i)), ← add_sum_erase _ (fun j => (t' i j).2) (mem_univ (part c i)), h0, zero_add]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [h j (ne_of_mem_erase hj)])

namespace Ops
/-- The steps of the simulator on tables. -/
structure Looks (g : (z : Z) → V z) (x : R.St × R.Say) (σ : O.Salt) (c : S.Chal) (s : S.Leaves S.Seed) (d : S.Draws) (v : O.Seen)
    (h₁ : O.C.D) (c₁ : R.Ch) (h₂ : O.C.D) : Prop where
  t : v.t = fun i j => if j = part c i then (d.2.2.1 i, 0, 0) else val g (O.leaf σ i j (s i j))
  lab : v.lab = label (corrected (rows s v.t c) d.1 c)
  z : v.z = fun e => val g (O.hash σ (fun i j => (v.t i j).1) e (v.lab e))
  q : v.q = tags (corrected (rows s v.t c) d.1 c) fun e => v.z e + form e c • d.2.1 e
  first : h₁ = val g (O.C.first x.1 σ (fun i j => (v.t i j).1, d.1, d.2.1) x.2.1)
  one : (v.M, c₁) = val g (O.C.one h₁)
  rounds : (h₂, v.l) = val g (O.C.rounds R.more (fun _ => x.2.2 d.2.2.2.2.2) (val g (O.C.second h₁ d.2.2.2.1
    (R.beta x.1 x.2.1 v.M d.2.2.2.1 v.q (S.lift c)) (x.2.2 d.2.2.2.2.2 [c₁]))) [(c₁, x.2.2 d.2.2.2.2.2 [c₁])])
  chi : v.χ = val g (O.C.chi h₂)
  h : v.h = val g (O.C.third h₂ d.2.2.2.2.1 (Rel.const (R.batch x.1 x.2.1 v.l v.χ) d.2.2.2.2.1 v.q (S.lift c)))
  later : v.later = fun i => ⟨x.2.1, d.2.2.2.1, x.2.2 d.2.2.2.2.2 [c₁],
    fun r => x.2.2 d.2.2.2.2.2 ((v.l.map Prod.fst).drop (R.more - 1 - r)), d.2.2.2.2.1, c, i⟩
theorem looks (g x σ c s d) : ∃ h₁ c₁ h₂, Looks (O := O) g x σ c s d (val g (O.look x σ c s d)) h₁ c₁ h₂ := by
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  simp only [look, val_bind, val_pure, val_allD, val_all, val_ite]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (x : R.St × R.Say) (w : Bits S.Wit) (c : S.Chal) (d : S.Draws) (v : O.Seen)
/-- The slopes that the masks give. -/
def slope : S.Tags := (up w d.2.2.2.2.2, fun m => masks x w c d v (.inl m))
theorem masks_pad : (fun a => masks x w c d v (.inr a)) = d.2.2.2.2.2 := rfl
theorem masks_line : R.lines v.M (slope x w c d v) (fun k => along (R.quad x.1 x.2.1 k) (slope x w c d v).1
    (v.q + S.lift c • slope x w c d v).1 1) = d.2.2.2.1 := by
  funext r
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  simp only [Rel.lines, slope, masks, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply, add_zero, Prod.fst_add, Prod.smul_fst]
  rw [add_left_comm, add_self2, add_zero]
theorem tail_sum {K : Type} [Field K] {n : ℕ} (b : Fin n → K) (Δ : K) (k : Fin n) :
    ∑ m : Fin n with k ≤ m, Δ ^ (m.val - k.val) * b m = b k +
      if h : k.val + 1 < n then Δ * ∑ m : Fin n with (⟨k + 1, h⟩ : Fin n) ≤ m, Δ ^ (m.val - (k + 1)) * b m else 0 := by
  rw [← add_sum_erase _ _ (a := k) (by simp), Nat.sub_self, pow_zero, one_mul]
  congr 1
  split
  · next h =>
    rw [mul_sum]
    refine sum_congr (by ext m; simp only [mem_erase, mem_filter, mem_univ, true_and, Fin.le_def, ne_eq, Fin.ext_iff]; omega) fun m hm => ?_
    have : k.val + 1 ≤ m.val := by simpa [Fin.le_def] using hm
    rw [← mul_assoc, ← pow_succ']; congr 2; omega
  · next h => exact sum_eq_zero fun m hm => by have := m.2; simp only [mem_erase, mem_filter, mem_univ, true_and, Fin.le_def, ne_eq, Fin.ext_iff] at hm; omega
theorem masks_high (k : Fin S.dm) : Rel.coeffA (R.batch x.1 x.2.1 v.l v.χ) (slope x w c d v) (v.q + S.lift c • slope x w c d v) (k + 1) =
    d.2.2.2.2.1 k := by
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  have e1 (f : Fin S.dm → S.K) : ∑ m : Fin S.dm, (if m.val + 1 = k + 1 then f m else 0) = f k := by
    rw [sum_eq_single k] <;> simp +contextual [Fin.ext_iff]
  have e2 (f : Fin S.dm → S.K) : ∑ m : Fin S.dm, (if m.val = k + 1 then f m else 0) =
      if h : k.val + 1 < S.dm then f ⟨k + 1, h⟩ else 0 := by
    split
    · next h => rw [sum_eq_single ⟨k + 1, h⟩] <;> simp +contextual [Fin.ext_iff]
    · next h => exact sum_eq_zero fun m _ => if_neg (by have := m.2; omega)
  rw [Rel.coeffA, sum_add_distrib, e1, e2, Nat.add_sub_add_right]
  simp only [slope, masks, Sum.elim_inl, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [tail_sum _ _ k]
  have A (y q e a : S.K) : y + (q + e + (a + y + q + e)) = a := by
    linear_combination add_self2 y + add_self2 e + add_self2 q
  split
  · exact A ..
  · simpa using A _ 0 0 _
end Ops

section Honest
variable {x : R.St × R.Say} {w : Bits S.Wit} {c : S.Chal} {d : S.Draws} {left : S.Left} {v : O.Seen} {s : S.Leaves S.Seed} {t : S.Tapes}
  (hS : S.Exact) (h : ∀ i j, j ≠ part c i → t i j = v.t i j) (h0 : ∀ i, (v.t i (part c i)).2 = 0)
  (hX : ∀ i, t i (part c i) = (Ops.explain x w c d left v).1 i)
include h h0 hX
theorem total_res (i m) : (∑ j, share s t i j).2 m = cutAt (join (Function.invFun (fun y : S.Chal × Bits S.Spare => mask y.1 y.2)
    (Ops.masks x w c d v m)).1 (d.1.2 m + S.res (Ops.masks x w c d v m))) i := by
  have := congrArg (fun y => y.2 m) (sum_hidden i (h i) (h0 i))
  simp only [Prod.snd_sum, Prod.snd_add, Finset.sum_apply, Pi.add_apply, hX, Ops.explain] at this
  rw [add_cancel2] at this
  simpa only [share, Prod.snd_sum, Finset.sum_apply] using this
theorem total_tail (i) (hi : S.lead i) (k) : (∑ j, share s t i j).1 (.inr k) = d.1.1 ⟨i, hi⟩ k + w (.inr k) := by
  have := congrArg (fun y => y.1 k) (sum_hidden i (h i) (h0 i))
  simp only [Prod.fst_sum, Prod.fst_add, Finset.sum_apply, Pi.add_apply, hX, Ops.explain, dif_pos hi, Function.comp] at this
  rw [add_cancel2] at this
  simpa only [share, Prod.fst_sum, Finset.sum_apply, Sum.elim_inr] using this
include hS
theorem masks_explain : masks s t (Ops.explain x w c d left v).2.1 = Ops.masks x w c d v := by
  funext m
  refine .trans ?_ (Function.invFun_eq (hS.onto.2 (Ops.masks x w c d v m)))
  rw [masks]
  congr 1
  funext p
  rw [total_res h h0 hX]; simp [cutAt, join, p.2]
theorem fixes_explain : fixes s t w (Ops.explain x w c d left v).2.1 = d.1 := by
  refine Prod.ext (funext₂ fun i k => ?_) (funext₂ fun m p => ?_)
  · simp only [fixes]; rw [total_tail h h0 hX i.1 i.2, add_comm, add_cancel2]
  · simp only [fixes]; rw [masks_explain hS h h0 hX, total_res h h0 hX]
    simp only [cutAt, join, p.2, dite_false, Pi.add_apply]
    rw [add_comm, add_cancel2]
end Honest

/-- Explains, also at Δ = 0 in a large field. -/
theorem explains' (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) (g x w σ c s s' d left)
    (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hx : R.Holds x w) (hΔ : S.Wide c) (hs : ∀ i j, j ≠ part c i → s' i j = s i j)
    (hsum : ∀ i, S.lead i → ∑ j, S.head (s' i j) = w ∘ .inl) :
    let v := val g (O.look x σ c s d); let X := Ops.explain x w c d left v
    (∀ i, val g (O.leaf σ i (part c i) (s' i (part c i))) = X.1 i) →
    (∀ e, val g (O.hash σ (fun i j => (v.t i j).1) e (v.lab e + S.cut w)) = X.2.2 e) →
    let r := val g (O.upto x w σ s' X.2.1); r.1 = v.h ∧ r.2 c = O.shown d v := by
  intro v X hleaf hlab
  obtain ⟨h₁, c₁, h₂, hv⟩ : ∃ h₁ c₁ h₂, Ops.Looks g x σ c s d v h₁ c₁ h₂ := Ops.looks ..
  clear_value v
  let t : S.Tapes := fun i j => val g (O.leaf σ i j (s' i j))
  have h : ∀ i j, j ≠ part c i → t i j = v.t i j := fun i j e => by simp only [t, hv.t, if_neg e, hs i j e]
  have h0 : ∀ i, v.t i (part c i) = (d.2.2.1 i, 0, 0) := fun i => by simp only [hv.t, if_pos]
  have h0' : ∀ i, (v.t i (part c i)).2 = 0 := fun i => by rw [h0]; rfl
  have em : masks s' t X.2.1 = Ops.masks x w c d v := masks_explain hS h h0' hleaf
  have ef : fixes s' t w X.2.1 = d.1 := fixes_explain hS h h0' hleaf
  have ec : (fun i j => (t i j).1) = fun i j => (v.t i j).1 := funext₂ fun i j => by
    by_cases e : j = part c i
    · rw [e, h0]; exact (congrArg Prod.fst (hleaf i) :)
    · rw [h i j e]
  have er : rows s v.t c = rows s' t c := rows_congr fun i j e => ⟨(hs i j e).symm, (h i j e).symm⟩
  let H := fun e l => val g (O.hash σ (fun i j => (v.t i j).1) e l)
  have el (e) : v.lab e = label (rows s' t 0) e + form e c • S.cut w := by rw [hv.lab, er, ← ef, label_honest t _ hsum]
  have ez (e) : v.z e = H e (v.lab e) := by rw [hv.z]
  have eg : (fun e m => H e (label (rows s' t 0) e) m + H e (label (rows s' t 0) e + S.cut w) m +
      S.f e (masks s' t X.2.1 m)) = d.2.1 := funext₂ fun e m => by
    have a : H e (v.lab e + S.cut w) m = v.z e m + d.2.1 e m + S.f e (Ops.masks x w c d v m) := congrFun (hlab e) m
    rw [ez, el] at a
    rw [em]
    rcases F2_cases (form e c) with f | f <;> simp only [f, zero_smul, add_zero, one_smul, add_cancel2] at a <;> rw [a]
    · rw [add_assoc, add_cancel2, ← add_assoc, add_self2, zero_add]
    · rw [add_right_comm, add_cancel2, add_right_comm, add_self2, zero_add]
  have eu : slopes s' t w X.2.1 = Ops.slope x w c d v := by rw [slopes, em]; rfl
  have eq : (tags (rows s' t 0) fun e => H e (label (rows s' t 0) e)) = v.q + S.lift c • Ops.slope x w c d v := by
    have := congrArg Prod.snd (recover_honest hS (s := s) (t := t) (t' := v.t) (k := X.2.1) (c := c) hsum
      (fun c e l => val g (O.hash σ c e l)) (fun i j e => ⟨(hs i j e).symm, (h i j e).symm⟩) fun i => (congrFun₂ ec i _).symm)
    simp only [ec] at this
    rw [hv.q, funext ez, hv.lab, ← eu, ← ef, ← eg]
    exact (add_cancel2 ..).symm.trans (congrArg (· + _) this.symm)
  have eq' : v.q = (v.q + S.lift c • Ops.slope x w c d v) + S.lift c • Ops.slope x w c d v := (add_cancel2 ..).symm
  have hl : v.l = R.said (x.2.2 d.2.2.2.2.2) (v.l.map Prod.fst) ∧ v.l.length = R.more + 1 := by
    have := congrArg Prod.snd hv.rounds
    simp only at this
    rw [this]
    exact ⟨O.C.rounds_said g _ _ _ _ rfl, (O.C.rounds_drop g ..).1⟩
  have eβ := beta_honest' R (hR.quad x.1 x.2.1) v.M (Ops.slope x w c d v) (v.q + S.lift c • Ops.slope x w c d v) (hx _).1 hΔ.two
  rw [← eq', Ops.masks_line] at eβ
  have eA := const_honest' (φ := R.batch x.1 x.2.1 v.l v.χ) (lineDeg_sum (hR.high x.1 x.2.1 v.l) _) (Ops.slope x w c d v)
    (v.q + S.lift c • Ops.slope x w c d v) (by
      rw [hl.1]; simp [Rel.batch, Ops.slope, (hx d.2.2.2.2.2).2 (v.l.map Prod.fst) (by simpa using hl.2)]) hΔ.high
  rw [← eq', funext (Ops.masks_high x w c d v)] at eA
  have key : val g (O.upto x w σ s' X.2.1) = (fun b => (b.1, fun c' sent i o => (⟨sent, d.1, d.2.1, o, fun i => (v.t i (part c' i)).1, b.2 c' i⟩ : Proof O)))
      (val g (O.C.talk x.1 σ (fun i j => (v.t i j).1, d.1, d.2.1) x.2.1 (x.2.2 d.2.2.2.2.2) (Ops.slope x w c d v)
        (v.q + S.lift c • Ops.slope x w c d v))) := by
    rw [← eq, ← eu, ← ef, ← eg, ← Ops.masks_pad x w c d v, ← em]
    have : (fun i c' => (v.t i c').1) = _ := ec.symm
    simp only [H, congrFun₂ this]
    obtain ⟨s₀, m0, tell⟩ := x
    simp only [Ops.upto, Chain.talk, val_bind, val_pure, val_allD, val_all]
    rfl
  simp only [key, Chain.talk, val_bind, val_pure, ← hv.first, ← hv.one, Ops.masks_line, ← eβ, ← hv.rounds, ← hv.chi,
    Ops.masks_high, ← eA, ← hv.h, true_and]
  funext sent i o
  simp only [Ops.shown, hv.later, h0]
theorem explains : Explains := fun S R Z V O g x w σ c s s' d left hS hR hx hc =>
  explains' S R Z V O g x w σ c s s' d left hS hR hx (.of_ne hS.inj hc)
end Vrf.Vole
