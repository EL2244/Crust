import TowerZeroKnowledge.FrontProver
/-! Shifts of the committed table and what they move. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {F K Cell : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2]
local notation "ι" => algebraMap F K
def pt1 (a : ℕ) (k : K) (c : ℕ) : K := if c = a then k else 0
theorem dot_one {n a} (h : a < n) (A : ℕ → K) (k) : dot n A (pt1 a k) = A a * k := by simp [dot, pt1, h]
theorem dot_add (n) (A f g : ℕ → K) : dot n A (fun c => f c + g c) = dot n A f + dot n A g := by simp only [dot, mul_add, sum_add_distrib]
theorem dot_nil {n} {A f : ℕ → K} (h : ∀ c, A c = 0 ∨ f c = 0) : dot n A f = 0 := sum_eq_zero fun c _ => mul_eq_zero.mpr (h c)
namespace NL
/-- Side conditions of hiding. w rows, t openings, mk = places that carry fresh masks, J1 = (instance, row) pairs of the first rank test, J2 = rows of the second. -/
structure HZ (N : NL F K Cell) (w t : ℕ) (mk : ℕ → ℕ → Prop) (J1 : Finset (ℕ × ℕ)) (J2 : Finset ℕ) : Prop where
  zone : ∀ i < w, ∀ c < t, mk i c
  pc : ∀ i, t ≤ N.pc i ∧ N.pc i ≠ N.off
  off : N.pc 0 < N.off ∧ N.off < N.kd
  pad : ∀ i < N.n1 + N.n2, N.pc i < N.kd ∧ (∀ j < 8, mk (N.rp j) (N.pc i)) ∧ ∀ k < N.n1 + N.n2, N.pc k = N.pc i → k = i
  pm : ∀ j < 8, N.rp j < w ∧ N.rm j < w ∧ mk (N.rp j) N.off ∧ (∀ c < N.kd, mk (N.rm j) c) ∧ (∀ u < 2 ^ N.cb, ∀ y, N.ro u y ≠ some (N.rp j) ∧ N.ro u y ≠ some (N.rm j)) ∧
    ∀ k < 8, N.rp k ≠ N.rm j ∧ (N.rp k = N.rp j → k = j) ∧ (N.rm k = N.rm j → k = j)
  ro : ∀ u < 2 ^ N.cb, ∀ u' < 2 ^ N.cb, ∀ y < N.RD.prod, ∀ y' < N.RD.prod, ∀ i, N.ro u y = some i → N.ro u' y' = some i → u = u' ∧ y = y'
  j1 : ∀ x ∈ J1, x.1 < 2 ^ N.NI ∧ x.2 < N.RD.prod ∧ N.off + x.1 / 2 ^ N.cb < N.kd ∧ ∃ i < w, N.ro (x.1 % 2 ^ N.cb) x.2 = some i ∧ mk i (N.off + x.1 / 2 ^ N.cb)
  j2 : ∀ i ∈ J2, i < w ∧ mk i (N.pc 0) ∧ ∀ j < 8, N.rp j ≠ i
  xj : ∀ k, ∃ e : ℕ → F, ∑ j ∈ range 8, N.xj j * ι (e j) = k
  bs : ∀ c < 16, ∃ a : F, ι a = N.bs c
variable (N : NL F K Cell) (w : ℕ) (mk : ℕ → ℕ → Prop)
/-- the prover's two rank tests and its tests on l(pc 0), a(off) -/
def G1 (J1 : Finset (ℕ × ℕ)) (r : List K) (a : List (ℕ × K)) : Prop := ∀ k, ∃ T ⊆ J1, ∑ x ∈ T, wt N.R.L a x.2 * eqT r x.1 = k
def G2 (J2 : Finset ℕ) (m : Md K) : Prop := N.Lw m (N.pc 0) ≠ 0 ∧ N.Aw m N.off ≠ 0 ∧ ∀ k, ∃ e : ℕ → F, (∀ i, e i ≠ 0 → i ∈ J2) ∧ N.g0 w m e = k
def Sup (δ : ℕ → ℕ → F) : Prop := ∀ i c, δ i c ≠ 0 → i < w ∧ c < N.kd ∧ mk i c
noncomputable def put (r : ℕ → ℕ) (k : ℕ → K) (i c : ℕ) : F := ∑ j ∈ range 8, if r j = i ∧ k c ≠ 0 then epsilon (fun e : ℕ → F => ∑ j ∈ range 8, N.xj j * ι (e j) = k c) j else 0
def yF (m : Md K) (x : K) (f : ℕ → ℕ → F) (c : ℕ) : K := N.g0 w m (f · c) + x * N.cell w N.rp (f · c) + x ^ 2 * N.cell w N.rm (f · c)
variable {N w mk}
theorem tr_add {n} (a b : ℕ → F) (i) : trunc n (fun i => a i + b i) i = trunc n a i + trunc n b i := by unfold trunc; split_ifs <;> simp
theorem sy_add (a b : ℕ → F) (u y) : N.sy w (fun i => a i + b i) u y = N.sy w a u y + N.sy w b u y := by unfold sy; cases N.ro u y <;> simp [tr_add]
theorem g0_add (m) (a b : ℕ → F) : N.g0 w m (fun i => a i + b i) = N.g0 w m a + N.g0 w m b := by simp only [g0, sy_add, map_add, dot_add]
theorem cell_add (r) (a b : ℕ → F) : N.cell w r (fun i => a i + b i) = N.cell w r a + N.cell w r b := by simp only [cell, tr_add, map_add, mul_add, sum_add_distrib]
theorem sym_add (f g : ℕ → ℕ → F) (I y) : N.sym w (f + g) I y = N.sym w f I y + N.sym w g I y := by simp only [sym, Pi.add_apply, sy_add, tr_add]
theorem sy_nil {e : ℕ → F} {u y} (h : ∀ i, N.ro u y = some i → e i = 0) : N.sy w e u y = 0 := by
  unfold sy; cases z : N.ro u y <;> simp [trunc]; exact fun _ => h _ z
theorem g0_nil {m} {e : ℕ → F} (h : ∀ u < 2 ^ N.cb, ∀ y i, N.ro u y = some i → e i = 0) : N.g0 w m e = 0 := by
  unfold g0; rw [dot]; exact sum_eq_zero fun u l => by simp [dot, fun y => sy_nil (w := w) (h u (mem_range.mp l) y)]
theorem cell_nil {r} {e : ℕ → F} (h : ∀ j < 8, e (r j) = 0) : N.cell w r e = 0 := sum_eq_zero fun j m => by simp [trunc, h j (mem_range.mp m)]
theorem put_ne {r k i c} (h : N.put r k i c ≠ 0) : ∃ j < 8, r j = i ∧ k c ≠ 0 := by
  obtain ⟨j, m, z⟩ := exists_ne_zero_of_sum_ne_zero h; exact ⟨j, mem_range.mp m, by by_contra n; exact z (if_neg n)⟩
theorem put_nil {r k i c} (h : ∀ j < 8, r j ≠ i) : N.put r k i c = 0 := by by_contra n; obtain ⟨j, a, b, _⟩ := put_ne n; exact h j a b
theorem cell_put {r k c} (s : ∀ k, ∃ e : ℕ → F, ∑ j ∈ range 8, N.xj j * ι (e j) = k) (h : ∀ j < 8, r j < w ∧ ∀ k < 8, r k = r j → k = j) : N.cell w r (N.put r k · c) = k c := by
  by_cases z : k c = 0
  · rw [z]; exact cell_nil fun j _ => by by_contra n; obtain ⟨_, _, _, y⟩ := put_ne n; exact y z
  refine Eq.trans (sum_congr rfl fun j m => ?_) (epsilon_spec (s (k c)))
  have := h j (mem_range.mp m)
  rw [trunc, if_pos this.1, put, sum_eq_single j (fun i a b => if_neg fun y => b (this.2 i (mem_range.mp a) y.1)) (fun y => (y m).elim), if_pos ⟨rfl, z⟩]
theorem Aw_nil (m) {c} (h : c < N.off) : N.Aw m c = 0 := by unfold Aw push; exact sum_eq_zero fun k _ => if_neg (by simp; omega)
theorem Lw_nil (m) {c} (h : ∀ i, N.pc i ≠ c) : N.Lw m c = 0 := by unfold Lw push; exact sum_eq_zero fun k _ => if_neg (by simpa using h k)
variable {t J1 J2} (z : N.HZ w t mk J1 J2)
include z
/-- a shift D + (kp in cell p) + (km in cell m) -/
theorem shift (D : ℕ → ℕ → F) (kp km : ℕ → K) (sD : N.Sup w mk D) (sp : ∀ c, kp c ≠ 0 → c < N.kd ∧ ∀ j < 8, mk (N.rp j) c) (sm : ∀ c, km c ≠ 0 → c < N.kd) (lo : ∀ i c, D i c ≠ 0 → c < N.off) :
    ∃ δ, N.Sup w mk δ ∧ (∀ i, (∀ j < 8, N.rm j ≠ i) → kp = 0 → δ i = D i) ∧ ∀ f, N.sym w (f + δ) = N.sym w f ∧ ∀ c, (∀ m, N.g0 w m ((f + δ) · c) = N.g0 w m (f · c) + N.g0 w m (D · c)) ∧
      N.cell w N.rp ((f + δ) · c) = N.cell w N.rp (f · c) + (N.cell w N.rp (D · c) + kp c) ∧ N.cell w N.rm ((f + δ) · c) = N.cell w N.rm (f · c) + (N.cell w N.rm (D · c) + km c) := by
  have a : ∀ k c, ∀ u < 2 ^ N.cb, ∀ y i, N.ro u y = some i → N.put N.rp k i c = 0 := fun k c u q y i e => put_nil fun j l x => ((z.pm j l).2.2.2.2.1 u q y).1 (x ▸ e)
  have b : ∀ k c, ∀ u < 2 ^ N.cb, ∀ y i, N.ro u y = some i → N.put N.rm k i c = 0 := fun k c u q y i e => put_nil fun j l x => ((z.pm j l).2.2.2.2.1 u q y).2 (x ▸ e)
  refine ⟨D + N.put N.rp kp + N.put N.rm km, fun i c n => ?_, fun i n e => funext fun c => by simp only [Pi.add_apply, put_nil n]; simp [e, put], fun f => ⟨funext₂ fun I y => ?_, fun c => ⟨fun m => ?_, ?_, ?_⟩⟩⟩
  · by_cases x : D i c = 0
    · by_cases y : N.put N.rp kp i c = 0
      · obtain ⟨j, l, rfl, e⟩ := put_ne (show N.put N.rm km i c ≠ 0 by simpa [x, y] using n); exact ⟨(z.pm j l).2.1, sm c e, (z.pm j l).2.2.2.1 c (sm c e)⟩
      · obtain ⟨j, l, rfl, e⟩ := put_ne y; exact ⟨(z.pm j l).1, (sp c e).1, (sp c e).2 j l⟩
    · exact sD i c x
  · rw [sym_add, add_eq_left, sym, trunc, sy_nil fun i e => ?_, ite_self]
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, a _ _ _ (Nat.mod_lt _ (by positivity)) _ _ e, b _ _ _ (Nat.mod_lt _ (by positivity)) _ _ e, add_zero, add_zero]
    by_contra n; exact absurd (lo _ _ n) (by simp)
  · simp only [Pi.add_apply, g0_add, g0_nil (a _ c), g0_nil (b _ c), add_zero]
  · simp only [Pi.add_apply, cell_add]
    rw [cell_put z.xj fun j l => ⟨(z.pm j l).1, fun k q => ((z.pm j l).2.2.2.2.2 k q).2.1⟩, cell_nil (e := fun i => N.put N.rm km i c) fun j l => put_nil fun k q => (((z.pm k q).2.2.2.2.2 j l).1).symm, add_zero]
  · simp only [Pi.add_apply, cell_add]
    rw [cell_put z.xj fun j l => ⟨(z.pm j l).2.1, fun k q => ((z.pm j l).2.2.2.2.2 k q).2.2⟩, cell_nil (e := fun i => N.put N.rp kp i c) fun j l => put_nil fun k q => ((z.pm j l).2.2.2.2.2 k q).1, add_zero]
variable [Fintype Cell] {ε : ℝ} (h : N.OK ε)
include h
omit z in
theorem cd_eq {a : F} {β : ℕ → K} (b : ∀ c, Bit (β c)) (e : ι a = ∑ c ∈ range 16, N.bs c * β c) : ∀ c < 16, N.cd a c = β c := fun c l => by
  have k : ∀ β : ℕ → K, (∀ c, Bit (β c)) → ∑ i ∈ ({i | β i.1 = 1} : Finset (Fin 16)), N.bs i = ∑ c ∈ range 16, N.bs c * β c := fun β b => by
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range fun c => N.bs c * β c]; exact sum_congr rfl fun i _ => by rcases b i with y | y <;> simp [y]
  have := Finset.ext_iff.mp (h.bs ((k _ (h.cd.1 a)).trans (((h.cd.2 a).symm.trans e).trans (k _ b).symm))) ⟨c, l⟩
  rcases h.cd.1 a c with x | x <;> rcases b c with y | y <;> simp_all
omit z in
theorem cd_add (a b : F) : ∀ c < 16, N.cd (a + b) c = N.cd a c + N.cd b c :=
  cd_eq h (fun c => by rcases h.cd.1 a c with x | x <;> rcases h.cd.1 b c with y | y <;> simp [x, y, Bit, CharTwo.add_self_eq_zero]) (by rw [map_add, h.cd.2, h.cd.2]; simp only [mul_add, sum_add_distrib])
/-- ring masks sweep s -/
theorem ring {r a} (lr : r.length = N.NI) (g : N.G1 J1 r a) (d : ℕ → K) : ∃ δ, N.Sup w mk δ ∧ ∀ f, ∀ c < 16, N.sF (N.bits w (f + δ)) r a c = N.sF (N.bits w f) r a c + d c := by
  choose T sT eT using fun c => g (d c)
  choose! b hb using z.bs
  let v : ℕ × ℕ → F := fun x => ∑ c ∈ range 16, if x ∈ T c then b c else 0
  have cv : ∀ x, ∀ c < 16, N.cd (v x) c = if x ∈ T c then 1 else 0 := fun x => cd_eq h (fun c => by unfold Bit; split_ifs <;> simp)
    (by rw [map_sum]; exact sum_congr rfl fun c m => by split_ifs <;> simp [hb c (mem_range.mp m)])
  refine ⟨fun i c => ∑ x ∈ J1, if N.ro (x.1 % 2 ^ N.cb) x.2 = some i ∧ N.off + x.1 / 2 ^ N.cb = c then v x else 0, fun i c n => ?_, fun f c l => ?_⟩
  · obtain ⟨x, m, y⟩ := exists_ne_zero_of_sum_ne_zero n
    obtain ⟨-, -, p, j, q, s, u⟩ := z.j1 x m
    obtain ⟨e, rfl⟩ : N.ro (x.1 % 2 ^ N.cb) x.2 = some i ∧ N.off + x.1 / 2 ^ N.cb = c := by by_contra n; exact y (if_neg n)
    cases s.symm.trans e; exact ⟨q, p, u⟩
  have sv : ∀ I, ∀ y < N.RD.prod, N.sym w (fun i c => ∑ x ∈ J1, if N.ro (x.1 % 2 ^ N.cb) x.2 = some i ∧ N.off + x.1 / 2 ^ N.cb = c then v x else 0) I y = v (I, y) := fun I y l => by
    have u : ∀ i, N.ro (I % 2 ^ N.cb) y = some i → ∀ x ∈ J1, x ≠ (I, y) → (if N.ro (x.1 % 2 ^ N.cb) x.2 = some i ∧ N.off + x.1 / 2 ^ N.cb = N.off + I / 2 ^ N.cb then v x else 0) = 0 :=
      fun i e x m n => if_neg fun q => n (by
        have := z.ro _ (Nat.mod_lt _ (by positivity)) _ (Nat.mod_lt _ (by positivity)) _ (z.j1 x m).2.1 _ l i q.1 e
        exact Prod.ext (by rw [← Nat.mod_add_div x.1 (2 ^ N.cb), this.1, Nat.add_left_cancel q.2, Nat.mod_add_div]) this.2)
    by_cases m : (I, y) ∈ J1
    · obtain ⟨-, -, p, j, q, s, -⟩ := z.j1 _ m
      dsimp only at p s
      simp only [sym, trunc, if_pos p, sy, s, Option.elim_some, if_pos q]
      rw [sum_eq_single_of_mem _ m (u j s), if_pos ⟨s, rfl⟩]
    · rw [sym, trunc, sy_nil fun i e => sum_eq_zero fun x k => u i e x k fun y => m (y ▸ k), ite_self]
      exact (sum_eq_zero fun c _ => if_neg fun y => m (sT c y)).symm
  simp only [sF, bits, sym_add, cd_add h _ _ c l, mle, mle_add, dot_add]
  congr 1
  simp only [← mle.eq_1, mle_eq, ip, dot, lr]
  rw [sum_congr rfl fun y m => by simp only [sv _ y (mem_range.mp m), cv _ c l, mul_sum]; rfl, sum_comm, ← sum_product', ← eT c]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  exact sum_congr (by ext x; simpa using fun m => ⟨(z.j1 x (sT c m)).1, (z.j1 x (sT c m)).2.1⟩) fun _ _ => rfl
end NL
end TowerProofs
