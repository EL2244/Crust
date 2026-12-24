import CircuitFiles.Header
/-! The registry of the theorems for abstract programs takes the slots, sizes, tables and weights of the prototype. -/
open Finset Classical
namespace StepInputs
open TowerField RecursiveGate NodeHiding
open RecursiveVerifier (Mx t4 dE eqT_hi Shp Shw)
open TowerProofs (eqT trunc)
open RecursiveVerifier.ProductDecider (Mt)
open CompiledCircuits.DerivationTables (ids kids rk wide reg sp shape)
/-- The 14 bits of a row, the 12 of a block and the 16 of a word and a selector start at bits 0, 19 and 36 of the 54. -/
def place (n p : ℕ) : ℕ := if n = 42 then p % 2 ^ 14 + 2 ^ 19 * (p / 2 ^ 14 % 2 ^ 12) + 2 ^ 36 * (p / 2 ^ 26) else p
def size (i : ℕ) : ℕ := if i < 5 then 42 else 54
theorem kids_le (i) : ∀ l ∈ kids i, ∀ j ∈ l, rk j ≤ rk i ∧ size j ≤ size i := by
  unfold kids; split <;> first | decide +kernel | nofun
theorem place_ok (i j) (h : size j ≤ size i) (p) (l : p < 2 ^ size j) : ∃! q, q < 2 ^ size i ∧ place (size i) q = place (size j) p := by
  unfold size at *
  split_ifs at * with a b b
  · refine ⟨p, ⟨l, rfl⟩, fun q e => ?_⟩
    simp only [place, if_true] at e; omega
  · omega
  · refine ⟨place 42 p, ⟨?_, rfl⟩, fun q e => e.2⟩
    simp only [place, if_true]; omega
  · exact ⟨p, ⟨l, rfl⟩, fun q e => e.2⟩

variable {Rt Pf Dt Z : Type} {e : ℕ} (g : Gt) (R₀ : NodeHiding.Reg KK FF ℕ Rt Pf Dt Z e)
/-- the slots and ranks of the soundness theorems' registry, with the matrices of g; hashes, verifiers and apps are those of R₀ -/
noncomputable def laid : NodeHiding.Reg KK FF ℕ Rt Pf Dt Z e :=
  { R₀ with
    rank := rk
    slots := fun i => (kids i).map fun l => {j | j ∈ l}
    hides := fun i => i ∈ ids ∧ i ≠ 65 ∧ ¬ wide i
    n := size
    M := Mx 19 17 (Mt g.k g.R.C)
    n_le := fun i => by unfold size; split_ifs <;> omega
    slot_le := fun i _ m j c => by obtain ⟨l, a, rfl⟩ := List.mem_map.mp m; exact kids_le i l a j c
    pos := place
    pos_ok := place_ok }
/-- 12 or 17 bits for blocks, and 3 or 5 for ids -/
def Sized (i : ℕ) : Prop := g.R.nb i = (if i < 5 then 12 else 17) ∧ g.R.ib i = if i < 5 then 3 else 5
/-- The registry that the checks run on has these sizes, slots and ranks. -/
theorem built_sized (c z ct a key) : let g := gtH c z ct a key
    g.kids = kids ∧ g.X.lo = rk ∧ g.R.ids = ids ∧ ∀ i ∈ ids, Sized g i ∧ (g.R.s i).nb ≤ g.R.nb i := by
  have s : ∀ i ∈ ids, spec (reg z.b) i = sp z.b i := fun i m => by
    have : ids.find? (· = i) = some i := by revert i; decide
    rw [spec, reg, List.find?_toArray, List.find?_map]; exact congrArg (fun o => (Option.map (sp z.b) o).getD _) this
  have d : ∀ n, dimB (reg z.b) n = ids.foldl (fun a i => if i < 2 ^ n then max a (shape i)[0]! else a) 0 := fun n => by
    rw [dimB, reg, List.foldl_toArray', List.foldl_map] <;> rfl
  have h : ∀ e, ((shOf e).elim id (·.s)).nb = e[0]! := fun e => by unfold shOf; dsimp only; split <;> rfl
  refine ⟨rfl, rfl, by simp [Gt.R, rgOf, Rg.of, gtH, reg, Function.comp_def, sp], fun i m => ?_⟩
  simp only [Sized, Rg.s, Gt.R, rgOf, Rg.of, gtH, s i m, d, h, sp]
  revert i; decide +kernel
/-- Each id folds on the table that the theorems for files use. A child's weights keep their row, block, word and selector in its
parent's fold, and are 0 elsewhere. -/
theorem layout_fits : let R := laid g R₀
    (∀ i, Sized g i → R.n i = g.R.np i ∧ ∀ p < 2 ^ R.n i, R.tab (R.n i) p = registryTable g i p) ∧
    (∀ W, ∀ q < 2 ^ 54, R.lift 42 54 (t4 14 12 W) q =
      t4 19 17 (fun x y z u => if x < 2 ^ 14 ∧ y < 2 ^ 12 ∧ u < 2 ^ 8 then W x y z u else 0) q) ∧
    ∀ i w, ∀ q < 2 ^ R.n i, R.lift (R.n i) (R.n i) w q = w q := by
  have k : ∀ {α} (W : ℕ → ℕ → ℕ → ℕ → α) p, t4 19 17 W (place 42 p) = t4 14 12 W p := fun W p => by
    simp only [t4, place, if_true]; congr 1 <;> omega
  refine ⟨fun i ⟨a, b⟩ => ?_, fun W q l => ?_, fun i w q l => ?_⟩
  · simp only [laid, Rg.np, NodeHiding.Reg.tab, registryTable, a, b, size]
    split_ifs
    · exact ⟨rfl, fun p _ => k _ p⟩
    · exact ⟨rfl, fun p _ => rfl⟩
  · show ∑ p ∈ range (2 ^ 42), (if q = place 42 p then t4 14 12 W p else 0) = _
    by_cases c : ∃ p < 2 ^ 42, q = place 42 p
    · obtain ⟨p, m, rfl⟩ := c
      rw [sum_eq_single_of_mem p (mem_range.mpr m) fun x _ n => if_neg fun c => n (by simp only [place, if_true] at c; omega),
        if_pos rfl, k]
      exact (if_pos (by omega)).symm
    · rw [sum_eq_zero fun p m => if_neg fun c' => c ⟨p, mem_range.mp m, c'⟩]
      refine (if_neg fun c' => c ⟨q % 2 ^ 19 + 2 ^ 14 * (q / 2 ^ 19 % 2 ^ 17) + 2 ^ 26 * (q / 2 ^ 36), by omega, ?_⟩).symm
      have a : ∀ x < 2 ^ 14, ∀ y < 2 ^ 12, ∀ z, place 42 (x + 2 ^ 14 * y + 2 ^ 26 * z) = x + 2 ^ 19 * y + 2 ^ 36 * z := fun x a y b z => by
        rw [place, if_pos rfl, show (x + 2 ^ 14 * y + 2 ^ 26 * z) / 2 ^ 14 = y + 2 ^ 12 * z by omega]; omega
      rw [a _ c'.1 _ c'.2.1]; omega
  · obtain ⟨p, -, u⟩ := place_ok i i le_rfl q l
    exact (sum_eq_single_of_mem q (mem_range.mpr l) fun x m n =>
      if_neg fun c => n ((u x ⟨mem_range.mp m, c.symm⟩).trans (u q ⟨l, rfl⟩).symm)).trans (if_pos rfl)
theorem eqn_t4 (a b s) (r : ℕ → FF) {q} (l : q < 2 ^ (a + (b + (8 + s)))) : eqn (a + (b + (8 + s))) r q = t4 a b (fun x y z u =>
    eqT (Rn a fun t => r (0 + t)) x * eqT (Rn b fun t => r (a + t)) y * eqT (Rn 8 fun t => r (a + b + t)) z * eqT (Rn s fun t => r (a + b + 8 + t)) u) q := by
  have k : ∀ m n (r : ℕ → FF) q, q < 2 ^ (m + n) → eqn (m + n) r q = eqT (Rn m r) (q % 2 ^ m) * eqn n (sh m r) (q / 2 ^ m) ∧ q / 2 ^ m < 2 ^ n := fun m n r q l =>
    have c := Nat.mod_lt q (Nat.two_pow_pos m)
    ⟨by rw [show eqT (Rn m r) _ = _ from eqT_eqn m r _ c, ← eqn_split m n r _ c, Nat.mod_add_div], Nat.div_lt_of_lt_mul (by rwa [← pow_add])⟩
  have k1 := k _ _ r q l; have k2 := k _ _ (sh a r) _ k1.2; have k3 := k _ _ (sh b (sh a r)) _ k2.2
  rw [k1.1, k2.1, k3.1, ← show eqT (Rn s _) _ = _ from eqT_eqn s _ _ k3.2]
  simp only [t4, mul_assoc, zero_add, add_assoc]; rfl
/-- If V° leaves the weights of the soundness theorems on the child's cube, the three claims in the parent's fold have the weights of
those theorems, in their order: the accumulator, the bit matrices, the circuit. -/
theorem claims_fit {i} {y : Nm} {o : Obj ℕ Rt FF Pf} (a : Sized g i) (b : Sized g y.id) (le : size y.id ≤ size i)
    (ok : (g.R.sh y.id).elim Shp.ok Shw.ok) (nb : (g.R.s y.id).nb ≤ g.R.nb y.id) (e : o.id = y.id) (ac : ∀ t < size y.id, o.acc.1 t = dE (y.m.drop 10) t)
    (wt : ∀ c, (laid g R₀).wts o c = g.R.wt y.id y (if c then 2 else 1)) :
    ∀ j < 3, ∀ q < 2 ^ size i, (((laid g R₀).claims (size i) o).getD j 0).1 q = g.R.wt i y j q := by
  have up : ∀ j, ∀ q < 2 ^ size i, (laid g R₀).lift (size y.id) (size i) (g.R.wt y.id y j) q = g.R.wt i y j q := fun j q l => by
    obtain ⟨-, f, f'⟩ := layout_fits g R₀
    by_cases s : size y.id = size i
    · have : g.R.nb y.id = g.R.nb i := by rw [a.1, b.1]; unfold size at s; split_ifs at * <;> omega
      rw [s, show (laid g R₀).lift (size i) (size i) _ q = _ from f' i _ q l]
      simp only [Rg.wt, this]
    · obtain ⟨s, s'⟩ : y.id < 5 ∧ ¬ i < 5 := by unfold size at s le; split_ifs at * <;> omega
      obtain ⟨l1, -, l3, l4⟩ := pt_len y.G ok; change _ = (g.R.s y.id).nb + 8 at l1 l3
      change _ → _ = (g.R.s y.id).nb - 11 + 15 ∧ (g.R.s y.id).nb - 10 = (g.R.s y.id).nb - 11 + 1 at l4
      simp only [Sized, size, s, s', if_true, if_false] at a b l ⊢
      simp only [Rg.wt, a.1, b.1, b.2] at nb ⊢
      refine (f _ q l).trans ?_
      unfold t4
      generalize q % 2 ^ 19 = x; generalize q / 2 ^ 19 % 2 ^ 17 = v; generalize q / 2 ^ 19 / 2 ^ 17 % 2 ^ 8 = z; generalize q / 2 ^ 19 / 2 ^ 17 / 2 ^ 8 = u
      refine (ite_eq_left_iff.mpr fun c => Eq.symm ?_)
      have p : ∀ {l : List FF} {n x}, l.length ≤ n → 2 ^ n ≤ x → eqT l x = 0 := fun h c => eqT_hi _ _ ((Nat.pow_le_pow_right two_pos h).trans c)
      have t : ∀ {f : ℕ → FF} {x}, 64 ≤ x → trunc 64 f x = 0 := fun h => if_neg (by omega)
      rcases (show 2 ^ 14 ≤ x ∨ 2 ^ 12 ≤ v ∨ 2 ^ 8 ≤ u by omega) with c | c | c <;> split_ifs with j0 j1 w w
      all_goals first
        | (rw [p (len_Rn ..).le c]; simp; done)
        | (rw [t (x := x / 2 ^ 8) (by omega)]; simp; done)
        | (rw [t (x := v) (by omega)]; simp; done)
        | (rw [List.getD_eq_default _ _ (by simp; omega)]; simp; done)
        | (rw [p (x := x) (by have := l4 w; simp; omega) c]; simp; done)
        | (rw [p (x := x) (by simp; omega) c]; simp; done)
        | (rw [p (x := v) (by simp; omega) c]; simp; done)
        | omega
        | simp
  intro j lj q l
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · show (laid g R₀).lift (size o.id) _ (eqn (size o.id) o.acc.1) q = _
    rw [e, eqn_congr ac, ← up 0 q l]
    refine sum_congr rfl fun p m => ?_
    have : eqn (size y.id) (dE (y.m.drop 10)) p = g.R.wt y.id y 0 p := by
      have s : size y.id = g.R.nb y.id + 2 + (g.R.nb y.id + (8 + (5 + g.R.ib y.id))) := by rw [b.1, b.2, size]; split_ifs <;> rfl
      rw [s] at m ⊢
      exact eqn_t4 _ _ _ _ (mem_range.mp m)
    rw [this]
  · show (laid g R₀).lift (size o.id) _ ((laid g R₀).wts o false) q = _
    rw [e, wt]; exact up 1 q l
  · show (laid g R₀).lift (size o.id) _ ((laid g R₀).wts o true) q = _
    rw [e, wt]; exact up 2 q l
/-- An initial segment would not do: entry 2¹⁴ is in row 0 of the small table and in row 2¹⁴ of the large one. -/
theorem layout_needed (T : ℕ → ℕ → ℕ → FF) : Mx 14 12 T (2 ^ 14) = T 0 0 256 ∧ Mx 19 17 T (2 ^ 14) = T 0 (2 ^ 14) 0 := by
  constructor <;> norm_num [Mx, t4]
end StepInputs
#print axioms StepInputs.built_sized
#print axioms StepInputs.layout_fits
#print axioms StepInputs.claims_fit
#print axioms StepInputs.layout_needed
