import Extraction.Grow
import Extraction.Tree
import MainLines.WordReader
/-! Kernels, resampling, exchange with costs, more on trees, the reader as a law. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
namespace Law
variable {α β : Type} [Fintype α] [Fintype β]
noncomputable def dirac (a : α) : Law α := ⟨fun b => ind (b = a), fun _ => ind_nonneg _, by simp [ind]⟩
theorem E_dirac (a : α) (f : α → ℝ) : (dirac a).E f = f a := by simp [E, dirac, ind]
/-- A sample a, then a sample from k a. -/
noncomputable def ext (μ : Law α) (k : α → Law β) : Law (α × β) where
  w x := μ.w x.1 * (k x.1).w x.2
  nonneg x := mul_nonneg (μ.nonneg _) ((k _).nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, Law.total, mul_one]
theorem E_ext (μ : Law α) (k : α → Law β) (f : α × β → ℝ) : (μ.ext k).E f = μ.E fun a => (k a).E fun b => f (a, b) := by
  simp only [E, ext, Fintype.sum_prod_type, mul_sum, mul_assoc]
theorem E_listSum {ι : Type} (μ : Law α) (l : List ι) (f : ι → α → ℝ) :
    μ.E (fun a => (l.map fun e => f e a).sum) = (l.map fun e => μ.E (f e)).sum := by
  induction l with
  | nil => simp [E_const]
  | cons e l ih => simp only [List.map_cons, List.sum_cons, E_add, ih]
theorem pi_resample {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → Law α) (e : ι)
    (F : (ι → α) → α → ℝ) (hF : ∀ x b, F (Function.update x e b) = F x) :
    (pi μ).E (fun x => F x (x e)) = (pi μ).E fun x => (μ e).E (F x) := by
  have inv : Function.Involutive fun x : (ι → α) × α => (Function.update x.1 e x.2, x.1 e) := fun x => by simp
  have w : ∀ x b, (pi μ).w (Function.update x e b) * (μ e).w (x e) = (pi μ).w x * (μ e).w b := by
    intro x b
    simp only [pi, ← mul_prod_erase univ _ (mem_univ e), Function.update_self]
    rw [prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]; ring
  simp only [E, mul_sum]
  rw [← Fintype.sum_prod_type', ← inv.bijective.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← one_mul (_ * _), ← (μ e).total, sum_mul]
  exact sum_congr rfl fun b _ => by simp only [hF]; linear_combination (-(F x (x e))) * w x b
noncomputable def comp (μ : Law α) : FiniteLaws.Comp α :=
  ⟨μ.w, 0, μ.nonneg, by rw [show FiniteLaws.U α = univ by ext; simp]; exact μ.total, le_rfl⟩
noncomputable def ofComp (c : FiniteLaws.Comp α) : Law α := ⟨c.w, c.w0, by rw [← c.w1, show FiniteLaws.U α = univ by ext; simp]⟩
theorem E_comp (μ : Law α) (f) : μ.comp.E f = μ.E f := FiniteLaws.Comp.E_eq _ _
theorem E_ofComp (c : FiniteLaws.Comp α) (f) : (ofComp c).E f = c.E f := (FiniteLaws.Comp.E_eq _ _).symm
end Law

theorem ind_or6 {p a b c d e f : Prop} (h : p → ((((a ∨ b) ∨ c) ∨ d) ∨ e) ∨ f) :
    ind p ≤ ind a + ind b + ind c + ind d + ind e + ind f := by
  refine (ind_mono h).trans ?_
  iterate 4 refine (ind_or _ _).trans (add_le_add ?_ le_rfl)
  exact ind_or _ _
theorem elim_nonneg {α : Type} (o : Option α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ o.elim 0 f := by
  cases o; exacts [le_rfl, h _]
theorem fReads_le_eReads {Ω V : Type} (val : Ω → Option V) (K : ℕ) (pos : Ω → Finset ℕ) (u : V) (W : Finset ℕ)
    (l : List Ω) : fReads val K u ∅ l ≤ eReads val K pos u W l := by
  unfold eReads; split_ifs
  · exact (Nat.sInf_mem (s := {j | fReads val K u ∅ l ≤ j ∧ (W ⊆ opened val pos u (l.take j) ∨ j = l.length)})
      ⟨l.length, fReads_le val K u l ∅, Or.inr rfl⟩).1
  · exact le_rfl

/-- The cost of the draws with index in J. -/
noncomputable def pay {Ω : Type} (cost : Ω → ℝ) (l : List Ω) (J : Finset ℕ) : ℝ := ∑ j ∈ J, l[j]?.elim 0 cost
section
variable {Ω : Type} [Fintype Ω] (μ : Law Ω)
theorem cost_eq (cost : Ω → ℝ) (n : ℕ) : ∀ New : List Ω → Ω → Prop,
    μ.E (fun H => μ.Ex n fun l => ∑ j ∈ range n, ind (New (l.take j) H) * l[j]?.elim 0 cost) =
    μ.E (fun H => μ.Ex n fun l => ∑ j ∈ range n, ind (New (l.take j) H)) * μ.E cost := by
  induction n with
  | zero => intro New; simp [Law.Ex_zero, Law.E_const]
  | succ n ih =>
    intro New
    simp only [Law.Ex_succ, sum_range_succ', List.take_succ_cons, List.take_zero, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.elim_some, Law.Ex_add, Law.Ex_const, Law.E_add, Law.E_const, Law.E_mul, Law.E_mul',
      add_mul]
    rw [μ.E_comm μ, μ.E_comm μ fun H a => μ.Ex n fun l => ∑ j ∈ range n, ind (New (a :: l.take j) H)]
    congr 1
    exact (μ.E_congr fun a => ih fun l => New (a :: l)).trans (Law.E_mul' _ _ _)
/-- Exchange, given E: H and the draws have one law μ. -/
theorem exchange_cost (New : List Ω → Ω → Prop) (c n : ℕ)
    (hc : ∀ l : List Ω, #{j ∈ range l.length | NewAt New l j} ≤ c) (cost : Ω → ℝ) (c0 : ∀ a, 0 ≤ cost a)
    (paid : Ω → List Ω → Finset ℕ) (hp : ∀ H l, ∀ j ∈ paid H l, j < l.length ∧ New (l.take j) H) :
    μ.E (fun H => μ.Ex n fun l => pay cost l (paid H l)) ≤ c * μ.E cost := by
  refine (μ.E_mono fun H => μ.Ex_mono n (g := fun l => ∑ j ∈ range n, ind (New (l.take j) H) * l[j]?.elim 0 cost)
    fun l hl => ?_).trans ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun j hj => by rw [ind_pos (hp H l j hj).2, one_mul]))
      (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (hl ▸ (hp H l j hj).1)) fun j _ _ =>
        mul_nonneg (ind_nonneg _) (elim_nonneg _ c0))
  · rw [cost_eq, exchange_eq]
    refine mul_le_mul_of_nonneg_right (Law.E_le _ fun v => ?_) (μ.E_nonneg c0)
    have := hc (List.ofFn v)
    rw [List.length_ofFn] at this
    exact (sum_ind (range n) (NewAt New _)).trans_le (Nat.cast_le.mpr this)
end

namespace Tree
variable {Qry Ans : Type} [Fintype Ans]
/-- The answered queries with g = 0 on a run, in order. -/
def qlog (t : Tree Qry Ans) (H : t.Run) : List (Qry × Ans) := (t.log H).map fun e => (t.qry e.1, e.2)
theorem mem_log_graft (t : Tree Qry Ans) : ∀ s a H, (s, a) ∈ t.log (t.graft s a H) := by
  induction t with
  | leaf => intro s; exact s.elim
  | coin n μ nx ih => rintro ⟨i, s⟩ a H; exact List.mem_map_of_mem (ih i s a H)
  | sample q fl fk ih1 ih2 =>
    rintro (_ | s | ⟨b, s⟩) a H
    · exact List.mem_cons_self
    · exact List.mem_map_of_mem (ih1 s a H)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih2 b s a H))
theorem past_lt (t : Tree Qry Ans) : ∀ s, ∀ e ∈ t.past s, (t.past e.1).length < (t.past s).length := by
  induction t with
  | leaf => intro s; exact s.elim
  | coin n μ nx ih =>
    rintro ⟨i, s⟩ e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    simpa [past] using ih i s e' he'
  | sample q fl fk ih1 ih2 =>
    rintro (_ | s | ⟨b, s⟩) e he
    · cases he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      simpa [past] using ih1 s e' he'
    · rcases List.mem_cons.mp he with rfl | he
      · simp [past]
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        simpa [past] using ih2 b s e' he'
theorem past_sum (t : Tree Qry Ans) : ∀ H, 2 * ((t.log H).map fun e => (t.past e.1).length).sum + (t.log H).length =
    (t.log H).length ^ 2 := by
  induction t with
  | leaf => intro H; rfl
  | coin n μ nx ih => rintro ⟨i, H⟩; simpa [log, past, Function.comp_def] using ih i H
  | sample q fl fk ih1 ih2 =>
    rintro (H | ⟨a, H⟩)
    · simpa [log, past, Function.comp_def] using ih1 H
    · have := ih2 a H
      simp only [log, past, Function.comp_def, List.map_cons, List.map_map, List.length_cons, List.length_map,
        List.sum_cons, List.length_nil, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
      nlinarith
theorem tri (t : Tree Qry Ans) (H : t.Run) {e e'} (h : e ∈ t.log H) (h' : e' ∈ t.log H) :
    e = e' ∨ e ∈ t.past e'.1 ∨ e' ∈ t.past e.1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h'
  have pw := List.pairwise_iff_getElem.mp (t.pairwise_past H)
  rcases lt_trichotomy i j with c | rfl | c
  exacts [Or.inr (Or.inl (pw i j hi hj c)), Or.inl rfl, Or.inr (Or.inr (pw j i hj hi c))]
/-- Query budget with charges that depend on the fork point. -/
theorem budget' (O : Oracle Qry Ans) (m : ℝ) (t : Tree Qry Ans) : ∀ Λ : t.Fork → ℝ, (∀ s, O.γ (t.qry s) * Λ s ≤ m) →
    ∑ s, reach O t s * Λ s ≤ m * (law O t).E fun H => t.nq H := by
  induction t with
  | leaf => intro Λ _; simp only [nq, Law.E_const]; exact (Fintype.sum_empty (ι := Empty) _).trans_le (by simp)
  | coin n μ nx ih =>
    intro Λ h
    rw [E_coin, fsum_coin, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [reach, nq, mul_assoc, ← mul_sum]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ih i _ fun s => h ⟨i, s⟩) (μ.nonneg i)
  | sample q fl fk ih1 ih2 =>
    intro Λ h
    rw [E_sample, fsum_sample]
    simp only [reach, nq, mul_assoc, ← mul_sum, Nat.cast_add, Nat.cast_one, Law.E_add, Law.E_const, mul_add,
      sum_add_distrib, mul_one, (O.law q).total]
    have h1 := mul_le_mul_of_nonneg_left (ih1 _ fun s => h (some (.inl s))) (sub_nonneg.mpr (O.γ1 q))
    have h2 : ∑ a, (O.law q).w a * ∑ s, reach O (fk a) s * Λ (some (.inr ⟨a, s⟩)) ≤
        m * ∑ a, (O.law q).w a * (law O (fk a)).E fun H => (fk a).nq H := by
      rw [mul_sum]; refine sum_le_sum fun a _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih2 a _ fun s => h (some (.inr ⟨a, s⟩))) ((O.law q).nonneg a)
    have h3 := mul_le_mul_of_nonneg_left h2 (O.γ0 q)
    have h4 : O.γ q * Λ none ≤ m := h none
    nlinarith
end Tree

/-! ### The reader -/
/-- Parameters of Read: l_j points z and ν_j draws for each stage. -/
structure RP (K : Type) where
  (k1 k2 l1 l2 l3 ν1 ν2 ν3 : ℕ)
  z1 : Fin l1 → K
  z2 : Fin l2 → K
  z3 : Fin l3 → K
namespace RP
open FiniteLaws FiniteLaws.Par
variable {K : Type} [Field K] [Fintype K] (r : RP K)
/-- Words have k1 + 1 rows and k2 + 1 columns. -/
abbrev par : Par K := ⟨r.k1, r.k2, r.l1, r.l2, r.l3, r.ν1, r.ν2, r.ν3, r.z1, r.z2, r.z3, 1⟩
noncomputable def β (l k : ℕ) : ℝ := l / (l + 1 - k : ℕ)
noncomputable def n : ℝ := r.l1 * r.ν1 + r.l2 * r.ν2 + r.l3 * r.ν3
noncomputable def ζ : ℝ := (β r.l1 (r.k1 + 1) * r.ν1 ^ 2 + β r.l2 (r.k2 + 1) * r.ν2 ^ 2 + β r.l3 ((r.k1 + 1) * (r.k2 + 1)) * r.ν3 ^ 2) /
  2 / Fintype.card K
noncomputable def α : ℝ := 0.84 * β r.l1 (r.k1 + 1) / (r.ν1 - 3) + 0.84 * β r.l2 (r.k2 + 1) / (r.ν2 - 3) +
  0.84 * β r.l3 ((r.k1 + 1) * (r.k2 + 1)) / (r.ν3 - 3)
variable {Ω Rs : Type} [Fintype Ω] [Finite Rs] (D : Law Ω) (Lv : Ω → Prop) (pt : Ω → r.par.Cn) (rs : Ω → Rs) (ev : Ω → K)
/-- The law of the output of Read from the run o, and its mean number of draws. -/
noncomputable def read (o : Ω) : Law r.par.Mat := Law.ofComp (Get D.comp 1 Lv pt rs ev o)
noncomputable def draws (o : Ω) : ℝ := (Get D.comp 1 Lv pt rs ev o).cost - 1
theorem draws_eq (o : Ω) : r.draws D Lv pt rs ev o = scost D.comp 1 Lv (cls pt rs Par.l1 d1) r.ν1 o +
    scost D.comp 1 Lv (cls pt rs Par.l2 d2) r.ν2 o + scost D.comp 1 Lv (cls pt rs Par.l1 d3) r.ν3 o := by
  simp only [draws, Get, s1, s2, s3, Comp.cost_bind, stage_cost, Comp.cost_time _ zero_le_one, Comp.E_const]; ring
theorem draws_nonneg (o : Ω) : 0 ≤ r.draws D Lv pt rs ev o := by
  rw [draws_eq]; unfold scost
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Comp.c0 _)
/-- The reader, draws. -/
theorem read_time : D.E (fun o => ind (Lv o) * r.draws D Lv pt rs ev o) ≤ r.n := by
  have a := scost_le D.comp 1 Lv zero_le_one (cls pt rs Par.l1 d1) r.ν1
  have b := scost_le D.comp 1 Lv zero_le_one (cls pt rs Par.l2 d2) r.ν2
  have c := scost_le D.comp 1 Lv zero_le_one (cls pt rs Par.l1 d3) r.ν3
  simp only [draws_eq, mul_add, Law.E_add, Law.E_comp, Fintype.card_fin, mul_one, n] at *
  exact add_le_add (add_le_add a b) c
/-- The reader, error. -/
theorem read_err (h : r.par.OK) (un : ∀ c c' q, D.P (fun o => pt o = c ∧ rs o = q) = D.P fun o => pt o = c' ∧ rs o = q)
    (W : r.par.Mat) (U : Rs → Fin (r.k1 + 1) → K) :
    D.E (fun o => ind (Lv o ∧ ev o = tv W (pt o) (U (rs o))) * (r.read D Lv pt rs ev o).P (· ≠ W)) ≤
      r.α * D.P (fun o => Lv o ∧ ¬ ev o = tv W (pt o) (U (rs o))) + r.ζ := by
  have := get_err D.comp 1 Lv pt rs ev h (fun c c' q => (D.E_comp _).trans ((un c c' q).trans (D.E_comp _).symm)) W U
  simp only [Comp.Pr, Law.E_comp] at this
  simp only [read, Law.P, Law.E_ofComp]
  have ka : ∀ (l k ν : ℕ), 6 ≤ ν → be l k * (0.84 / ((ν : ℝ) - 2)) ≤ 0.84 * β l k / (ν - 3) := fun l k ν hν => by
    have : (6 : ℝ) ≤ ν := by exact_mod_cast hν
    rw [← mul_div_assoc, mul_comm]
    exact div_le_div_of_nonneg_left (by unfold be; positivity) (by linarith) (by linarith)
  refine this.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add (add_le_add (ka _ _ _ h.m1) (ka _ _ _ h.m2))
    (ka _ _ _ h.m3)) (D.P_nonneg _)) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  rw [one_mul]; exact le_of_eq (by unfold Par.k3 be β; ring)
theorem ζ0 : 0 ≤ r.ζ := by unfold ζ β; positivity
theorem n0 : 0 ≤ r.n := by unfold n; positivity
theorem α0 (h : r.par.OK) : 0 ≤ r.α := by
  have k : ∀ (l k ν : ℕ), 6 ≤ ν → 0 ≤ 0.84 * β l k / ((ν : ℝ) - 3) := fun l k ν hν =>
    div_nonneg (by unfold β; positivity) (by have : (6 : ℝ) ≤ ν := by exact_mod_cast hν
                                             linarith)
  exact add_nonneg (add_nonneg (k _ _ _ h.m1) (k _ _ _ h.m2)) (k _ _ _ h.m3)
end RP
end TapeTheorems
