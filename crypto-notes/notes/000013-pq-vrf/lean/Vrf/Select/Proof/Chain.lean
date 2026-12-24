import Vrf.Select.Proof.Planted
/-! # After the last point is named: the transcript is in the database, or a digest is hit later -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B α : Type} {V : X → Type} {J : ℕ} {D : Fin J → Type}
set_option linter.unusedSectionVars false
attribute [local irreducible] nsq tables

structure Links (V : X → Type) {J : ℕ} (D : Fin J → Type) where
  (uses : X → Fin J → Prop) (kind : X → Fin J → Prop) (digest : (i : Fin J) → (x : X) → V x → D i)
  (want : (i : Fin J) → (Fin J → Option X) → X → D i)
  later : ∀ i m m' z, (∀ l, i < l → m l = m' l) → want i m z = want i m' z
abbrev Script (X : Type) (J : ℕ) := Fin J → Option X
/-- The distinct points at the last k places. -/
def pts (m : Script X J) : ℕ → List X
  | 0 => []
  | k + 1 => if h : k < J then
      (m (Fin.rev ⟨k, h⟩)).elim (pts m k) fun x => if x ∈ pts m k then pts m k else x :: pts m k else pts m k
def trunc (m : Script X J) (k : ℕ) : Script X J := fun i => if J ≤ i + k then m i else none
theorem mem_pts (m : Script X J) (k x) : x ∈ pts m k ↔ ∃ i : Fin J, J ≤ i + k ∧ m i = some x := by
  induction k with
  | zero => simp [pts]
  | succ k ih =>
    rw [pts]; split_ifs with h
    · have : (∃ i : Fin J, J ≤ i + (k + 1) ∧ m i = some x) ↔ m (Fin.rev ⟨k, h⟩) = some x ∨ x ∈ pts m k := by
        rw [ih]; constructor
        · rintro ⟨i, l, e⟩
          by_cases c : J ≤ i + k
          · exact .inr ⟨i, c, e⟩
          · left; rw [← e]; congr 1; ext; simp; omega
        · rintro (e | ⟨i, l, e⟩)
          · exact ⟨_, by simp; omega, e⟩
          · exact ⟨i, by omega, e⟩
      rw [this]
      cases m (Fin.rev ⟨k, h⟩) with
      | none => simp
      | some y =>
        simp only [Option.elim_some, Option.some.injEq]; split_ifs with c
        · exact ⟨.inr, fun k => k.elim (· ▸ c) id⟩
        · simp [eq_comm]
    · rw [ih]; exact exists_congr fun i => and_congr_left' (by omega)
theorem pts_nodup (m : Script X J) (k) : (pts m k).Nodup := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [pts]; split_ifs with h
    · cases m (Fin.rev ⟨k, h⟩) with
      | none => exact ih
      | some y => simp only [Option.elim_some]; split_ifs <;> simp_all
    · exact ih
theorem pts_trunc (m : Script X J) {k n} (l : n ≤ k) : pts (trunc m k) n = pts m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pts, pts, ih (by omega)]; split_ifs with h
    · rw [trunc, if_pos (by simp; omega)]
    · rfl
theorem trunc_trunc (m : Script X J) (k) : trunc (trunc m k) k = trunc m k := by
  funext i; unfold trunc; split_ifs <;> rfl
namespace Links
variable (C : Links V D)
/-- The last k places chain up. -/
def Ch (g : Table V) (m : Script X J) (z : X) (k : ℕ) : Prop := ∀ i : Fin J, J ≤ i + k →
  if C.uses z i then ∃ x, m i = some x ∧ C.kind x i ∧ C.digest i x (g x) = C.want i m z else m i = none
theorem want_trunc (m z) {k} {i : Fin J} (l : J ≤ i + (k + 1)) : C.want i (trunc m k) z = C.want i m z :=
  C.later _ _ _ _ fun j hj => if_pos (by have : (i : ℕ) < j := hj; omega)
theorem Ch.cut {g m z k n} (h : C.Ch g m z n) (l : k ≤ n) : C.Ch g (trunc m k) z k := fun i hi => by
  have := h i (by omega)
  rwa [C.want_trunc m z (by omega), trunc, if_pos hi]
theorem Ch.congr {g g' m z k} (h : C.Ch g m z k) (e : ∀ x ∈ pts m k, g x = g' x) : C.Ch g' m z k := fun i hi => by
  have := h i hi
  split_ifs at this ⊢
  · obtain ⟨x, a, b, c⟩ := this
    exact ⟨x, a, b, e x ((mem_pts m k x).2 ⟨i, hi, a⟩) ▸ c⟩
  · exact this
variable [Fintype X] [∀ x, Fintype (V x)] [Fintype B] (ν : (x : X) → PMF (V x))
/-- Γ bounds the number of final parts of transcripts behind one point in a database. -/
def Few (Γ : Db V → ℝ≥0∞) : Prop := ∀ z k T, ∑ m : Script X J,
  ind (trunc m k = m) * (ind (∀ x ∈ pts m k, T x ≠ none) * ind (C.Ch (fill ν T) m z k)) ≤ Γ T
theorem parts_le {Γ} (few : C.Few ν Γ) (z k) (χ : Table V → Vec B) : ∑ m : Script X J, ind (trunc m k = m) *
    ∑ g, tables ν g * (ind (C.Ch g m z k) * nsq (cutsL ν (pts m k) χ g)) ≤ db ν Γ χ := by
  refine le_trans (le_of_eq ?_) (db_mono ν (few z k) χ)
  rw [db, dbOn_sum]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (marginal ν (pts_nodup m k) _ (fun g g' e => ?_) χ).symm
  rw [propext ⟨fun h => Ch.congr C h e, fun h => Ch.congr C h fun x hx => (e x hx).symm⟩]
end Links

variable [Fintype X] [∀ x, Fintype (V x)] [Fintype B] (ν : (x : X) → PMF (V x))
/-- The part in which the point at place J - 1 - k is new and absent. -/
def gap (m : Script X J) (χ : Table V → Vec B) (k : Fin J) : Table V → Vec B :=
  (m k.rev).elim 0 fun x => if x ∈ pts m k then 0 else avg ν x (cutsL ν (pts m k) χ)
theorem split_chain (m : Script X J) (χ : Table V → Vec B) : χ = cutsL ν (pts m J) χ + ∑ k, gap ν m χ k := by
  have : ∀ n (l : n ≤ J), χ = cutsL ν (pts m n) χ + ∑ k : Fin n, gap ν m χ (k.castLE l) := fun n => by
    induction n with
    | zero => simp [pts, cutsL]
    | succ n ih =>
      intro l
      rw [Fin.sum_univ_castSucc, pts, dif_pos (Nat.lt_of_succ_le l)]
      refine (ih (by omega)).trans ?_
      rw [add_comm (∑ k : Fin n, _) _, ← add_assoc]
      congr 1
      show _ = _ + (m (Fin.rev ⟨n, l⟩)).elim 0 fun x => if x ∈ pts m n then 0 else avg ν x (cutsL ν (pts m n) χ)
      cases m (Fin.rev ⟨n, l⟩) with
      | none => simp
      | some y => simp only [Option.elim_some]; split_ifs <;> simp [cutsL, cut]
  exact this J le_rfl

variable [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (C : Links V D) (lucky : Table V → Script X J → X → Prop)
/-- The output names a transcript with the last point z, which chains up and is lucky. -/
def Win (script : α → Option (Script X J × X)) (g : Table V) (y : α) (z : X) : Prop :=
  ∃ m, script y = some (m, z) ∧ lucky g m z ∧ C.Ch g m z J
variable {ν C lucky} {ε μ : ℝ≥0∞} {Γ : Db V → ℝ≥0∞}
theorem after (few : C.Few ν Γ) (top : μ ≠ ⊤) (zero : μ ≠ 0)
    (unif : ∀ x i, C.kind x i → ∀ y, (ν x).map (C.digest i x) y ≤ μ) (ne : ∀ g m z, lucky g m z → ∀ i, m i ≠ some z)
    (rare : ∀ g m z, ∑ v, ν z v * ind (lucky (update g z v) m z) ≤ ε) (script : α → Option (Script X J × X))
    (T : Skel X α) {q d h} (c : T.Caps q d h) (z : X) (P : V z → T.Ops V B) (ok : ∀ v, T.Ok (P v)) (χ : Table V → Vec B) :
    rt (∑' π, ∑ g, ∑ v, tables ν g * ν z v * ind (Win C lucky script (update g z v) (T.out π) z) * nsq (T.fin (P v) g π (χ g))) ≤
      (rt ε + J * rt (μ * wk q d h)) * rt (db ν Γ χ) := by
  let s (π : T.Path) : Script X J := (script (T.out π)).elim (fun _ => none) Prod.fst
  let w (i : T.Path × Table V × V z) := tables ν i.2.1 * ν z i.2.2 * ind (Win C lucky script (update i.2.1 z i.2.2) (T.out i.1) z)
  have flat : ∀ F : T.Path → Table V → V z → ℝ≥0∞, ∑' i : T.Path × Table V × V z, F i.1 i.2.1 i.2.2 = ∑' π, ∑ g, ∑ v, F π g v :=
    fun F => by rw [ENNReal.tsum_prod']; simp only [tsum_fintype, Fintype.sum_prod_type]
  have win : ∀ π g v, Win C lucky script (update g z v) (T.out π) z → lucky (update g z v) (s π) z ∧ C.Ch g (s π) z J := by
    rintro π g v ⟨m, e, l, ch⟩
    obtain rfl : s π = m := by simp [s, e]
    refine ⟨l, Links.Ch.congr C ch fun x hx => update_of_ne ?_ _ _⟩
    obtain ⟨i, -, hi⟩ := (mem_pts _ _ _).1 hx
    exact fun k => ne _ _ _ l i (k ▸ hi)
  rw [← flat fun π g v => _ * _ * ind (Win C lucky script (update g z v) (T.out π) z) * nsq (T.fin (P v) g π (χ g))]
  have e : ∀ i : T.Path × Table V × V z, T.fin (P i.2.2) i.2.1 i.1 (χ i.2.1) =
      T.fin (P i.2.2) i.2.1 i.1 (cutsL ν (pts (s i.1) J) χ i.2.1) + ∑ k, T.fin (P i.2.2) i.2.1 i.1 (gap ν (s i.1) χ k i.2.1) :=
    fun i => by conv_lhs => rw [split_chain ν (s i.1) χ, Pi.add_apply, Finset.sum_apply, map_add, map_sum]
  simp only [e]
  refine (rt_add_le w _ _).trans ?_
  rw [add_mul, mul_assoc, ← rt_mul, ← rt_mul]
  refine add_le_add (rt_mono ?_) ((rt_sum_le _ w _).trans ?_)
  · refine le_trans ?_ (mul_le_mul_right (C.parts_le ν few z J χ) ε)
    calc _ ≤ ∑' π, ∑ g, ∑ v, ∑ m : Script X J, tables ν g * ind (C.Ch g m z J) * (ν z v * ind (lucky (update g z v) m z)) *
            nsq (T.fin (P v) g π (cutsL ν (pts m J) χ g)) := by
          rw [← flat]
          refine ENNReal.tsum_le_tsum fun i => le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (s i.1)))
          by_cases k : Win C lucky script (update i.2.1 z i.2.2) (T.out i.1) z
          · simp [w, ind, k, win _ _ _ k]
          · simp [w, ind, k]
      _ ≤ ∑ g, ∑ v, ∑ m : Script X J, tables ν g * ind (C.Ch g m z J) * (ν z v * ind (lucky (update g z v) m z)) *
            nsq (cutsL ν (pts m J) χ g) := by
          simp only [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ENNReal.tsum_mul_left]
          exact Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun m _ =>
            mul_le_mul_right (T.fin_le _ (ok v) g _) _
      _ ≤ _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, show ind (trunc m J = m) = 1 from if_pos (funext fun i => if_pos (by omega))]
          exact (mul_le_mul_left (mul_le_mul_right (rare g m z) _) _).trans (le_of_eq (by ring))
  · refine (Finset.sum_le_card_nsmul _ _ (rt (μ * wk q d h * db ν Γ χ)) fun k _ => rt_mono ?_).trans (by simp)
    let u (m : Script X J) (π : T.Path) (x : X) := s π k.rev = some x ∧ C.kind x k.rev ∧ x ∉ pts m k
    have one := fun (v : V z) (m : Script X J) => plant ν T (P v) c (ok v) (cutsL ν (pts m k) χ) (fun g => ind (C.Ch g m z k)) (u m)
      (fun π x x' a b => Option.some.inj (a.1.symm.trans b.1)) (C.kind · k.rev)
      (fun π x a => ⟨a.2.1, fun g v => by
        have : ∀ y ∈ pts m k, update g x v y = g y := fun y hy => update_of_ne (fun e : y = x => a.2.2 (e ▸ hy)) _ _
        rw [propext ⟨fun h => Links.Ch.congr C h this, fun h => Links.Ch.congr C h fun y hy => (this y hy).symm⟩]⟩)
      (C.digest k.rev) (C.want k.rev m z) top zero fun x hx => unif x _ hx _
    calc _ ≤ ∑' π, ∑ g, ∑ v, ∑ m : Script X J, ∑ x, ν z v * (ind (trunc m k = m) * (tables ν g * (ind (C.Ch g m z k) * ind (u m π x) *
            ind (C.digest k.rev x (g x) = C.want k.rev m z) * nsq (T.fin (P v) g π (avg ν x (cutsL ν (pts m k) χ) g))))) := by
          rw [← flat]
          refine ENNReal.tsum_le_tsum fun i =>
            le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (trunc (s i.1) k)))
          by_cases W : Win C lucky script (update i.2.1 z i.2.2) (T.out i.1) z
          swap; · simp [w, ind, W]
          have ch := (win _ _ _ W).2
          cases hx : s i.1 k.rev with
          | none => simp [gap, hx]
          | some x =>
            by_cases new : x ∈ pts (s i.1) k
            · simp [gap, hx, new]
            have this := ch k.rev (by omega)
            split_ifs at this
            swap; · simp [hx] at this
            obtain ⟨x', a, b, e⟩ := this
            obtain rfl : x = x' := Option.some.inj (hx.symm.trans a)
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ x))
            rw [← C.want_trunc (s i.1) z (k := k) (by simp)] at e
            simp [w, u, ind, W, gap, hx, new, b, e, trunc_trunc, pts_trunc, Links.Ch.cut C ch k.2.le, mul_assoc, mul_left_comm]
      _ = ∑ v, ν z v * ∑ m : Script X J, ind (trunc m k = m) * ∑' π, ∑ x, ∑ g, tables ν g * (ind (C.Ch g m z k) * ind (u m π x) *
            ind (C.digest k.rev x (g x) = C.want k.rev m z) * nsq (T.fin (P v) g π (avg ν x (cutsL ν (pts m k) χ) g))) := by
          simp only [Finset.mul_sum, ← ENNReal.tsum_mul_left, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          refine tsum_congr fun π => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ ≤ ∑ v, ν z v * (μ * wk q d h * db ν Γ χ) := Finset.sum_le_sum fun v _ => mul_le_mul_right (le_trans
          (Finset.sum_le_sum fun m _ => mul_le_mul_right (one v m) _) (le_trans (le_of_eq (by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _))
            (mul_le_mul_right (C.parts_le ν few z k χ) _))) _
      _ = _ := by rw [← Finset.sum_mul, sum_pmf, one_mul]
end Vrf.Select
