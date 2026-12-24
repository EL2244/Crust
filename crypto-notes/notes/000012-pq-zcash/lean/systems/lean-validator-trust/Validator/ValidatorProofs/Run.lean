import Extraction.Filter
/-! A run is T uniform answers; the table keeps the first answer to a point; a rerun keeps the answers before j.
Resampling, union over steps, invariants, the mean number of reruns read. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ByteValidator.Core
open TapeTheorems
section
variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
noncomputable abbrev U (α : Type) [Fintype α] [Nonempty α] : Law α := Law.uniform α
theorem E_eq (f : α → ℝ) : (U α).E f = (∑ a, f a) / Fintype.card α := by
  simp only [Law.E, Law.uniform, ← mul_sum]; rw [one_div_mul_eq_div]
theorem P_eq (E : α → Prop) : (U α).P E = #{a | E a} / Fintype.card α := by rw [Law.P, E_eq, sum_ind]
theorem E_pair (f : α × β → ℝ) : (U (α × β)).E f = (U α).E fun a => (U β).E fun b => f (a, b) := by
  simp only [E_eq, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, Nat.cast_mul, div_div, mul_comm]
theorem E_equiv (e : α ≃ β) (f : β → ℝ) : (U α).E (fun a => f (e a)) = (U β).E f := by
  rw [E_eq, E_eq, e.sum_comp, Fintype.card_congr e]
theorem E_inv {s : α × β → α × β} (h : Function.Involutive s) (g : α → ℝ) : (U α).E g = (U α).E fun a => (U β).E fun b => g (s (a, b)).1 :=
  ((Law.E_congr _ fun a => (Law.E_const (U β) (g a)).symm).trans (E_pair fun z => g z.1).symm).trans
    ((E_equiv h.toPerm fun z => g z.1).symm.trans (E_pair _))
end
variable {Pt Ans : Type} [Fintype Ans] [Nonempty Ans] {T N : ℕ}
abbrev Run (Ans : Type) (T : ℕ) := Fin T → Ans
/-- Equal before step j. -/
def Same (j : ℕ) (ω ω' : Run Ans T) : Prop := ∀ i : Fin T, i.1 < j → ω i = ω' i
theorem Same.mono {j j'} {ω ω' : Run Ans T} (h : Same j ω ω') (l : j' ≤ j) : Same j' ω ω' := fun i x => h i (x.trans_le l)
theorem Same.symm {j} {ω ω' : Run Ans T} (h : Same j ω ω') : Same j ω' ω := fun i x => (h i x).symm
theorem Same.take {j} {ω ω' : Run Ans T} (h : Same j ω ω') : (List.ofFn ω).take j = (List.ofFn ω').take j :=
  List.ext_getElem (by simp) fun i a _ => by
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at a
    simp only [List.getElem_take, List.getElem_ofFn]; exact h ⟨i, a.2⟩ a.1
theorem same_update (ω : Run Ans T) (j : Fin T) (a) : Same j (Function.update ω j a) ω := fun _ l => Function.update_of_ne (Fin.ne_of_lt l) _ _
theorem resample (j : Fin T) (g : Run Ans T → ℝ) : (U _).E g = (U _).E fun ω => (U Ans).E fun a => g (Function.update ω j a) :=
  E_inv (s := fun z => (Function.update z.1 j z.2, z.1 j)) (fun z => by simp) g
/-- The answer at step j is uniform, whatever came before. -/
theorem fresh (j : Fin T) (F : Run Ans T → Ans → ℝ) (h : ∀ ω ω', Same j ω ω' → F ω = F ω') :
    (U _).E (fun ω => F ω (ω j)) = (U _).E fun ω => (U Ans).E (F ω) :=
  (resample j _).trans (Law.E_congr _ fun ω => Law.E_congr _ fun a => by rw [h _ _ (same_update ω j a), Function.update_self])
/-- **Union over steps.** -/
theorem union (B : Fin T → Run Ans T → Ans → Prop) (h : ∀ j : Fin T, ∀ ω ω', Same j ω ω' → B j ω = B j ω') {δ : Fin T → ℝ}
    (s : ∀ j ω, (U Ans).P (B j ω) ≤ δ j) : (U _).P (fun ω => ∃ j, B j ω (ω j)) ≤ ∑ j, δ j :=
  (Law.P_mono _ fun _ ⟨j, x⟩ => ⟨j, mem_univ j, x⟩).trans ((Law.P_exists _ _ fun j ω => B j ω (ω j)).trans (sum_le_sum fun j _ =>
    (fresh j (fun ω a => ind (B j ω a)) fun _ _ e => by rw [h j _ _ e]).trans_le (Law.E_le _ (s j))))
variable (ask : List Ans → Pt)
def pt (ω : Run Ans T) (j : ℕ) : Pt := ask ((List.ofFn ω).take j)
/-- The table after n steps. -/
noncomputable def tab (ω : Run Ans T) : ℕ → Pt → Option Ans
  | 0, _ => none
  | n + 1, p => (tab ω n p).or (if pt ask ω n = p then (List.ofFn ω)[n]? else none)
variable {ask}
theorem Same.pt {j} {ω ω' : Run Ans T} (h : Same j ω ω') : pt ask ω j = pt ask ω' j := congrArg ask h.take
theorem Same.tab {ω ω' : Run Ans T} : ∀ {j}, Same j ω ω' → tab ask ω j = tab ask ω' j
  | 0, _ => rfl
  | j + 1, h => funext fun p => by
    rw [Core.tab, Core.tab, Same.tab (h.mono j.le_succ), (h.mono j.le_succ).pt, ← List.getElem?_take_of_lt j.lt_succ_self, h.take,
      List.getElem?_take_of_lt j.lt_succ_self]
theorem tab_succ (ω : Run Ans T) (j : Fin T) : tab ask ω (j + 1) = if tab ask ω j (pt ask ω j) = none then
    Function.update (tab ask ω j) (pt ask ω j) (some (ω j)) else tab ask ω j := funext fun p => by
  rw [tab]
  by_cases e : pt ask ω j = p
  · subst e; cases h : tab ask ω j (pt ask ω j) <;> simp [h]
  · rw [if_neg e, Option.or_none]; split_ifs; exacts [(Function.update_of_ne (Ne.symm e) _ _).symm, rfl]
theorem tab_mono {ω : Run Ans T} {n n' p a} (l : n ≤ n') (h : tab ask ω n p = some a) : tab ask ω n' p = some a := by
  induction l with
  | refl => exact h
  | step _ ih => rw [tab, ih]; rfl
/-- An entry was made at one step, where the point was new. -/
theorem tab_src {ω : Run Ans T} {p a} : ∀ {n}, tab ask ω n p = some a → ∃ j : Fin T, j.1 < n ∧ pt ask ω j = p ∧ ω j = a ∧ tab ask ω j p = none
  | n + 1, h => by
    rw [tab] at h
    cases e : tab ask ω n p with
    | some b => rw [e] at h; exact (tab_src (e.trans h)).imp fun _ => .imp_left (·.trans n.lt_succ_self)
    | none =>
      rw [e, Option.none_or] at h
      split_ifs at h with x
      obtain ⟨l, y⟩ := List.getElem?_eq_some_iff.1 h
      exact ⟨⟨n, by simpa using l⟩, n.lt_succ_self, x, by simpa using y, e⟩
theorem tab_new {ω : Run Ans T} {j : Fin T} (h : tab ask ω j (pt ask ω j) = none) : tab ask ω (j + 1) (pt ask ω j) = some (ω j) := by
  rw [tab_succ, if_pos h, Function.update_self]
/-- **Invariants of the table** (kappa, clashes): a new point breaks I with chance δ at most. -/
theorem keeps (I : ℕ → (Pt → Option Ans) → Prop) (i0 : I 0 fun _ => none) (old : ∀ n g, I n g → I (n + 1) g) {δ : ℕ → ℝ} (d0 : ∀ n, 0 ≤ δ n)
    (new : ∀ n g p, I n g → g p = none → (U Ans).P (fun a => ¬ I (n + 1) (Function.update g p (some a))) ≤ δ n) :
    (U (Run Ans T)).P (fun ω => ∃ n ≤ T, ¬ I n (tab ask ω n)) ≤ ∑ j : Fin T, δ j := by
  refine le_trans (Law.P_mono _ fun ω x => ?_) (union (fun j ω a => (I j (tab ask ω j) ∧ tab ask ω j (pt ask ω j) = none) ∧
    ¬ I (j + 1) (Function.update (tab ask ω j) (pt ask ω j) (some a))) (fun j _ _ e => by rw [e.tab, e.pt]) fun j ω => ?_)
  · obtain ⟨n, l, h⟩ := x
    induction n with
    | zero => exact absurd i0 h
    | succ n ih =>
      by_cases x : I n (tab ask ω n)
      · rw [tab_succ ω ⟨n, l⟩] at h
        split_ifs at h with y
        exacts [⟨⟨n, l⟩, ⟨x, y⟩, h⟩, absurd (old _ _ x) h]
      · exact ih (n.le_succ.trans l) x
  · by_cases x : I j (tab ask ω j) ∧ tab ask ω j (pt ask ω j) = none
    exacts [(Law.P_mono _ fun _ => And.right).trans (new _ _ _ x.1 x.2), ((Law.P_mono _ fun _ y => x y.1).trans (Law.P_false _).le).trans (d0 _)]
/-- **Clash**: a label of the answer at step j lies among at most c * T labels that the earlier steps and the point fix. -/
theorem clash {Lab I : Type} [Fintype Lab] [Fintype I] (lab : I → Ans → Lab) (unif : ∀ i k, (U Ans).P (lab i · = k) ≤ 1 / Fintype.card Lab)
    (seen : Fin T → Run Ans T → Finset Lab) (h : ∀ j : Fin T, ∀ ω ω', Same j ω ω' → seen j ω = seen j ω') {c : ℕ} (few : ∀ j ω, #(seen j ω) ≤ c * T) :
    (U (Run Ans T)).P (fun ω => ∃ j i, lab i (ω j) ∈ seen j ω) ≤ Fintype.card I * c * T ^ 2 / Fintype.card Lab := by
  refine (union (fun j ω a => ∃ i, lab i a ∈ seen j ω) (fun j _ _ e => by rw [h j _ _ e])
    (δ := fun _ => Fintype.card I * (c * T * (1 / Fintype.card Lab))) fun j ω => ?_).trans_eq (by simp; ring)
  refine (Law.P_mono _ fun _ ⟨i, x⟩ => ⟨i, mem_univ i, x⟩).trans ((Law.P_exists _ _ fun i a => lab i a ∈ seen j ω).trans
    ((sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _)))
  refine (Law.P_mono _ fun a x => ⟨_, x, rfl⟩).trans ((Law.P_exists _ (seen j ω) fun k a => lab i a = k).trans
    ((sum_le_card_nsmul _ _ _ fun k _ => unif i k).trans ((nsmul_eq_mul _ _).trans_le ?_)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast few j ω) (by positivity)
variable (ask) (clear : Pt → Ans → Ans)
def rerun (ω : Run Ans T) (j : Fin T) (ω' : Run Ans T) : Run Ans T :=
  fun i => if i < j then ω i else if i = j then clear (pt ask ω j) (ω' i) else ω' i
variable (want : Run Ans T → Fin T → Set ℕ)
/-- What the first n reruns at step j give. -/
def cover (ω : Run Ans T) (τ : Fin N → Run Ans T) (j : Fin T) (n : ℕ) : Set ℕ := {p | ∃ k : Fin N, k.1 < n ∧ p ∈ want (rerun ask clear ω j (τ k)) j}
noncomputable def reads (ω : Run Ans T) (τ : Fin N → Run Ans T) (j : Fin T) : ℕ := sInf {n | want ω j ⊆ cover ask clear want ω τ j n ∨ n = N}
variable {ask clear want}
theorem same_rerun (ω : Run Ans T) (j : Fin T) (ω') : Same j ω (rerun ask clear ω j ω') := fun _ l => (if_pos l).symm
theorem Same.rerun {j : Fin T} {ω ω' : Run Ans T} (h : Same j ω ω') : rerun ask clear ω j = rerun ask clear ω' j :=
  funext fun x => funext fun i => by unfold Core.rerun; rw [h.pt]; split_ifs with l; exacts [h i l, rfl, rfl]
theorem reads_spec (ω : Run Ans T) (τ : Fin N → Run Ans T) (j) : want ω j ⊆ cover ask clear want ω τ j (reads ask clear want ω τ j) ∨
    reads ask clear want ω τ j = N := Nat.sInf_mem (s := {n | want ω j ⊆ cover ask clear want ω τ j n ∨ n = N}) ⟨N, .inr rfl⟩
variable {Z : Pt → Ans → Prop} {γ : Pt → ℝ} (law : ∀ p (f : Ans → ℝ), (U Ans).E (fun a => ind (Z p a) * f a) = γ p * (U Ans).E fun a => f (clear p a))
include law
/-- Given the past and zero bits at j, the run has the law of a rerun. -/
theorem lift (j : Fin T) (F : Run Ans T → Run Ans T → ℝ) (h : ∀ ω ω', Same j ω ω' → F ω = F ω') :
    (U _).E (fun ω => ind (Z (pt ask ω j) (ω j)) * F ω ω) = (U _).E fun ω => γ (pt ask ω j) * (U _).E fun x => F ω (rerun ask clear ω j x) := by
  let mix := fun (ω x : Run Ans T) (i : Fin T) => if i < j then ω i else x i
  have s : ∀ ω x, Same j (mix ω x) ω := fun _ _ _ l => if_pos l
  refine (E_inv (s := fun z => (mix z.1 z.2, mix z.2 z.1)) (fun z => Prod.ext (funext fun i => ?_) (funext fun i => ?_)) _).trans
    (Law.E_congr _ fun ω => ?_)
  iterate 2 simp only [mix]; split_ifs <;> rfl
  simp only [(s ω _).pt, h _ _ (s ω _)]
  rw [resample j, resample j fun x => F ω (rerun ask clear ω j x), ← Law.E_mul]
  refine Law.E_congr _ fun x => Eq.trans (Law.E_congr _ fun a => ?_) ((law (pt ask ω j) fun a => F ω (mix ω (Function.update x j a))).trans
    (congrArg _ (Law.E_congr _ fun a => congrArg _ (funext fun i => ?_))))
  · simp [mix]
  · simp only [mix, rerun]
    split_ifs with a b
    exacts [rfl, by rw [b, Function.update_self, Function.update_self], by rw [Function.update_of_ne b, Function.update_of_ne b]]
omit law in
theorem coupons {X : Type} [Fintype X] [Nonempty X] (w : X → Set ℕ) {ℓ : ℕ} (hw : ∀ x, ∀ p ∈ w x, p < ℓ) :
    (U X).E (fun x => (U (Fin N → X)).E fun τ => (sInf {n | w x ⊆ {p | ∃ k : Fin N, k.1 < n ∧ p ∈ w (τ k)} ∨ n = N} : ℕ)) ≤ ℓ := by
  let cv := fun (τ : Fin N → X) (n : ℕ) => {p | ∃ k : Fin N, k.1 < n ∧ p ∈ w (τ k)}
  have a : ∀ x τ, ((sInf {n | w x ⊆ cv τ n ∨ n = N} : ℕ) : ℝ) ≤ ∑ n : Fin N, ind (¬ w x ⊆ cv τ n) := fun x τ => by
    rw [sum_ind, Nat.cast_le]
    have le : sInf {n | w x ⊆ cv τ n ∨ n = N} ≤ N := Nat.sInf_le (.inr rfl)
    refine (Fintype.card_fin _).ge.trans (card_le_card_of_injOn (Fin.castLE le) (fun n _ => ?_) (Fin.castLE_injective le).injOn)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun c => Nat.notMem_of_lt_sInf n.2 (.inl c)⟩)
  have b : ∀ τ : Fin N → X, ∑ n : Fin N, ind (¬ w (τ n) ⊆ cv τ n) ≤ ℓ := fun τ => by
    rw [sum_ind, Nat.cast_le]
    have : ∀ n : Fin N, ∃ p, ¬ w (τ n) ⊆ cv τ n → p ∈ w (τ n) ∧ p ∉ cv τ n := fun n => by
      by_cases h : w (τ n) ⊆ cv τ n
      exacts [⟨0, (absurd h ·)⟩, (Set.not_subset.1 h).imp fun _ x _ => x]
    choose q hq using this
    refine (card_le_card_of_injOn q (fun n m => mem_coe.2 (mem_range.2 (hw _ _ (hq n (mem_filter.1 m).2).1))) fun n m n' m' e => ?_).trans_eq (card_range ℓ)
    have x := hq n (mem_filter.1 m).2
    have y := hq n' (mem_filter.1 m').2
    exact le_antisymm (not_lt.1 fun l => x.2 ⟨n', l, e ▸ y.1⟩) (not_lt.1 fun l => y.2 ⟨n, l, e ▸ x.1⟩)
  refine (Law.E_mono _ fun x => Law.E_mono _ (a x)).trans (le_trans (le_of_eq ?_) (Law.E_le (U (Fin N → X)) b))
  rw [Law.E_comm]
  simp only [Law.E_sum]
  refine sum_congr rfl fun n _ => (fresh n (fun τ x => ind (¬ w x ⊆ cv τ n)) fun τ τ' e => ?_).symm
  rw [show cv τ n = cv τ' n from Set.ext fun p => exists_congr fun k => and_congr_right fun l => by rw [e k l]]
/-- **The mean number of reruns read.** -/
theorem cost {ℓ : Pt → ℕ} {c : ℝ} (γ0 : ∀ p, 0 ≤ γ p) (hw : ∀ ω j, ∀ p ∈ want ω j, Z (pt ask ω j) (ω j) ∧ p < ℓ (pt ask ω j)) (hc : ∀ p, γ p * ℓ p ≤ c) :
    (U _).E (fun ω => (U (Fin N → Run Ans T)).E fun τ => ∑ j, (reads ask clear want ω τ j : ℝ)) ≤ T * c := by
  simp only [Law.E_sum]
  refine (sum_le_card_nsmul _ _ c fun j _ => ?_).trans_eq (by simp)
  refine le_trans (le_of_eq (Law.E_congr _ fun ω => ?_)) ((lift law j (fun ω y => (U (Fin N → Run Ans T)).E fun τ =>
    (sInf {n | want y j ⊆ cover ask clear want ω τ j n ∨ n = N} : ℕ)) fun _ _ e => by simp only [cover, e.rerun]).trans_le (Law.E_le _ fun ω =>
      (mul_le_mul_of_nonneg_left (coupons (fun x => want (rerun ask clear ω j x) j) fun x p m => (same_rerun ω j x).pt ▸ (hw _ _ p m).2) (γ0 _)).trans (hc _)))
  by_cases z : Z (pt ask ω j) (ω j)
  · rw [ind_pos z, one_mul]; rfl
  · rw [ind_neg z, zero_mul]
    exact (Law.E_congr _ fun τ => Nat.cast_eq_zero.2 (Nat.sInf_eq_zero.2 (.inl (.inl fun p m => absurd (hw _ _ p m).1 z)))).trans (Law.E_const _ _)
end ByteValidator.Core
