import Runs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
/- Theorem 2. -/
open Finset Module
namespace Masks

variable {K : Type} [Field K] {F A : Type} [AddCommGroup F] [Module K F] [AddCommGroup A] [Module K A]
  {Ctx Var : Type} {N : ℕ}

/-- A subspace of `K^Var` is determined by at most as many coordinates as its dimension. -/
theorem exists_coords [Fintype Var] (Φ : Submodule K (Var → K)) :
    ∃ B : Finset Var, #B ≤ finrank K Φ ∧ ∀ φ ∈ Φ, (∀ v ∈ B, φ v = 0) → φ = 0 := by
  classical
  induction h : finrank K Φ using Nat.strong_induction_on generalizing Φ with
  | _ n ih =>
    by_cases h0 : ∀ φ ∈ Φ, φ = 0
    · exact ⟨∅, by simp, fun φ hφ _ => h0 φ hφ⟩
    push Not at h0
    obtain ⟨φ, hφ, ne⟩ := h0
    obtain ⟨v, hv⟩ := Function.ne_iff.mp ne
    have lt : Φ ⊓ LinearMap.ker (LinearMap.proj v) < Φ :=
      lt_of_le_of_ne inf_le_left fun e => hv (by rw [← e] at hφ; exact hφ.2)
    have lt' := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨B, b1, b2⟩ := ih _ (h ▸ lt') _ rfl
    refine ⟨insert v B, le_trans (card_insert_le _ _) (by omega), fun ψ hψ z => ?_⟩
    exact b2 ψ ⟨hψ, z v (mem_insert_self _ _)⟩ fun u hu => z u (mem_insert_of_mem hu)

namespace Scheme
variable (S : Scheme K F A Ctx Var N)

/-- The functional `β` of `i`'s answer carries only masks that `C` holds. -/
def Bare (C : Finset (Fin N)) (m : Ctx) (i : Fin N) (β : Dual K A) : Prop :=
  ∀ w, (∀ v, ¬ Disjoint (S.holders v) C → w v = 0) → β (S.onMasks m i w) = 0

/-- An opening of the combination `ψ` by `C`, `i` and `j` that needs no cancellation. -/
def Leak (t : ℕ) (C : Finset (Fin N)) (m : Ctx) (i j : Fin N) : Prop :=
  ∃ (ψ : Dual K F) (β : Fin N → Dual K A), ψ ≠ 0 ∧ S.Bare C m i (β i) ∧ S.Bare C m j (β j) ∧
    ∀ f : Fin t → F, ψ (eval f (0 : K)) = ∑ k ∈ C, β k (S.onShare m k (eval f (S.x k))) +
      β i (S.onShare m i (eval f (S.x i))) + β j (S.onShare m j (eval f (S.x j)))

theorem bound_of_no_leak [Fintype Var] [FiniteDimensional K F] [FiniteDimensional K A] {c e g : ℕ}
    (hN : N = c + 2 + e) (hg : ∀ v, #(S.holders v) ≤ g) (op : S.Open (c + 2)) (m : Ctx)
    (C : Finset (Fin N)) (hC : #C = c) (j : Fin N) (hj : j ∉ C)
    (h : ∀ i ∉ insert j C, ¬ S.Leak (c + 2) C m i j) :
    finrank K F * (e + 1) ≤ (g - 1) * finrank K A := by
  classical
  let T : Dual K A →ₗ[K] (Var → K) := LinearMap.pi fun v =>
    if Disjoint (S.holders v) C then Dual.eval K A (S.onMasks m j (Pi.single v 1)) else 0
  obtain ⟨B, b1, b2⟩ := exists_coords (LinearMap.range T)
  have b3 : #B ≤ finrank K A := b1.trans (T.finrank_range_le.trans Subspace.dual_finrank_eq.le)
  have off : ∀ k v, k ∉ S.holders v → S.onMasks m k (Pi.single v 1) = 0 := fun k v hk =>
    S.own m k _ fun u hu => Pi.single_eq_of_ne (by rintro rfl; exact hk hu) _
  have each : ∀ i ∈ (insert j C)ᶜ, finrank K F ≤ #(B.filter fun v => i ∈ (S.holders v).erase j ∧ j ∈ S.holders v) := by
    intro i hi
    have hi' := mem_compl.mp hi
    have ij : i ≠ j := fun e => hi' (e ▸ mem_insert_self _ _)
    obtain ⟨α, hα⟩ := op m (insert i (insert j C)) (by rw [card_insert_of_notMem hi', card_insert_of_notMem hj, hC])
    simp only [sum_insert hi', sum_insert hj, answer] at hα
    have cancel : ∀ w, (∀ v, ¬ Disjoint (S.holders v) C → w v = 0) →
        α i (S.onMasks m i w) + α j (S.onMasks m j w) = 0 := by
      intro w hw
      have := hα 0 fun _ => w
      rw [sum_eq_zero fun k hk => by
        rw [S.own m k w fun v hv => hw v (not_disjoint_iff.mpr ⟨k, hv, hk⟩)]; simp [eval]] at this
      simpa [eval] using this
    set Bi := B.filter fun v => i ∈ (S.holders v).erase j ∧ j ∈ S.holders v
    let R : Dual K F →ₗ[K] (Bi → K) := LinearMap.funLeft K K Subtype.val ∘ₗ T ∘ₗ (α j).dualMap
    have inj : Function.Injective R := by
      rw [injective_iff_map_eq_zero]
      intro ψ hψ
      by_contra ne
      have z : T ((α j).dualMap ψ) = 0 := by
        refine b2 _ ⟨_, rfl⟩ fun v hv => ?_
        by_cases hb : v ∈ Bi
        · exact congrFun hψ ⟨v, hb⟩
        by_cases hd : Disjoint (S.holders v) C
        · simp only [T, LinearMap.pi_apply, hd, ite_true, Dual.eval_apply, LinearMap.dualMap_apply]
          by_cases h1 : j ∈ S.holders v
          · have h2 : i ∉ S.holders v := fun h2 => hb (mem_filter.mpr ⟨hv, mem_erase.mpr ⟨ij, h2⟩, h1⟩)
            have := cancel (Pi.single v 1) fun u hu => Pi.single_eq_of_ne (by rintro rfl; exact hu hd) _
            rw [off i v h2, map_zero, zero_add] at this
            rw [this, map_zero]
          · simp [off j v h1]
        · simp [T, hd]
      have bj : S.Bare C m j (ψ ∘ₗ α j) := by
        intro w hw
        rw [pi_eq_sum_univ' w, map_sum, map_sum]
        refine sum_eq_zero fun v _ => ?_
        by_cases hd : Disjoint (S.holders v) C
        · have := congrFun z v
          simp only [T, LinearMap.pi_apply, hd, ite_true, Dual.eval_apply, LinearMap.dualMap_apply] at this
          simp [this]
        · simp [hw v hd]
      refine h i hi' ⟨ψ, fun k => ψ ∘ₗ α k, ne, fun w hw => ?_, bj, fun f => ?_⟩
      · have := congrArg ψ (cancel w hw)
        have b := bj w hw
        rw [LinearMap.comp_apply] at b ⊢
        rwa [map_add, b, add_zero, map_zero] at this
      · rw [← hα f 0]; simp [map_sum]; ring
    have := LinearMap.finrank_le_finrank_of_injective inj
    rwa [Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have card : #(insert j C)ᶜ = e + 1 := by rw [card_compl, card_insert_of_notMem hj]; simp; omega
  calc finrank K F * (e + 1) = ∑ _i ∈ (insert j C)ᶜ, finrank K F := by rw [sum_const, card, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ (insert j C)ᶜ, ∑ v ∈ B, if i ∈ (S.holders v).erase j ∧ j ∈ S.holders v then 1 else 0 :=
        sum_le_sum fun i hi => (each i hi).trans (card_filter _ _).le
    _ ≤ ∑ _v ∈ B, (g - 1) := by
        rw [sum_comm]
        refine sum_le_sum fun v _ => ?_
        rw [← card_filter]
        by_cases h1 : j ∈ S.holders v
        · refine (card_le_card fun i hi => (mem_filter.mp hi).2.1).trans ?_
          rw [card_erase_of_mem h1]; exact Nat.sub_le_sub_right (hg v) 1
        · simp [h1]
    _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ b3

/-- Corrupt the members of `L`, then ask `i` about `m` and `j` about `m'`. -/
def attack (L : List (Fin N)) (m : Ctx) (i : Fin N) (m' : Ctx) (j : Fin N) : Adversary K F A Ctx Var N :=
  L.foldr (fun c k => .corrupt c fun _ => k) (.ask m i fun _ => .ask m' j fun _ => .stop)

variable {t : ℕ}

theorem run_attack (f : Fin t → F) (w L m i m' j) : S.run f w (attack L m i m' j) =
    L.map (fun c => .corrupt c (S.state f w c)) ++ [.ask m i (S.answer f w m i), .ask m' j (S.answer f w m' j)] := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [attack, List.foldr_cons, run, List.map_cons, List.cons_append] at ih ⊢; rw [ih]

theorem corrupted_attack (f : Fin t → F) (w) (C : Finset (Fin N)) (m i m' j) :
    corrupted (S.run f w (attack C.toList m i m' j)) = C := by
  ext k; simp [corrupted, run_attack]

theorem mem_asked_attack (f : Fin t → F) (w L m i m' j n k) :
    k ∈ asked (S.run f w (attack L m i m' j)) n ↔ (n = m ∧ k = i) ∨ (n = m' ∧ k = j) := by
  simp only [asked, run_attack, mem_filter, mem_univ, true_and, List.mem_append, List.mem_map, reduceCtorEq,
    and_false, exists_false, false_or, List.mem_cons, Event.ask.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨y, h | h⟩; exacts [.inl ⟨h.1, h.2.1⟩, .inr ⟨h.1, h.2.1⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [⟨_, .inl ⟨rfl, rfl, rfl⟩⟩, ⟨_, .inr ⟨rfl, rfl, rfl⟩⟩]

/-- A run that looks like the zero run has zero shares on `C`, and zero under each bare functional. -/
theorem of_run_eq (f : Fin t → F) (w) (C : Finset (Fin N)) (m i m' j)
    (h : S.run f w (attack C.toList m i m' j) = S.run (0 : Fin t → F) 0 (attack C.toList m i m' j)) :
    (∀ k ∈ C, eval f (S.x k) = 0) ∧ (∀ β, S.Bare C m i β → β (S.onShare m i (eval f (S.x i))) = 0) ∧
      ∀ β, S.Bare C m' j β → β (S.onShare m' j (eval f (S.x j))) = 0 := by
  simp only [run_attack] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  have st : ∀ k ∈ C, S.state f w k = S.state (0 : Fin t → F) 0 k := fun k hk => by
    simpa using List.map_inj_left.mp h1 k (mem_toList.mpr hk)
  have hw : ∀ n v, ¬ Disjoint (S.holders v) C → w n v = 0 := fun n v hv => by
    obtain ⟨k, k1, k2⟩ := not_disjoint_iff.mp hv
    simpa [state, k1] using congrFun (congrFun (congrArg Prod.snd (st k k2)) n) v
  have bare : ∀ n k β, S.answer f w n k = S.answer (0 : Fin t → F) 0 n k → S.Bare C n k β →
      β (S.onShare n k (eval f (S.x k))) = 0 := fun n k β e b => by
    have := congrArg β e
    simpa [answer, b _ (hw n), show ∀ y : K, eval (0 : Fin t → F) y = 0 by simp [eval]] using this
  simp only [List.cons.injEq, Event.ask.injEq, true_and, and_true] at h2
  exact ⟨fun k hk => by simpa [state, eval] using congrArg Prod.fst (st k hk),
    fun β => bare _ _ β h2.1, fun β => bare _ _ β h2.2⟩

theorem exists_pair {c e : ℕ} (hN : N = c + 2 + e) : ∃ (C : Finset (Fin N)) (j : Fin N), #C = c ∧ j ∉ C := by
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := c) (by simp; omega)
  obtain ⟨j, hj⟩ : Cᶜ.Nonempty := by rw [← card_pos, card_compl]; simp; omega
  exact ⟨C, j, hC, mem_compl.mp hj⟩

theorem nonempty_of_card_eq {α β : Type} [Finite α] (a : α) (h : Nat.card α = Nat.card β) : Nonempty β := by
  have : Nonempty α := ⟨a⟩
  exact (Nat.card_pos_iff.mp (h ▸ Nat.card_pos)).1

variable [Finite K] [Finite Ctx] [Fintype Var] [FiniteDimensional K F] [FiniteDimensional K A] {c e g : ℕ}

/-- Theorem 2(a), for threshold `c + 2`. -/
theorem lower_bound_only [Nonempty Ctx] (hN : N = c + 2 + e) (hg : ∀ v, #(S.holders v) ≤ g)
    (op : S.Open (c + 2)) (only : S.Only (c + 2) c) :
    finrank K F * (e + 1) ≤ (g - 1) * finrank K A := by
  obtain ⟨m⟩ := ‹Nonempty Ctx›
  obtain ⟨C, j, hC, hj⟩ := exists_pair hN
  refine S.bound_of_no_leak hN hg op m C hC j hj fun i hi ⟨ψ, β, ne, _, bj, op⟩ => ?_
  obtain ⟨hij, hiC⟩ := not_or.mp (mt mem_insert.mpr hi)
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp ne
  obtain ⟨p, p1, p2, p3⟩ := exists_poly (t := c + 2) S.x_inj S.x_ne (insert i C)
    (by rw [card_insert_of_notMem hiC]; omega) 1 0
  obtain ⟨q, q1, q2, q3⟩ := exists_poly (t := c + 2) S.x_inj S.x_ne (insert j C)
    (by rw [card_insert_of_notMem hj]; omega) 0 (Pi.single j 1)
  have qC : ∀ k ∈ C, q.eval (S.x k) = 0 := fun k hk => by
    rw [q3 k (mem_insert_of_mem hk), Pi.single_eq_of_ne (by rintro rfl; exact hj hk)]
  obtain ⟨w, hw⟩ := nonempty_of_card_eq ⟨0, rfl⟩ (only (attack C.toList m i m j) _ 0 (fun d => q.coeff d • a)
    (by rw [corrupted_attack, hC])
    ⟨m, by
      rw [corrupted_attack]
      refine le_trans ?_ (card_le_card (s := insert i (insert j C)) fun k hk => ?_)
      · rw [card_insert_of_notMem hi, card_insert_of_notMem hj, hC]
      · simpa [mem_asked_attack, or_assoc] using hk⟩
    (by rw [eval_coeff q q1, q2]; simp [eval])
    (fun k hk => by rw [corrupted_attack] at hk; rw [eval_coeff q q1, qC k hk]; simp [eval]))
  have z := (S.of_run_eq _ w C m i m j hw).2.2 _ bj
  rw [eval_coeff q q1, q3 j (mem_insert_self _ _), Pi.single_eq_same, one_smul] at z
  have := op fun d => p.coeff d • a
  simp only [eval_coeff p p1, p2, map_smul, z, p3 i (mem_insert_self _ _)] at this
  rw [sum_eq_zero fun k hk => by rw [p3 k (mem_insert_of_mem hk)]; simp] at this
  exact ha (by simpa using this)

/-- Theorem 2(b), for threshold `c + 2`. It needs only two contexts with the same coefficients. -/
theorem lower_bound_hide (hN : N = c + 2 + e) (hg : ∀ v, #(S.holders v) ≤ g) (m m' : Ctx) (mm : m ≠ m')
    (same : S.onShare m = S.onShare m' ∧ S.onMasks m = S.onMasks m')
    (op : S.Open (c + 2)) (hide : S.Hide (c + 2) c) :
    finrank K F * (e + 1) ≤ (g - 1) * finrank K A := by
  have : Finite F := Module.finite_of_finite K
  obtain ⟨C, j, hC, hj⟩ := exists_pair hN
  refine S.bound_of_no_leak hN hg op m C hC j hj fun i hi ⟨ψ, β, ne, bi, bj, op⟩ => ?_
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp ne
  obtain ⟨⟨f, w⟩, h0, hw⟩ := nonempty_of_card_eq ⟨(0, 0), by simp [eval], rfl⟩
    (hide (attack C.toList m i m' j) (S.run (0 : Fin (c + 2) → F) 0 (attack C.toList m i m' j)) 0 a
      (by rw [corrupted_attack, hC]) (by
        rintro ⟨n, hn⟩
        rw [corrupted_attack] at hn
        have : ∃ k, asked (S.run (0 : Fin (c + 2) → F) 0 (attack C.toList m i m' j)) n ⊆ {k} := by
          by_cases e : n = m
          · exact ⟨i, fun k hk => by simpa [mem_asked_attack, e, mm] using hk⟩
          · exact ⟨j, fun k hk => by
              have := (S.mem_asked_attack _ _ _ _ _ _ _ _ _).mp hk
              simp only [e, false_and, false_or] at this
              exact mem_singleton.mpr this.2⟩
        obtain ⟨k, hk⟩ := this
        have a1 := card_le_card hk
        have a2 := hn.trans (card_union_le _ _)
        rw [card_singleton] at a1
        omega))
  obtain ⟨z1, z2, z3⟩ := S.of_run_eq f w C m i m' j hw
  have z3 := z3 (β j) (by unfold Bare at bj ⊢; rwa [← same.2])
  rw [← same.1] at z3
  have := op f
  rw [z2 _ bi, z3, sum_eq_zero fun k hk => by simp [z1 k hk]] at this
  exact ha (by simpa [show eval f (0 : K) = a from h0] using this)
end Scheme

end Masks
#print axioms Masks.Scheme.lower_bound_only
#print axioms Masks.Scheme.lower_bound_hide
