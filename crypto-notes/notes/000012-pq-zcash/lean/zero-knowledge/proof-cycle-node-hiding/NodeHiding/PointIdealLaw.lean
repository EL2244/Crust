import NodeHiding.NodeProgram
import NodeHiding.PotentialChainRule
import NodeHiding.EqExtensionFacts
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law
section
variable {F : Type} [Field F]
theorem ext_cg {e : ℕ} {y y' : ℕ → F} (h : ∀ i < e, y i = y' i) (A : ℕ → F) : ext e y A = ext e y' A := by
  funext p
  refine sum_congr rfl fun j _ => congrArg (· * _) (prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)])
theorem hS_cg {e : ℕ} {y y' : ℕ → F} (h : ∀ i < e, y i = y' i) (n m A B) : hS n m A B y e = hS n m A B y' e := by
  simp only [hS, lin, ext_cg h]

variable (G : List (F × F) → F) (n : ℕ) (w M : ℕ → F)
theorem foldP_hi (π c) (e : ℕ) : ∀ i, e ≤ i → (foldP G n w M π c e).1 i = 0 := by
  induction e with
  | zero => intro i _; rfl
  | succ e ih => intro i hi; simp only [foldP]; rw [Function.update_of_ne (by omega), ih i (by omega)]

theorem foldP_inj (π π' c) (e : ℕ) (h : ∀ i < e, (foldP G n w M π c e).1 i = (foldP G n w M π' c e).1 i) :
    foldP G n w M π c e = foldP G n w M π' c e ∧ ∀ i < e, π i = π' i := by
  induction e with
  | zero => exact ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | succ e ih =>
    obtain ⟨a, b⟩ := ih fun i hi => by
      have := h i (by omega)
      simp only [foldP] at this
      rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at this
    have c' := h e (by omega)
    simp only [foldP, Function.update_self, a] at c'
    have d := add_left_cancel c'
    refine ⟨by simp only [foldP, a, d], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
    · exact b i l
    · exact d

variable [CharP F 2]
theorem foldP_c (π) (e : ℕ) (he : e ≤ n) :
    let s := foldP G n w M π (∑ p ∈ range (2 ^ n), w p * M p) e
    s.2.2 = St n 1 (fun _ => w) (fun _ => M) s.1 e := by
  induction e with
  | zero => simp [foldP, St_zero]
  | succ e ih =>
    have a := ih (by omega)
    simp only at a
    simp only [foldP]
    generalize foldP G n w M π (∑ p ∈ range (2 ^ n), w p * M p) e = s at a ⊢
    rw [← hS_y, Function.update_self, hS_cg (y := Function.update s.1 e _) (y' := s.1) (fun i hi => Function.update_of_ne hi.ne _ _), a,
      ← hS_01 _ _ _ _ _ (by omega : e < n), quad (hS_deg ..), quad (hS_deg ..), quad (hS_deg ..)]
    generalize hS n 1 (fun _ => w) (fun _ => M) s.1 e = h
    generalize G _ + π e = t
    linear_combination (t * (h.coeff 0 + h.coeff 2)) * two0 (F := F)

theorem ext_origin (e : ℕ) : ext e 0 M 0 = M 0 := by
  induction e with
  | zero => exact ext_zero ..
  | succ e ih => rw [ext_succ]; simpa using ih
end

namespace Reg
variable {K F Id Rt Pf Dt Z : Type} [Field K] [Field F] {e : ℕ} (R : Reg K F Id Rt Pf Dt Z e)
theorem val_lift {i j : Id} (h : R.n j ≤ R.n i) (w : ℕ → F) :
    R.val (R.n i) (R.lift (R.n j) (R.n i) w) = R.val (R.n j) w := by
  simp only [val, lift, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨q, ⟨l, e⟩, u⟩ := R.pos_ok i j h p (mem_range.mp hp)
  rw [sum_eq_single_of_mem q (mem_range.mpr l) fun x hx n => by
    rw [if_neg fun c => n (u x ⟨mem_range.mp hx, c⟩), zero_mul], if_pos e, tab, tab, e]

theorem forall₂_right {α β : Type} {r : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ r l l') :
    ∀ b ∈ l', ∃ a ∈ l, r a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, m, q⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ m, q⟩

theorem forall₂_imp {α β : Type} {r r' : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ r l l')
    (g : ∀ a ∈ l, ∀ b, r a b → r' a b) : List.Forall₂ r' l l' := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (g _ List.mem_cons_self _ h) (ih fun a m => g a (List.mem_cons_of_mem _ m))

variable {R} {st : Id × Rt} {inp : Inp Id Rt F Pf Dt}
theorem Valid.true (v : R.Valid st inp) : ∀ cl ∈ inp.1.flatMap (R.claims (R.n st.1)), R.val (R.n st.1) cl.1 = cl.2 := by
  intro cl h
  obtain ⟨o, ho, h⟩ := List.mem_flatMap.mp h
  obtain ⟨S, hS, m, c⟩ := forall₂_right v.2.1 o ho
  have l := (R.slot_le _ S hS _ m).2
  simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine (R.val_lift l _).trans ?_
    simp only [c.2, val, ext, mul_zero, add_zero]
  · exact R.val_lift l _
  · exact R.val_lift l _

theorem Valid.kidsRun (v : R.Valid st inp) : R.KidsRun st inp :=
  forall₂_imp v.2.1 fun S hS o c => ⟨c.1, (R.slot_le _ S hS _ c.1).1, c.2.1⟩

theorem Valid.final [CharP F 2] (v : R.Valid st inp) (d : Pads K F e) : R.Final st inp d := by
  simp only [Final, fold, foldG]
  generalize R.G _ _ _ _ _ = G
  have t := v.true
  generalize inp.1.flatMap (R.claims (R.n st.1)) = cl at t
  have : ∑ i ∈ range cl.length, G [] ^ i * (cl.getD i 0).2 = ∑ p ∈ range (2 ^ R.n st.1),
      (∑ i ∈ range cl.length, G [] ^ i * (cl.getD i 0).1 p) * R.tab (R.n st.1) p := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← t (cl.getD i 0) (by rw [List.getD_eq_getElem _ _ (mem_range.mp hi)]; exact List.getElem_mem _), val, mul_sum]
    simp only [mul_assoc]
  rw [this, foldP_c G _ (fun p => ∑ i ∈ range cl.length, G [] ^ i * (cl.getD i 0).1 p) _ _ _ le_rfl, St_end,
    sum_range_one]

variable (R st inp) [Finite K] [Finite F] [Finite Z]
theorem fold_dv : DV ((unif (Pads K F e)).map fun d (i : Fin (R.n st.1)) => (R.fold st inp d).2.1 i)
    (unif _) (Nat.card Z / (Nat.card K : ℝ) ^ e) := by
  let g := fun κ k (π : Fin (R.n st.1) → F) d (i : Fin (R.n st.1)) =>
    (R.foldG st inp (R.G st inp κ k d) (nat π)).2.1 i
  have gi : ∀ κ k d, Function.Injective fun π => g κ k π d := fun κ k d π π' h => funext fun i => by
    have := (foldP_inj _ _ _ _ (nat π) (nat π') _ _ fun i hi => congrFun h ⟨i, hi⟩).2 i i.2
    simpa [nat] using this
  have r : (unif (Fin 54 → F)).map (fun π (i : Fin (R.n st.1)) => nat π i) = unif _ :=
    map_unif_surj _ (fun a b => funext fun i => by simp only [nat, Pi.add_apply]; split_ifs <;> simp)
      fun π => ⟨fun i => nat π i, funext fun i => by simp [nat, i.2.trans_le (R.n_le _)]⟩
  have b := leaf_hiding_chi2 (hankel_univ (F := K) (a := 4) (e := e)) (unif (Fin e → K)) R.H'
    (m := (Nat.card (Fin e → K) : ℝ)⁻¹) fun s => by simp
  rw [E_map] at b
  have a := (DV.bindR (unif (Fin (4 + e - 1) → K)) fun κ _ => DV.bindR (unif (Fin (R.n st.1) → F)) fun π _ =>
    DV.bindR (unif (Fin 4 → K)) fun k _ =>
      (DV.of_chi2 (leaf_ac (unif (Fin e → K)) R.H' (hankel κ) (R.H'' st.1 (nat π) + k))).map (g κ k π)).mono
    (le_trans (E_congr _ fun κ => (E_congr _ fun π => E_unif_add (R.H'' st.1 (nat π))
      fun v => chi2 (leafLaw (unif _) R.H' (hankel κ) v) (meanLaw _ _)).trans (E_const _ _)).le b)
  convert a using 1
  · refine ext_E fun f => ?_
    rw [← r]
    simp only [E_map, E_bind, E_unif_prod, leafLaw]
    rw [E_comm]; rfl
  · refine ext_E fun f => ?_
    simp only [E_bind, E_map]
    have e' : ∀ κ k d, ((unif (Fin (R.n st.1) → F)).E fun π => f (g κ k π d)) = (unif _).E f :=
      fun κ k d => E_unif_inj (gi κ k d) f
    simp only [E_comm (unif (Fin (R.n st.1) → F)) (unif (Fin 4 → K)),
      E_comm (unif (Fin (R.n st.1) → F)) (meanLaw (unif (Fin e → K)) R.H'), e', E_const]
  · simp [Nat.card_pi, div_eq_mul_inv]

omit [Finite K] [Finite F] [Finite Z] in
theorem fold_nat (d : Pads K F e) :
    nat (fun i : Fin (R.n st.1) => (R.fold st inp d).2.1 i) = (R.fold st inp d).2.1 := funext fun i => by
  simp only [nat]
  split_ifs with h
  · rfl
  · exact (foldP_hi _ _ _ _ _ _ _ i (by omega)).symm

/-- ideal law of the point -/
def L₁ (st : Id × Rt) : Law (ℕ → F) := if R.slots st.1 = [] then ret 0 else (unif (Fin (R.n st.1) → F)).map nat

theorem pt_dv : DV ((unif (Pads K F e)).map (R.pt st inp)) (R.L₁ st) (Nat.card Z / (Nat.card K : ℝ) ^ e) := by
  unfold pt L₁
  split_ifs with h
  · rw [show ((unif (Pads K F e)).map fun _ => (0 : ℕ → F)) = ret 0 from bind_const _ _]
    exact (DV.refl _).mono (by positivity)
  · have := (R.fold_dv st inp).map nat
    simpa only [Reproofs.map_map, fold_nat] using this
end Reg

variable {K F Id Rt Pf Dt Z As W Ω Msg C J : Type} [Field K] [Field F] [CharP F 2] {a e : ℕ}
theorem table_sat {R : Reg K F Id Rt Pf Dt Z e} {P : Prog K F Id Rt Pf Dt As W e} {Sat} (hS : PremS R P)
    (hC : PremC R P Sat) {st inp} (v : R.Valid st inp) (d) : Sat st.1 (R.pub st inp d) (P.table st inp d) :=
  hC st inp d v.1 fun s => hS st inp d s v.1 (fun o m => (Reg.forall₂_right v.2.1 o m).elim fun _ h => h.2.2) (by
    cases P.kind st.1 s
    exacts [v.kidsRun, trivial, v.final d, v.2.2])

theorem Node.ok [Finite K] [Finite F] [Finite Z] [Fintype J] [Finite Ω] [Nonempty Ω]
    (N : Node K F Id Rt Pf Dt Z As W Ω Msg C J a e) (h : N.Prem) : ∃ L₂, N.two.Ok N.R.L₁ L₂
      (Nat.card Z / (Nat.card K : ℝ) ^ e) (Nat.card J * (Nat.card Z / (Nat.card K : ℝ) ^ e)) := by
  have : ∀ i, ∃ D : _ → Law (PRec Msg C J K Z a e), N.R.hides i → ∀ x w, (N.I i).R x w →
      DV ((unif (Dr Ω J K a e)).map (prec (N.I i) (N.h i) x w)) (D x)
        (Nat.card J * (Nat.card Z / (Nat.card K : ℝ) ^ e)) := fun i => by
    by_cases c : N.R.hides i
    · exact (prec_law _ _ (h.hid i c)).imp fun D a _ => a
    · exact ⟨fun _ => ret (0, fun t => (N.h i).H t 0 0, ([], []), fun _ => none), fun a => absurd a c⟩
  choose D hD using this
  refine ⟨fun st p => (D st.1 (N.R.hdr st.1 st.2 (N.R.acc st.1 p))).map fun r => (N.R.acc st.1 p, r),
    fun st i _ => (N.R.pt_dv st i).kl, fun st i d v => DV.kl ?_⟩
  have := (hD st.1 v.1 _ _ (table_sat h.S h.C v d)).map fun r => (N.R.acc st.1 (N.R.pt st i d), r)
  rw [Reproofs.map_map] at this
  exact this
end NodeHiding
