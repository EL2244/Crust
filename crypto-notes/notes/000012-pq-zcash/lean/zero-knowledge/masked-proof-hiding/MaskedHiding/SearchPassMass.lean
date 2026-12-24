import MaskedHiding.IdealAttempt
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {W Ω Msg Val Nn Sn St Wd J A V Z Rc τ : Type} [AddCommGroup A] [AddCommGroup V]
  [LinearOrder Nn] (I : Iop W Ω Msg Val Nn Sn St J A V) (K : Hsh Msg Val Nn St Wd J A V Z Rc)

theorem fed_len {C : Type} (P : List C → Msg) : ∀ cs, (fed P cs).length = cs.length
  | [] => rfl
  | _ :: cs => by simp [fed, fed_len P cs]

theorem search_pass {as l a} (h : I.search as l = some a) : I.pass (as.map Prod.snd) a.2 := by
  obtain ⟨ν, e, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (first_spec e).2

variable [Fintype J] [Fintype A]

theorem bad_mass {i : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (hM : Mass I K i δ) {w} (hw : I.R w) (P : Prover Ω Msg Val J A)
    (Inv : List Val → Prop) (i0 : Inv []) (i1 : ∀ cs, Inv cs → I.InP cs)
    (G : τ → List (Nn × Val) → St × Wd × Sn → τ × Option (Nn × Val))
    (hI : ∀ (t : τ) as x a, Inv (as.map Prod.snd) → (G t as x).2 = some a → I.go ((a :: as).map Prod.snd) →
      Inv ((a :: as).map Prod.snd))
    (h : ∀ cs, Inv cs → cs.length ≤ I.n →
      (I.P w).mask.map (fun ω => (I.P w).view ω cs) = P.mask.map fun ω => P.view ω cs)
    (Q : Finset (St × Wd × Sn)) (T : ℕ) (hQ : Sm (fun x => x.2.2) Q T) (t : τ) :
    ((Dl I K P).E fun u => acc (fun t as => G t as
        (pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) (P.view u.2 (as.map Prod.snd)) as))
      (fun as => I.go (as.map Prod.snd)) (fun as => if as.length = i ∧
        pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) (P.view u.2 (as.map Prod.snd)) as ∈ Q then 1 else 0)
      I.n t []) ≤ T * δ := by
  obtain ⟨wd, hab, hm⟩ := hM
  simp only [Dl, E_bind, E_map]
  refine E_le _ fun u => ?_
  have := mass_le P.mask (fun ω as => P.view ω (as.map Prod.snd)) (fun _ _ _ => rfl)
    (fun t ms as => G t as (pt I K u.1 (fun j => (u.2 j).1) (ish I u.2) ms as))
    (fun as => I.go (as.map Prod.snd)) (fun as => Inv (as.map Prod.snd)) (fun t b as a => hI t as _ a)
    (fun ms as => if as.length = i ∧ pt I K u.1 (fun j => (u.2 j).1) (ish I u.2) ms as ∈ Q then 1 else 0)
    i I.n (fun l as c => if_neg fun e => c e.1) (ε := T * δ) (by positivity) ?_ I.n t [] [] i0 (by simp) (by simp)
  · simpa [Prover.view, fed] using this
  intro as b hi hl hn
  have tr : ∀ Gf : List Msg → ℝ, (P.mask.E fun ω => Gf (P.view ω (as.map Prod.snd)))
      = (I.P w).mask.E fun ω => Gf ((I.P w).view ω (as.map Prod.snd)) := fun Gf => by
    have := congrArg (fun μ => μ.E Gf) (h _ hi (by simpa using hn)); simpa only [E_map] using this.symm
  rw [tr fun l => if l.tail = b then (if as.length = i ∧
      pt I K u.1 (fun j => (u.2 j).1) (ish I u.2) l as ∈ Q then 1 else 0) else 0,
    tr fun l => if l.tail = b then T * δ else 0]
  set cs := as.map Prod.snd
  have cl : cs.length = i := by simpa [cs] using hl
  calc _ ≤ (I.P w).mask.E fun ω => ∑ x ∈ Q.filter fun x => x.2.2 = I.num i,
        if fed ((I.P w).msg ω) cs = b ∧ wd ((I.P w).msg ω cs) = x.2.1 then 1 else 0 := by
        refine E_mono _ fun ω => ?_
        have nn : ∀ x ∈ Q.filter fun x => x.2.2 = I.num i, (0 : ℝ) ≤
            if fed ((I.P w).msg ω) cs = b ∧ wd ((I.P w).msg ω cs) = x.2.1 then 1 else 0 :=
          fun x _ => by split_ifs <;> norm_num
        split_ifs with c1 c2
        · refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_filter.mpr ⟨c2.2, by simp [pt, hl]⟩))
          rw [if_pos ⟨c1, (hab _ _ _ _ _ (by rw [fed_len, cl])).symm⟩]
        · exact sum_nonneg nn
        · exact sum_nonneg nn
    _ ≤ T * (δ * (I.P w).mask.Pr fun ω => fed ((I.P w).msg ω) cs = b) := by
        rw [E_sum]
        refine (sum_le_card_nsmul _ _ (δ * (I.P w).mask.Pr fun ω => fed ((I.P w).msg ω) cs = b)
          fun x _ => ?_).trans ?_
        · have := hm w cs b x.2.1 hw (i1 _ hi) cl
          unfold Pr at this ⊢; convert this
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg h0 (Pr_nonneg _ _))
          have := hQ (I.num i)
          exact_mod_cast (by convert this)
    _ = _ := by
        rw [← mul_assoc, Pr, ← E_mul]
        refine E_congr _ fun ω => ?_
        by_cases c : fed ((I.P w).msg ω) cs = b <;> simp [Prover.view, c]

variable [Finite Nn] [Finite Val] [Nonempty Val] [Finite Sn]
omit [Fintype J] [Fintype A] in
theorem bad_next {i : ℕ} {p : ℝ} (hp : ∀ cs y, cs.length = i → I.pass cs y)
    (hx : ∀ st, ((unif Val).Pr fun y => I.nxt y = st) ≤ p) {Δ : Type} (D : Law Δ)
    (G : (Sn → Nn → Val) → τ → List (Nn × Val) → St × Wd × Sn → τ × Option (Nn × Val))
    (hG : ∀ ρ t as x, as.length = i → (G ρ t as x).2 = I.search as (ρ x.2.2))
    (pp : Δ → List (Nn × Val) → St × Wd × Sn) (p1 : ∀ u a as, (pp u (a :: as)).1 = I.nxt a.2)
    (p2 : ∀ u as, (pp u as).2.2 = I.num as.length) (ok)
    (Q : Finset (St × Wd × Sn)) (T : ℕ) (hQ : Sm (fun x => x.2.2) Q T) (t : τ) :
    ((unif (Sn → Nn → Val)).E fun ρ => D.E fun u => acc (fun t as => G ρ t as (pp u as)) ok
      (fun as => if as.length = i + 1 ∧ pp u as ∈ Q then 1 else 0) I.n t []) ≤ T * p := by
  have p0 : 0 ≤ p := (Pr_nonneg _ _).trans (hx (I.nxt (Classical.arbitrary _)))
  let B : (Sn → Nn → Val) → ℝ := fun ρ => (first (I.cap i)).elim 0 fun ν =>
    ∑ x ∈ Q.filter fun x => x.2.2 = I.num (i + 1), if I.nxt (ρ (I.num i) ν) = x.1 then 1 else 0
  have nn : ∀ ρ : Sn → Nn → Val, ∀ ν, ∀ x ∈ Q.filter fun x => x.2.2 = I.num (i + 1),
      (0 : ℝ) ≤ if I.nxt (ρ (I.num i) ν) = x.1 then 1 else 0 := fun _ _ x _ => by split_ifs <;> norm_num
  have B0 : ∀ ρ, 0 ≤ B ρ := fun ρ => by
    simp only [B]; rcases first (I.cap i) with _ | ν
    · exact le_rfl
    · exact sum_nonneg (nn ρ ν)
  refine (E_mono _ (g := B) fun ρ => E_le _ fun u => acc_next _ ok (i := i) (B0 ρ)
    (fun as c => if_neg fun e => c e.1) (fun t as a hl e => ?_) _ _ _ (by simp) (by simpa using B0 ρ)).trans ?_
  · rw [hG ρ t as _ hl, p2, hl, Iop.search, hl] at e
    have : (fun ν => I.cap i ν ∧ I.pass (as.map Prod.snd) (ρ (I.num i) ν)) = I.cap i := by
      funext ν; simp [hp (as.map Prod.snd) _ (by simpa using hl)]
    rw [this] at e
    obtain ⟨ν, e', rfl⟩ := Option.map_eq_some_iff.mp e
    split_ifs with c
    · simp only [B]
      rw [show first (I.cap i) = some ν from e', Option.elim_some]
      refine le_trans (le_of_eq ?_) (single_le_sum (nn ρ ν) (mem_filter.mpr ⟨c.2, by rw [p2, c.1]⟩))
      simp [p1]
    · exact B0 ρ
  · simp only [B]; rcases first (I.cap i) with _ | ν
    · simp; positivity
    · simp only [Option.elim_some]
      rw [E_sum]
      refine (sum_le_card_nsmul _ _ p fun x _ => ?_).trans ?_
      · rw [E_upd (I.num i)]
        simp only [Function.update_self, E_const]
        rw [E_upd ν]
        simp only [Function.update_self, E_const]
        exact hx x.1
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ p0
        have := hQ (I.num (i + 1))
        exact_mod_cast (by convert this)
end MaskedHiding
