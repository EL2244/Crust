import Vrf.Vole.Aes.Proof.Model
import Vrf.Vole.Aes.Statement.Bounds
/-! # Lemma B, and the bound 6M·N -/
noncomputable section
namespace Vrf.Vole.Aes.Form
open Classical Finset Function
variable {A Com : Type} [AddCommGroup A] [Fintype A] {F : Form A} {w : Tab A Com} {Γ : List Bool → Com}

omit [Fintype A] in
theorem same_of_fits {h π u v} (a : F.Fits w Γ h π u) (b : F.Fits w Γ h π v) : F.Same w h π u v := by
  induction h generalizing π u v with
  | zero => exact b.trans a.symm
  | succ h ih => exact fun c => ih (a c) (b c)
theorem fit_le_cls {h π u} (a : F.Fits w Γ h π u) : F.fit w Γ h π ≤ F.cls w h π u :=
  card_le_card fun v hv => by simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact same_of_fits a hv
theorem exists_fits {h π} (e : F.fit w Γ h π ≠ 0) : ∃ u, F.Fits w Γ h π u := by
  obtain ⟨u, hu⟩ := card_ne_zero.1 e; exact ⟨u, (mem_filter.1 hu).2⟩
theorem fit_le {n h π} (c : F.Cap w n h) (e : π.length + h = F.D) (ne : π ≠ []) : F.fit w Γ h π ≤ n := by
  by_cases z : F.fit w Γ h π = 0
  · omega
  · obtain ⟨u, hu⟩ := exists_fits z; exact (fit_le_cls hu).trans (c π ⟨e, ne⟩ u)
omit [Fintype A] in
/-- A node's argument is fixed by those of its children. -/
theorem eq_of_step {π u v} (h : ∀ b, F.step w b π u = F.step w b π v) : u = v := by
  apply F.sides
  have a := h true; have b := h false
  simp only [step, add_left_inj] at a b
  have := congrArg₂ (· - ·) a b
  simpa using this
theorem cap_up {h} (c : F.Cap w 1 h) (k : ℕ) : F.Cap w 1 (h + k) := by
  induction k with
  | zero => exact c
  | succ k ih =>
    intro π a u
    refine card_le_one.2 fun v hv v' hv' => eq_of_step (F := F) (w := w) (π := π) fun b => ?_
    refine card_le_one.1 (ih (b :: π) ⟨by have := a.1; simp; omega, by simp⟩ (F.step w b π u)) _ ?_ _ ?_
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2 b⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv').2 b⟩
theorem opens_le_prod {f : ℕ → ℕ} {h π} (c : ∀ i < h, F.Cap w (f i) i) (e : π.length + h = F.D) :
    F.opens w Γ h π ≤ 2 ^ h * ∏ i ∈ range h, f i := by
  induction h generalizing π with
  | zero => simp [opens]
  | succ h ih =>
    have : ∀ b, F.opens w Γ h (b :: π) * F.fit w Γ h ((!b) :: π) ≤ (2 ^ h * ∏ i ∈ range h, f i) * f h := fun b =>
      Nat.mul_le_mul (ih (fun i hi => c i (by omega)) (by simp; omega)) (fit_le (c h (by omega)) (by simp; omega) (by simp))
    have a := this true; have b := this false
    rw [opens, Fintype.sum_bool, prod_range_succ, pow_succ]; nlinarith
/-- In a wide tree every list of commitments has at most 6M·N openings. -/
theorem opens_le_wide {M} (c : F.Wide w M) (d : 3 ≤ F.D) : F.opens w Γ F.D [] ≤ 6 * M * 2 ^ F.D := by
  let f : ℕ → ℕ := fun | 0 => M | 1 => 3 | 2 => 2 | _ => 1
  have p : ∀ k, ∏ i ∈ range (3 + k), f i = 6 * M := fun k => by
    induction k with
    | zero => simp [prod_range_succ, f]; ring
    | succ k ih => rw [← add_assoc, prod_range_succ, ih, add_comm 3 k]; simp [f]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le d
  refine (opens_le_prod (f := f) (fun i _ => ?_) (by simp)).trans (by rw [hk, p, mul_comm])
  match i with
  | 0 => exact c.1
  | 1 => exact c.2.1
  | 2 => exact c.2.2.1
  | i + 3 => exact (add_comm 3 i ▸ cap_up c.2.2.2 i : F.Cap w 1 (i + 3))

variable (F w) in
/-- The sum of m over the leaves of a seed. -/
def msum (h : ℕ) (π : List Bool) (u : A) : ℕ := ∑ ρ ∈ paths h, #{v | w.C v = w.C (F.arg w π u ρ)}
variable (F w) in
/-- The number of twigs of a seed that have a twin. -/
def tws (h : ℕ) (π : List Bool) (u : A) : ℕ := ∑ ρ ∈ paths h, if 2 ≤ F.cls w 1 (ρ ++ π) (F.arg w π u ρ) then 1 else 0
theorem msum_succ (h π u) : F.msum w (h + 1) π u = ∑ b, F.msum w h (b :: π) (F.step w b π u) := by
  simp only [msum, sum_paths, arg_append]
theorem tws_succ (h π u) : F.tws w (h + 1) π u = ∑ b, F.tws w h (b :: π) (F.step w b π u) := by
  simp only [tws, sum_paths, arg_append, List.append_assoc, List.singleton_append]
theorem opens_twig {π u} (a : F.Fits w Γ 1 π u) : F.opens w Γ 1 π ≤ F.msum w 1 π u := by
  have x := fit_le_cls (a true); have y := fit_le_cls (a false)
  have e : ∀ b, F.msum w 0 (b :: π) (F.step w b π u) = F.cls w 0 (b :: π) (F.step w b π u) := fun b => by
    simp only [msum, paths, sum_singleton, arg, cls, Same]; congr!
  rw [opens, msum_succ]
  simp only [opens, Fintype.sum_bool, e, one_mul, Bool.not_true, Bool.not_false]
  exact (add_comm _ _).le.trans (add_le_add x y)
theorem opens_le_msum {M h π u} (c0 : F.Cap w M 0) (c1 : F.Cap w 2 1) (c2 : F.Cap w 1 2) (e : π.length + (h + 2) = F.D)
    (a : F.Fits w Γ (h + 2) π u) : F.opens w Γ (h + 2) π ≤ F.msum w (h + 2) π u + 2 * M * F.tws w (h + 1) π u := by
  induction h generalizing π u with
  | zero =>
    have k : ∀ b, F.opens w Γ 1 (b :: π) * F.fit w Γ 1 ((!b) :: π) ≤
        F.msum w 1 (b :: π) (F.step w b π u) + 2 * M * F.tws w 0 ((!b) :: π) (F.step w (!b) π u) := fun b => by
      have o1 := opens_twig (a b)
      have o2 := opens_le_prod (Γ := Γ) (f := fun _ => M) (h := 1) (π := b :: π)
        (fun i hi => match i, hi with | 0, _ => c0) (by simp; omega)
      have f1 := fit_le_cls (a (!b))
      have f2 := fit_le (Γ := Γ) (π := (!b) :: π) c1 (by simp; omega) (by simp)
      have e : F.tws w 0 ((!b) :: π) (F.step w (!b) π u) = if 2 ≤ F.cls w 1 ((!b) :: π) (F.step w (!b) π u) then 1 else 0 :=
        sum_singleton _ _
      simp only [prod_const, card_range, pow_one] at o2
      rw [e]
      by_cases c : 2 ≤ F.cls w 1 ((!b) :: π) (F.step w (!b) π u)
      · rw [if_pos c]; nlinarith
      · rw [if_neg c]; nlinarith [not_le.1 c]
    have x := k true; have y := k false
    rw [opens, msum_succ, tws_succ]
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at x y ⊢; nlinarith
  | succ h ih =>
    have k : ∀ b, F.opens w Γ (h + 2) (b :: π) * F.fit w Γ (h + 2) ((!b) :: π) ≤ _ := fun b =>
      (Nat.mul_le_mul (ih (by simp; omega) (a b)) (fit_le (add_comm 2 h ▸ cap_up c2 h) (by simp; omega) (by simp)))
    have x := k true; have y := k false
    rw [opens, msum_succ, tws_succ]
    simp only [Fintype.sum_bool] at x y ⊢; nlinarith
theorem tws_le {h π u} (a : F.OneTwin w (h + 1) π u) : F.tws w h π u ≤ 1 := by
  rw [tws, ← card_filter]
  exact card_le_one.2 fun ρ x ρ' y => a ρ (mem_filter.1 x).1 ρ' (mem_filter.1 y).1 (mem_filter.1 x).2 (mem_filter.1 y).2
theorem msum_le {x h π u} (a : F.NoThree w h π u) (b : F.FewMore w x h π u) : F.msum w h π u ≤ 2 ^ h + 2 * x := by
  set c := fun ρ => w.C (F.arg w π u ρ) with hc
  have e1 : F.msum w h π u = ∑ γ ∈ (paths h).image c, #{ρ ∈ paths h | c ρ = γ} * #{v | w.C v = γ} := by
    simpa [msum] using sum_comp (s := paths h) (fun γ => #{v | w.C v = γ}) c
  have e2 : ∑ γ ∈ (paths h).image c, #{ρ ∈ paths h | c ρ = γ} = 2 ^ h := by
    rw [← card_paths, card_eq_sum_card_image c]
  have e3 : ∑ γ ∈ (paths h).image c, #{v | w.C v = γ} = #{v | ∃ ρ ∈ paths h, w.C v = c ρ} := by
    rw [← card_biUnion fun _ _ _ _ n => disjoint_filter.2 fun _ _ p q => n (p.symm.trans q)]
    congr 1; ext v; simp [eq_comm]
  have e4 : ∑ γ ∈ (paths h).image c, (#{ρ ∈ paths h | c ρ = γ} * #{v | w.C v = γ} + 2) ≤
      ∑ γ ∈ (paths h).image c, (#{ρ ∈ paths h | c ρ = γ} + 2 * #{v | w.C v = γ}) := sum_le_sum fun γ hγ => by
    obtain ⟨ρ, _, rfl⟩ := mem_image.1 hγ
    have m1 : 1 ≤ #{v | w.C v = c ρ} := card_pos.2 ⟨F.arg w π u ρ, by simp [hc]⟩
    have m2 : #{ρ' ∈ paths h | c ρ' = c ρ} ≤ 2 := by
      by_contra n
      obtain ⟨r1, r2, r3, h1, h2, h3, n1, n2, n3⟩ := two_lt_card_iff.1 (not_le.1 n)
      simp only [mem_filter] at h1 h2 h3
      have := a r1 h1.1 r2 h2.1 r3 h3.1 (h1.2.trans h2.2.symm) (h1.2.trans h3.2.symm)
      tauto
    nlinarith
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, e2, e3, ← e1, sum_const, smul_eq_mul] at e4
  have : #{v | ∃ ρ ∈ paths h, w.C v = c ρ} < #((paths h).image c) + x := b
  omega

variable {M x l : ℕ} (o : F.Ordinary w M x l) (l2 : 2 ≤ l)
include o l2
theorem opens_fits {h π u} (t : F.At (h + 2) π) (a : F.Fits w Γ (h + 2) π u) :
    F.opens w Γ (h + 2) π ≤ 2 ^ (h + 2 - l) * (2 ^ l + 2 * x + 2 * M) := by
  induction h generalizing π u with
  | zero =>
    obtain ⟨p1, p2, p3⟩ := o.2.2.2 2 le_rfl l2 π t u
    have := opens_le_msum o.1 o.2.1 o.2.2.1 t.1 a
    have := tws_le p1; have := msum_le p2 p3
    have : 2 ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right two_pos l2
    rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [zero_add] at *; nlinarith
  | succ h ih =>
    by_cases c : h + 1 + 2 ≤ l
    · obtain ⟨p1, p2, p3⟩ := o.2.2.2 _ (by omega) c π t u
      have := opens_le_msum o.1 o.2.1 o.2.2.1 t.1 a
      have := tws_le p1; have := msum_le p2 p3
      have : 2 ^ (h + 1 + 2) ≤ 2 ^ l := Nat.pow_le_pow_right two_pos c
      rw [Nat.sub_eq_zero_of_le c]; nlinarith
    · have := t.1
      have k : ∀ b, F.opens w Γ (h + 2) (b :: π) * F.fit w Γ (h + 2) ((!b) :: π) ≤ _ := fun b =>
        (Nat.mul_le_mul (ih ⟨by simp; omega, by simp⟩ (a b)) (fit_le (add_comm 2 h ▸ cap_up o.2.2.1 h) (by simp; omega) (by simp)))
      have x := k true; have y := k false
      rw [opens, Fintype.sum_bool, show h + 1 + 2 - l = h + 2 - l + 1 by omega, pow_succ]; nlinarith
theorem opens_any (mx : M ≤ x) {h π} (e : π.length + (h + 2) = F.D) :
    F.opens w Γ (h + 2) π ≤ 2 * 2 ^ (h + 1 - l) * (2 ^ l + 2 * x + 2 * M) := by
  induction h generalizing π with
  | zero =>
    have := opens_le_prod (Γ := Γ) (f := fun | 0 => M | _ => 2) (h := 2) (π := π)
      (fun i hi => match i, hi with | 0, _ => o.1 | 1, _ => o.2.1) e
    rw [Nat.sub_eq_zero_of_le (by omega)]
    simp only [prod_range_succ, range_zero, prod_empty, zero_add] at this ⊢
    have := Nat.zero_le (2 ^ l); omega
  | succ h ih =>
    have f : ∀ b, F.fit w Γ (h + 2) (b :: π) ≤ 1 := fun b => fit_le (add_comm 2 h ▸ cap_up o.2.2.1 h) (by simp; omega) (by simp)
    have i : ∀ b, F.opens w Γ (h + 2) (b :: π) ≤ 2 * 2 ^ (h + 2 - l) * (2 ^ l + 2 * x + 2 * M) := fun b =>
      (ih (by simp; omega)).trans (by gcongr <;> omega)
    have g : ∀ b, F.fit w Γ (h + 2) (b :: π) ≠ 0 → F.opens w Γ (h + 2) (b :: π) ≤ _ := fun b n =>
      (exists_fits n).elim fun u hu => opens_fits o l2 ⟨by simp; omega, by simp⟩ hu
    rw [opens, Fintype.sum_bool]
    simp only [Bool.not_true, Bool.not_false, show h + 1 + 1 = h + 2 from rfl]
    have f1 := f true; have f0 := f false; have i1 := i true; have i0 := i false
    by_cases z1 : F.fit w Γ (h + 2) (true :: π) = 0
    · rw [z1]; nlinarith
    by_cases z0 : F.fit w Γ (h + 2) (false :: π) = 0
    · rw [z0]; nlinarith
    have := g true z1; have := g false z0; nlinarith
/-- Lemma B. -/
theorem opens_le_usual (mx : M ≤ x) (d : l < F.D) : F.opens w Γ F.D [] ≤ usual M x l F.D := by
  obtain ⟨h, e⟩ : ∃ h, F.D = h + 2 := ⟨F.D - 2, by omega⟩
  have := opens_any (Γ := Γ) o l2 mx (h := h) (π := []) (by simp [e])
  rw [usual, e, show h + 2 - l = h + 1 - l + 1 by omega, pow_succ, mul_comm _ 2]; exact this
end Vrf.Vole.Aes.Form
