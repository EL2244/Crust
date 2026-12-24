import Vrf.Symmetric.AesSum.Proof.Tell
import Vrf.Math.Cosets.Share
/-! # Many users: values under independent permutations against uniform values, on fixed tables -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function
open scoped ENNReal
section Potential
variable {X U : Type} [Fintype X] [AddCommGroup X] [Fintype U]
/-- A bound on the chance of a clash in one of several forests with at most B pairs in all. -/
def risks (B : ℕ) (L : U → List ((X × X) × X)) : ℝ≥0∞ :=
  if (∀ u, Forest ((L u).map (·.1))) ∧ ∑ u, pairs ((L u).map (·.1)) ≤ B then
    if ∃ u, Clash (L u) then 1 else (B - ∑ u, pairs ((L u).map (·.1)) : ℕ) / Fintype.card X else 0
theorem risks_step [DecidableEq U] (xor : ∀ x : X, x + x = 0) (B : ℕ) (L : U → List ((X × X) × X)) (u : U) (e : X × X) :
    mean (unif X) (fun v => risks B (update L u ((e, v) :: L u))) ≤ risks B L := by
  let rest := ∑ w ∈ Finset.univ.erase u, pairs ((L w).map (·.1))
  have all (P : List ((X × X) × X) → Prop) (M) : (∀ w, P (update L u M w)) ↔ P M ∧ ∀ w ≠ u, P (L w) := forall_update_iff L fun _ => P
  have ex (P : List ((X × X) × X) → Prop) (M) : (∃ w, P (update L u M w)) ↔ P M ∨ ∃ w ≠ u, P (L w) := exists_update_iff L fun _ => P
  have sum (M) : ∑ w, pairs ((update L u M w).map (·.1)) = pairs (M.map (·.1)) + rest := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), update_self]
    exact congrArg _ (Finset.sum_congr rfl fun w hw => by rw [update_of_ne (Finset.ne_of_mem_erase hw)])
  have form (M) : risks B (update L u M) = if (∀ w ≠ u, Forest ((L w).map (·.1))) ∧ rest ≤ B then
      if ∃ w ≠ u, Clash (L w) then ind (Forest (M.map (·.1)) ∧ pairs (M.map (·.1)) ≤ B - rest) else risk (B - rest) M else 0 := by
    rw [risks, risk, sum]
    simp only [all fun M => Forest (M.map (·.1)), ex Clash]
    by_cases a : (∀ w ≠ u, Forest ((L w).map (·.1))) ∧ rest ≤ B
    swap; · rw [if_neg a, if_neg fun h => a ⟨h.1.2, by omega⟩]
    by_cases b : Forest (M.map (·.1)) ∧ pairs (M.map (·.1)) ≤ B - rest
    swap; · rw [if_pos a, if_neg b, ind_neg b, ite_self, if_neg fun h => b ⟨h.1.1, by omega⟩]
    rw [if_pos a, if_pos b, ind_pos b, if_pos ⟨⟨b.1, a.1⟩, by omega⟩, add_comm, Nat.sub_add_eq]
    by_cases c : ∃ w ≠ u, Clash (L w)
    · rw [if_pos c, if_pos (.inr c)]
    · simp only [c, or_false, if_false]
  conv_rhs => rw [← update_eq_self u L]
  simp only [form]
  split_ifs
  · exact mean_le _ fun v _ => ind_mono fun h => ⟨h.1.2, le_trans (Nat.le_add_left ..) h.2⟩
  · exact risk_step xor _ _ _
  · exact (mean_const _ _).le
theorem mean_at [DecidableEq U] {Y : Type} [Fintype Y] [Nonempty Y] (u : U) (F : Y → ℝ≥0∞) :
    mean (unif (U → Y)) (fun y => F (y u)) = mean (unif Y) F := by
  have := Math.Cosets.mean_unif_prod_pi fun w (y : Y) => if w = u then F y else 1
  simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, Finset.prod_eq_single u (fun w _ h => by simp only [h, if_false, mean_const]) (by simp)]
  simp only [if_true]
theorem share_prod {a : U → ℝ} (h : ∀ u, 0 ≤ a u) : ENNReal.ofReal (1 - ∑ u, a u) ≤ ∏ u, ENNReal.ofReal (1 - a u) := by
  induction (Finset.univ : Finset U) using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.prod_insert hu]
    have := Finset.sum_nonneg (s := s) fun u _ => h u
    rcases le_total (a u) 1 with l | l
    · refine le_trans ?_ (mul_le_mul_right ih _)
      rw [← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [h u])
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
end Potential

namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x} {α : Type} {m : ℕ}
/-- The same setting, where an input names its owner. -/
@[reducible] def owned (C : Setting) (m : ℕ) : Setting := { C with In := Fin m × C.In }
/-- The requests to the owner u. -/
def part (u : Fin m) (l : (C.owned m).Seen) : C.Seen := l.filterMap fun r => if r.1.1 = u then some (r.1.2, r.2) else none
theorem mem_part {u : Fin m} {l : (C.owned m).Seen} {r} : r ∈ part u l ↔ ((u, r.1), r.2) ∈ l := by
  simp only [part, List.mem_filterMap]
  refine ⟨fun ⟨a, h, e⟩ => ?_, fun h => ⟨_, h, if_pos rfl⟩⟩
  split at e
  · next k => cases e; cases k; exact h
  · cases e
theorem part_cons (r) (l : (C.owned m).Seen) (u) : part u (r :: l) = if r.1.1 = u then (r.1.2, r.2) :: part u l else part u l := by
  by_cases h : r.1.1 = u <;> simp [part, h]
theorem sum_part (l : (C.owned m).Seen) : ∑ u, (part u l).length = l.length := by
  induction l with
  | nil => simp [part]
  | cons r l ih =>
    rw [Finset.sum_congr rfl (g := fun u => (part u l).length + if r.1.1 = u then 1 else 0) fun u _ => by
      rw [part_cons]; split <;> rfl]
    simp [Finset.sum_add_distrib, ih]
theorem nodup_part {l : (C.owned m).Seen} (nd : (l.map (·.1)).Nodup) (u) : ((part u l).map (·.1)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons r l ih =>
    obtain ⟨h, nd⟩ := List.nodup_cons.1 nd
    rw [part_cons]
    split
    · next k =>
      refine List.nodup_cons.2 ⟨fun hm => h ?_, ih nd⟩
      obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
      exact List.mem_map.2 ⟨_, mem_part.1 ha, Prod.ext k.symm e⟩
    · exact ih nd
def sumsAll (G : (x : C.Call) → C.Ans x) (pk : Fin m → C.PK) (l : (C.owned m).Seen) (u : Fin m) := sums G (pk u) (part u l)
theorem sumsAll_cons (pk : Fin m → C.PK) (u x v) (l : (C.owned m).Seen) : sumsAll G pk (((u, x), v) :: l) =
    update (sumsAll G pk l) u ((C.edge G (pk u) x, v) :: sumsAll G pk l u) := funext fun w => by
  by_cases h : w = u
  · subst h; rw [update_self, sumsAll, part_cons, if_pos rfl]; rfl
  · rw [update_of_ne h, sumsAll, part_cons, if_neg (Ne.symm h)]; rfl
theorem sum_sums (pk : Fin m → C.PK) (l : (C.owned m).Seen) : ∑ u, (sumsAll G pk l u).length = l.length + m := by
  simp [sumsAll, sums, Finset.sum_add_distrib, sum_part]
/-- The real answers. -/
def givesAll (G : (x : C.Call) → C.Ans x) (pk : Fin m → C.PK) (f : Fin m → C.X → C.X) :
    (c : (C.owned m).values.Ask) → (C.owned m).values.Reply c
  | .output e => some (C.val G (f e.1) (pk e.1) e.2)
  | .act a => a.elim
  | .peek p => p.elim
def GoodAll (G : (x : C.Call) → C.Ans x) (t n : ℕ) (pk : Fin m → C.PK) (l : (C.owned m).Seen) : Prop := l.length ≤ n ∧ ∀ u,
  Forest ((sumsAll G pk l u).map (·.1)) ∧ (∀ a, size ((sumsAll G pk l u).map (·.1)) a ≤ 2 * t) ∧ ¬ Clash (sumsAll G pk l u)
def SolvesAll (G : (x : C.Call) → C.Ans x) (pk : Fin m → C.PK) (l : (C.owned m).Seen) (π : Fin m → Equiv.Perm C.X) : Prop :=
  ∀ u, Solves (sumsAll G pk l u) (π u) ∧ π u (C.root G (pk u).1) = (pk u).2.1

theorem forests_likely {t n : ℕ} (hN : 2 * t * (2 * (n + m + 1)) < Fintype.card C.X) {pk : Fin (m + 1) → C.PK} {l}
    (g : GoodAll G t n pk l) : C.share t (n + m) * (Fintype.card C.X : ℝ≥0∞)⁻¹ ^ (l.length + 2 * (m + 1)) ≤
      mean (unif (Fin (m + 1) → Equiv.Perm C.X)) fun π => ind (SolvesAll G pk l π) := by
  have N0 : 0 < C.N := by exact_mod_cast Fintype.card_pos
  have tot := sum_sums (G := G) pk l
  have le (u) : (sumsAll G pk l u).length ≤ n + m + 1 :=
    (Finset.single_le_sum (f := fun u => (sumsAll G pk l u).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans
      (by have := g.1; omega)
  let c : ℝ := t * (2 * (n + m + 1 : ℕ) / C.N) ^ 2 / (1 - 2 * t * (2 * (n + m + 1 : ℕ)) / C.N)
  have d0 : 0 < 1 - 2 * t * (2 * (n + m + 1 : ℕ)) / C.N := sub_pos.2 ((div_lt_one N0).2 (by exact_mod_cast hN))
  have c0 : 0 ≤ c := by positivity
  have e (π : Fin (m + 1) → Equiv.Perm C.X) : ind (SolvesAll G pk l π) =
      ∏ u, ind (Solves (sumsAll G pk l u) (π u) ∧ π u (C.root G (pk u).1) = (pk u).2.1) := by
    by_cases s : SolvesAll G pk l π
    · rw [ind_pos s, Finset.prod_eq_one fun u _ => ind_pos (s u)]
    · obtain ⟨u, hu⟩ := not_forall.1 s
      rw [ind_neg s, Finset.prod_eq_zero (Finset.mem_univ u) (ind_neg hu)]
  simp only [e]
  rw [Math.Cosets.mean_unif_prod_pi fun u (π : Equiv.Perm C.X) => ind (Solves (sumsAll G pk l u) π ∧ π (C.root G (pk u).1) = (pk u).2.1)]
  refine le_trans ?_ (Finset.prod_le_prod' fun u _ => le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (show 1 - (sumsAll G pk l u).length * c ≤ _ from ?_)) _)
    (forest_likely C.xor (g.2 u).1 (g.2 u).2.1 (g.2 u).2.2 le_rfl (by have := le u; exact lt_of_le_of_lt (by gcongr) hN) _ _))
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, tot]
    refine mul_le_mul' (le_trans (ENNReal.ofReal_le_ofReal ?_) (share_prod fun u => by positivity)) (le_of_eq (by simp; congr 1; omega))
    rw [← Finset.sum_mul, ← Nat.cast_sum, tot]
    have : ((l.length + (m + 1) : ℕ) : ℝ) ≤ (n + m + 1 : ℕ) := by exact_mod_cast (by have := g.1; omega)
    exact sub_le_sub_left ((mul_le_mul_of_nonneg_right this c0).trans (le_of_eq (by simp only [c]; ring))) _
  · have : ((sumsAll G pk l u).length : ℝ) ≤ (n + m + 1 : ℕ) := by exact_mod_cast le u
    refine sub_le_sub_left (le_trans ?_ (le_of_eq (show (t * (sumsAll G pk l u).length * (2 * (n + m + 1 : ℕ) / C.N) ^ 2 /
      (1 - 2 * t * (2 * (n + m + 1 : ℕ)) / C.N) : ℝ) = _ by simp only [c]; ring))) _
    gcongr
theorem goodAll_le {t n : ℕ} (hN : 2 * t * (2 * (n + m + 1)) < Fintype.card C.X) (pk : Fin (m + 1) → C.PK) (φ : α → ℝ≥0∞)
    (p : Prog (C.owned (m + 1)).values.Ask (C.owned (m + 1)).values.Reply α) (l) :
    C.share t (n + m) * (Fintype.card C.X : ℝ≥0∞)⁻¹ ^ (l.length + 2 * (m + 1)) *
        mean (lawWith memo p l) (fun u => ind (GoodAll G t n pk u.2) * φ u.1) ≤
      mean (unif (Fin (m + 1) → Equiv.Perm C.X)) fun π => ind (SolvesAll G pk l π) *
        mean (fixed (givesAll G pk fun u => π u) p) φ := by
  induction p generalizing l with
  | ret a =>
    simp only [lawWith, fixed, mean_pure, mean_mul_const, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    by_cases g : GoodAll G t n pk l
    · rw [ind_pos g, mul_one]; exact forests_likely hN g
    · rw [ind_neg g, mul_zero]; exact zero_le
  | draw d k ih =>
    simp only [lawWith, fixed, mean_bind, ← mean_mul]
    rw [mean_comm]
    exact mean_mono _ fun b _ => by simpa only [mean_mul] using ih b l
  | ask c k ih =>
    rcases c with x | a | p
    swap; · exact a.elim
    swap; · exact p.elim
    rw [lawWith, mean_bind, memo]
    cases h : look l x with
    | some v =>
      refine le_trans (le_of_eq (congrArg _ (mean_pure _ _))) ((ih (some v) l).trans (mean_mono _ fun π _ => ?_))
      by_cases s : SolvesAll G pk l π
      · have : C.val G (π x.1) (pk x.1) x.2 = v := (s x.1).1 (_, v)
          (List.mem_append_left _ (List.mem_map_of_mem (mem_part.2 (look_some h) : (x.2, v) ∈ _)))
        rw [← this]; rfl
      · rw [ind_neg s, zero_mul, zero_mul]
    | none =>
      refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum (s := Finset.univ) fun v _ => ih (some v) ((x, v) :: l)).trans ?_)
      · rw [Option.elim_none, mean_map, mean_unif, ENNReal.div_eq_inv_mul, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by
          rw [mul_assoc (C.share t _), ← pow_succ, List.length_cons, add_right_comm]
      · rw [← mean_sum]
        refine mean_mono _ fun π _ => ?_
        rw [Finset.sum_eq_single (C.val G (π x.1) (pk x.1) x.2) (fun v _ ne => by
          rw [ind_neg fun s => ne ((s x.1).1 (C.edge G (pk x.1) x.2, v) (by rw [sumsAll_cons, update_self]; exact .head _)).symm,
            zero_mul]) (by simp)]
        refine mul_le_mul_left (ind_mono fun s u => ⟨fun r hr => (s u).1 r ?_, (s u).2⟩) _
        rw [sumsAll_cons]
        by_cases e : u = x.1
        · subst e; rw [update_self]; exact .tail _ hr
        · rwa [update_of_ne e]
/-- From the seeds s: the good part of the ideal game lies below the game on permutations. -/
theorem goodAll_key {t n : ℕ} (hN : 2 * t * (2 * (n + m + 1)) < Fintype.card C.X) (s : Fin (m + 1) → C.Seed) (φ : α → ℝ≥0∞)
    (p : (Fin (m + 1) → C.PK) → Prog (C.owned (m + 1)).values.Ask (C.owned (m + 1)).values.Reply α) :
    C.share t (n + m) * mean (unif (Fin (m + 1) → C.X × C.X)) (fun y => mean (lawWith memo (p fun u => (s u, y u)) [])
        fun r => ind (GoodAll G t n (fun u => (s u, y u)) r.2) * φ r.1) ≤
      mean (unif (Fin (m + 1) → Equiv.Perm C.X)) fun π => mean (fixed (givesAll G (fun u => (s u, C.keyOf G (s u) (π u))) fun u => π u)
        (p fun u => (s u, C.keyOf G (s u) (π u)))) φ := by
  rw [mean_split _ (fun (π : Fin (m + 1) → Equiv.Perm C.X) u => C.keyOf G (s u) (π u)) fun π y =>
    mean (fixed (givesAll G (fun u => (s u, y u)) fun u => π u) (p fun u => (s u, y u))) φ,
    mean_unif, ENNReal.div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => le_trans (le_of_eq ?_) ((goodAll_le (G := G) hN (fun u => (s u, y u)) φ (p _) []).trans
    (mean_mono _ fun π _ => mul_le_mul_left (ind_mono fun e => funext fun u => Prod.ext (e u).2 ?_) _))
  · rw [← mul_assoc]; simp [← ENNReal.inv_pow, ← sq, ← pow_mul]
  · have := (e u).1 _ (List.mem_append_right _ List.mem_cons_self)
    exact add_left_cancel (a := (y u).1) ((e u).2 ▸ this)
theorem clashAll_le {B : ℕ} (hB : m ≤ B) (s : Fin m → C.Seed)
    (p : (Fin m → C.PK) → Prog (C.owned m).values.Ask (C.owned m).values.Reply α) :
    mean (unif (Fin m → C.X × C.X)) (fun y => mean (lawWith memo (p fun u => (s u, y u)) [])
      fun r => risks B (sumsAll G (fun u => (s u, y u)) r.2)) ≤ B / Fintype.card C.X := by
  refine (mean_mono _ fun y _ => mean_lawWith_le_potential (Ψ := fun l => risks B (sumsAll G (fun u => (s u, y u)) l))
    (fun c l => ?_) _ []).trans ?_
  · rcases c with x | a | p
    swap; · exact a.elim
    swap; · exact p.elim
    rw [memo]
    cases look l x with
    | some v => exact (mean_pure _ _).le
    | none => exact (mean_map _ _ _).le.trans ((mean_congr _ fun v _ => congrArg _ (sumsAll_cons ..)).le.trans (risks_step C.xor ..))
  · let L (u) (y : C.X × C.X) := [((C.root G (s u), C.root G (s u) + C.one), y.1 + y.2)]
    have sz (a : C.X) : size [] a = 1 := by
      have : Finset.univ.filter (Joined ([] : List (C.X × C.X)) a) = {a} := by
        ext b; simpa [Joined] using ⟨fun h => ((h (· = a)).1 rfl), fun e _ => e ▸ Iff.rfl⟩
      rw [size, this]; rfl
    have one (u) : mean (unif (C.X × C.X)) (fun y => ind (Clash (L u y))) ≤ (1 : ℕ) / Fintype.card C.X := by
      refine le_trans (mean_mono _ fun y _ => ?_) (clash_le (G := G) 1 (s u) fun _ => .ret ())
      refine le_trans ?_ (mean_pure _ _).ge
      by_cases c : Clash (L u y)
      · rw [ind_pos c, risk, if_pos ⟨⟨fun j => C.step (by simpa using j (· = C.root G (s u)) (by simp)), trivial⟩, by
          simp [sums, pairs, sz]⟩, if_pos (by exact c)]
      · rw [ind_neg c]; exact zero_le
    refine (mean_mono (g' := fun y => ∑ u, ind (Clash (L u (y u))) + (B - m : ℕ) / Fintype.card C.X) _ fun y _ => ?_).trans ?_
    · rw [risks]
      split_ifs with a b
      · exact ((ind_pos (b.imp fun u h => ⟨Finset.mem_univ u, h⟩)).ge.trans (ind_exists_mem_le _ _)).trans le_self_add
      · simp [sumsAll, sums, part, pairs, sz]
      · exact zero_le
    · rw [mean_add_const, mean_sum]
      have each (u) : mean (unif (Fin m → C.X × C.X)) (fun y => ind (Clash (L u (y u)))) ≤ (1 : ℕ) / Fintype.card C.X := by
        rw [mean_at u fun y => ind (Clash (L u y))]; exact one u
      refine (add_le_add_left (Finset.sum_le_sum fun u _ => each u) _).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one_div, ← ENNReal.add_div,
        ← Nat.cast_add, Nat.add_sub_cancel' hB]
end Setting
end Vrf.Symmetric.AesSum
