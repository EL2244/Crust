import GenericNodeText.ClaimWeights
import RecursiveVerifier.ClosedPads
/-! The weights of the claims on the region's matrix, and its share of the fold. -/
set_option linter.deprecated false
namespace GenericNodeText
open CompiledCircuits TowerField Finset RecursiveVerifier RecursiveVerifier.NodeText
open TowerProofs (mle trunc eqT)
open TowerProofs.HiddenFolds (ek ptE)
attribute [local irreducible] Wp
/-- a product of tables on consecutive bits, 0 above them -/
noncomputable def tn : List (ℕ × (ℕ → FF)) → ℕ → FF
  | [], i => if i = 0 then 1 else 0
  | x :: l, i => x.2 (i % 2 ^ x.1) * tn l (i / 2 ^ x.1)
theorem mle_tn : ∀ (c : List ℕ) (f : List (ℕ → FF)) r, f.length = c.length → c.sum ≤ r.length → mle (r.take c.sum) (tn (c.zip f)) = (List.zipWith mle (cuts c r) f).prod
  | [], _, _, _, _ => rfl
  | n :: c, a :: f, r, e, l => by
    rw [List.sum_cons] at l ⊢
    exact (two _ (n := n) (by simp; omega) a (tn (c.zip f))).trans (by rw [List.take_take, min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left, mle_tn c f _ (Nat.succ.inj e) (by simp; omega)]; rfl)
theorem tn_eq : ∀ (c : List ℕ) (p : List FF), c.sum ≤ p.length → tn (c.zip ((cuts c p).map eqT)) = eqT (p.take c.sum)
  | [], _, _ => rfl
  | n :: c, p, l => funext fun i => by
    rw [List.sum_cons] at l ⊢; have := eqT_cut (p.take (n + c.sum)) (k := n) (by simp; omega) (Nat.mod_lt i (Nat.two_pow_pos n)) (i / 2 ^ n)
    rw [Nat.mod_add_div, List.take_take, min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left, ← tn_eq c _ (by simp; omega)] at this; exact this.symm
theorem map_cuts {α β} (h : α → β) : ∀ c r, (cuts c r).map (List.map h) = cuts c (r.map h)
  | [], _ => rfl
  | _ :: c, _ => by rw [cuts, cuts, List.map_cons, map_cuts h c, List.map_take, List.map_drop]
theorem lagW_eq (z) {i} (l : i < 64) : lagW z i = ∏ j ∈ (range 64).erase i, (z + ptE j) := by
  have d := om_der TowerProofs.HiddenFolds.cantor 6 (by omega) i (by omega)
  rw [if_pos (by omega), ← prod_erase_mul _ _ (mem_range.2 (show i < 2 ^ 6 from l)), if_pos rfl, mul_one, prod_congr rfl (g := fun j => ptE j + ptE i) fun j m => by rw [if_neg (ne_of_mem_erase m), add_comm]; rfl] at d
  rw [lagW, prod_mul_distrib, prod_inv_distrib, show ∏ j ∈ (range 64).erase i, (ptE j + ptE i) = 1 from d, inv_one, mul_one]
variable (ρ : Env)
noncomputable def Lw.W : Lw → ℕ → FF | .pt p => eqT (vs ρ p) | .tab t => fn ρ t | .lag z => lagW (ev ρ z)
noncomputable def Cr.W (d : Dm) (x : Cr) : ℕ → FF := tn (d.cut.zip (x.f.map (·.W ρ)))
variable {ρ} {B : ℕ → Cu → Prop}
theorem wp_lagS (d e : ℕ → E) (n) : ∀ j s p, ev ρ s = ∑ i ∈ range (j + 1), ev ρ (e i) * ∏ k ∈ (range (j + 1)).erase i, ev ρ (d k) → (n ≠ 0 → ev ρ p = ∏ k ∈ range (j + 1), ev ρ (d k)) →
    Wp ρ B (lagS d e n j s p) fun y => ev ρ y = ∑ i ∈ range (j + n + 1), ev ρ (e i) * ∏ k ∈ (range (j + n + 1)).erase i, ev ρ (d k) := by
  induction n with
  | zero => exact fun _ _ _ h _ => .pure h
  | succ n ih =>
    intro j s p h q; unfold lagS
    wp wp_dot0 _ with t, a
    wp Wp.ite (Φ := fun u => n ≠ 0 → ev ρ u = ∏ k ∈ range (j + 1 + 1), ev ρ (d k)) (fun z => .pure (absurd z)) fun _ => (wp_mul ..).mono fun u b _ => by rw [b, q n.succ_ne_zero, ← prod_range_succ (fun k => ev ρ (d k))] with u, b
    rw [Nat.add_comm n, ← Nat.add_assoc]
    refine ih (j + 1) t u ?_ b
    rw [a, dv_cons, dv_cons, dv_nil, add_zero, h, q n.succ_ne_zero, sum_range_succ _ (j + 1), sum_mul, range_add_one (n := j + 1), erase_insert notMem_range_self, mul_comm]
    exact congrArg (· + _) (sum_congr rfl fun i m => by rw [erase_insert_of_ne (mem_range.1 m).ne', prod_insert (mt mem_of_mem_erase notMem_range_self)]; ring)
theorem wp_fac {e r : List E} (h : e.length = 2 ^ r.length → fn ρ e = trunc (2 ^ r.length) (eqT (vs ρ r))) : ∀ x, Wp ρ B (fac e r x) fun a => (vs ρ a).prod = mle (vs ρ r) (x.W ρ)
  | .pt _ => wp_part (e := []) (n := 0) (absurd rfl)
  | .tab t => (wp_need _).bind fun _ l => (wp_part fun _ => by rw [List.take_length]; exact h (of_decide_eq_true l)).mono fun a u => by rw [u, pw_nil]; exact mle_cg fun i m => if_pos (by simpa using m)
  | .lag z => (wp_need _).bind fun _ l => (wp_lagS _ _ 63 0 _ _ (by simp) fun _ => by simp).bind fun a u => .pure (by
    replace l := of_decide_eq_true l; rw [l.2] at h
    rw [vs_cons, vs_nil, List.prod_singleton, u, TowerProofs.mle_eq, TowerProofs.ip, len_vs, l.2]
    exact sum_congr rfl fun i m => congrArg₂ _ ((congrFun (h l.1) i).trans (if_pos (mem_range.1 m))) ((prod_congr rfl fun j n => by
      rw [NodeText.ev_add, ev_k, v_cs, om_eq ((mem_range.1 (mem_of_mem_erase n)).trans (by decide))]).trans (lagW_eq _ (mem_range.1 m)).symm))
theorem wp_wr {e} {d : Dm} {r : List E} (l : d.cut.sum ≤ r.length) (h : ∀ i < 6, let p := (cuts d.cut r).getD i []; (e.getD i []).length = 2 ^ p.length → fn ρ (e.getD i []) = trunc (2 ^ p.length) (eqT (vs ρ p))) (x) :
    Wp ρ B (wr e (cuts d.cut r) x) fun u => ev ρ u = mle ((vs ρ r).take d.cut.sum) (x.W ρ d) := (wp_need _).bind fun _ n => (wp_mr 6 fun i m => wp_fac (h i m) _).bind fun a ⟨a1, a2⟩ => (wp_prod _).mono fun u v => by
  obtain ⟨_ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | _⟩⟩⟩⟩⟩⟩, y⟩ := x <;> cases of_decide_eq_true n
  obtain _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ := a <;> cases a1
  rw [Cr.W, mle_tn _ _ _ rfl (by simpa using l), v, vs, vs, ← map_cuts]
  simp only [List.flatten_cons, List.map_append, List.prod_append, ← vs.eq_1]
  rw [show (vs ρ b0).prod = _ from a2 [] 0 (by omega), show (vs ρ b1).prod = _ from a2 [] 1 (by omega), show (vs ρ b2).prod = _ from a2 [] 2 (by omega), show (vs ρ b3).prod = _ from a2 [] 3 (by omega),
    show (vs ρ b4).prod = _ from a2 [] 4 (by omega), show (vs ρ b5).prod = _ from a2 [] 5 (by omega)]; rfl
theorem flat2 {α β γ} {Q : β → γ → Prop} {f : α → List β} {a u} (h : List.Forall₂ (fun x y => List.Forall₂ Q (f x) y) a u) : List.Forall₂ Q (a.flatMap f) u.flatten := by
  induction h with | nil => exact .nil | cons q _ i => exact List.rel_append q i
theorem wp_fold2 (N ks r mu c) : Wp ρ B (fold2 N ks r mu c) fun z => ∃ y, z.2 = [y] ∧ let W := (ks.flatMap (·.cr)).map (·.W ρ N.dm); let n := N.dm.cut.sum
    n ≤ r.length ∧ ev ρ z.1 = (∑ j ∈ range W.length, fn ρ mu j * mle ((vs ρ r).take n) (W.getD j 0)) * eqT ((vs ρ r).drop n) 0 * ev ρ y + ev ρ c := by
  unfold fold2
  wp wp_need _ with -, l
  wp wp_mr (Q := fun i e => let p := (cuts N.dm.cut r).getD i []; e.length = 2 ^ p.length → fn ρ e = trunc (2 ^ p.length) (eqT (vs ρ p))) 6 fun i _ => .ite (fun _ => (wp_eqT _ (Nat.two_pow_pos _)).mono fun _ q _ => q.2) fun _ => .pure fun q => absurd q (Nat.two_pow_pos _).ne with e, ⟨-, he⟩
  wp wp_mp ks fun x _ => (wp_any _).bind fun _ _ => (wp_mp x.cr fun y _ => wp_wr (of_decide_eq_true l) (he []) y).bind fun _ b => (wp_any _).bind fun _ _ => .pure (Φ := List.Forall₂ _ x.cr) b with u, hu
  wp wp_dot0 _ with a, ha
  wp wp_fl (fun l b => ev ρ b * ((vs ρ l).map (1 + ·)).prod = ev ρ a * ((vs ρ (r.drop N.dm.cut.sum)).map (1 + ·)).prod) (fun x l b i => (wp_mad ..).mono fun y u => by rw [u, ← i, vs_cons, List.map_cons, List.prod_cons]; ring) _ _ rfl with b, hb
  wp wp_any _ with y, -
  wp wp_mad .. with t, ht
  replace hu := flat2 hu
  refine .pure ⟨y, rfl, of_decide_eq_true l, ht.trans (congrArg (· * _ + _) ?_)⟩
  rw [List.length_map, ← mul_one (ev ρ b), show ev ρ b * 1 = _ from hb, ha, dv_zip _ _ ((min_le_left ..).trans hu.length_eq.ge), eqT_zero, vs_drop]
  exact congrArg (· * _) <| sum_congr rfl fun j m => by
    have m := mem_range.1 m; have := hu.get m (hu.length_eq ▸ m)
    rw [mul_comm, List.getD_eq_getElem _ _ (by simpa using m), List.getElem_map, fn, fn, g, g, List.getD_eq_getElem u.flatten _ (hu.length_eq ▸ m)]; exact congrArg _ this
#print axioms wp_fold2
end GenericNodeText
