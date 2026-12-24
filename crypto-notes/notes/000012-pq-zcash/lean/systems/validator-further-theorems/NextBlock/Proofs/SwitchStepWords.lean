import NextBlock.Code.CloserSwitch
import NextBlock.Proofs.ProverFits
import Validator.ValidatorProofs.FrontSteps
import Validator.ValidatorProofs.Stage
/-! The closer's words fit the step of the switch and first table. -/
open Finset Module
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealLevels
open PP SealFront XP _root_.Seal
theorem ptab_eq {α : Type} (n) (f : ℕ → α) : ptab n f = tab n f := Array.map_ofFn
theorem mz_eq (a b : F) : mz a b = a * b := by unfold mz; split_ifs <;> simp [*]
theorem io_oi (x) : iota (oi x) = x := by rw [← iotaE_apply, oi, ← linL_apply]; exact iotaE.apply_symm_apply x
theorem ml_cg {r : List F} {f g} (h : ∀ i < 2 ^ r.length, f i = g i) : ml r f = ml r g := by
  rw [ml_apply, ml_apply]; exact sum_congr rfl fun i m => by rw [h i (mem_range.1 m)]
theorem ft_eqQ (ρ : V) : ∀ (r : List F) i (t : Array (V × V)) v, (∀ j < r.length, ρ[i + j]! = r[j]!) → (∀ c < 2 ^ r.length, t[c]!.1.size = 2048 ∧ t[c]!.2.size = 2048) →
    v = ml r (fun c => ∑ k ∈ range 2048, t[c]!.1[k]! * t[c]!.2[k]!) → Ft (fun s w => (s.1.length = r.length ∧ w.1.size = 2048 ∧ w.2.size = 2048) ∧ s.2 = ∑ k ∈ range 2048, w.1[k]! * w.2[k]! ∧
      ∀ k < 2048, w.1[k]! = ml s.1 (t[·]!.1[k]!) ∧ w.2[k]! = ml s.1 (t[·]!.2[k]!)) (rounds (fun i => eqr iota ρ[i]!) r.length i v) (eqQ r t) (18 * r.length)
  | [], _, _, _, _, s, e => .pure ⟨⟨rfl, s 0 one_pos⟩, e.trans (ml_nil _), fun _ _ => by simp only [ml_nil, and_self]⟩
  | x :: r, i, t, v, h, _, e => by
    have t0 : (2 : F) = 0 := CharTwo.two_eq_zero
    refine Ft.le (n := 2 + (16 + 18 * r.length)) (.send rfl (.round (by decide) fun co _ _ => ?_)) (by simp; omega)
    simp only [ptab_eq]
    generalize iota co[0]! = y
    have g : ∀ a b : V, ∀ k < 2048, (ln y a b)[k]! = ((1 : F) - y) * a[k]! + y * b[k]! := fun a b k l => by rw [ln, tab_get _ l, mz_eq]; linear_combination y * a[k]! * t0
    refine (ft_eqQ ρ r (i + 1) _ _ (fun j l => (Nat.add_right_comm i 1 j).symm ▸ h (j + 1) (Nat.succ_lt_succ l)) (fun c l => by rw [tab_get _ l]; simp only [ln, tab_size, and_self]) ?_).fin
      fun s w z => ⟨z.1.imp_left (congrArg (· + 1)), z.2.1, fun k l => ?_⟩
    · simp only [e, show ρ[i]! = x from h 0 (Nat.succ_pos _), ml_cons, ml_apply r, io_oi, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, sum_eq, mul_sum, mul_add,
        ← sum_add_distrib]
      refine sum_congr rfl fun c l => ?_
      simp only [tab_get _ (mem_range.1 l), eqL_get (mem_range.1 l), mz_eq, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k n => ?_
      rw [g _ _ k (mem_range.1 n), g _ _ k (mem_range.1 n)]
      generalize t[2 * c]!.1[k]! = a0, t[2 * c]!.2[k]! = b0, t[2 * c + 1]!.1[k]! = a1, t[2 * c + 1]!.2[k]! = b1
      linear_combination eqN (r[·]!) r.length c * (x * (a1 * b1 + a0 * b1 + a1 * b0) + y * (a0 * b0) + y * y * (a0 * b1 + a1 * b0)) * t0
    · rw [ml_cons, ml_cons, ← z.1.1] at *
      exact ⟨(z.2.2 k l).1.trans (ml_cg fun c u => by rw [tab_get _ u, g _ _ k l]), (z.2.2 k l).2.trans (ml_cg fun c u => by rw [tab_get _ u, g _ _ k l])⟩
theorem ft_stage {l} {r : V} {R : ℕ → V × V} {v} (s : r.size = l) (z : ∀ c, (R c).1.size = 2048 ∧ (R c).2.size = 2048) (e : v = ml r.toList fun c => ∑ k ∈ range 2048, (R c).1[k]! * (R c).2[k]!) :
    Ft (fun g _ => (g.r.size = l ∧ g.q = g.et[0]! * g.e[30]!) ∧ g.v = g.ea[0]! * g.e[30]! + ml g.r.toList fun c => ∑ n ∈ range 2048,
      g.e[n % 32]! * (g.et[n / 32]! * (R c).2[n]! + g.ea[n / 32]! * (R c).1[n]!)) (stage l r v) (stageP r R) (18 * l + 182) := by
  subst s
  rw [stage, stageP, ptab_eq]
  have G := fun c => tab_get (n := 2 ^ r.size) (i := c) R
  generalize tab _ R = A at G
  refine (ft_eqQ r r.toList 0 _ v (fun j _ => by rw [zero_add, Array.getElem!_toList]) (fun c l => by rw [G c l]; exact z c) (e.trans (ml_cg fun c l => by rw [G c l]))).bind fun o w ⟨x, y, u⟩ =>
    (ft_ips io_oi 4 9 0 _ _ _ x.2.1 x.2.2 y).bind (m := 4 + (16 + 0)) fun s p ⟨_, q, a, b⟩ => .send (by simp [q]) (.round (by decide) fun c n _ => .pure ⟨⟨x.1, rfl⟩, (add_comm ..).trans (congrArg _ ?_)⟩)
  dsimp only
  rw [ml_sum, show 2048 = 512 * 4 from rfl, sum_mul_range, a, dot_eq, ← sum_add_distrib]
  refine sum_congr rfl fun t m => ?_
  rw [mem_range] at m
  have k : (Array.map iota (Array.map oi p.1))[t]! = p.1[t]! := by rw [get_map _ (by simp; omega), get_map _ (by omega), io_oi]
  rw [k, (b t m).2, congrArg (_ * ·) (b t m).1, fo, fo, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j h => ?_
  rw [mem_range] at h
  have f := u (512 * t + j) (by omega)
  rw [ml_cg fun c l => by rw [← G c (l.trans_eq (congrArg _ x.1))], ml_add, ml_mul, ml_mul, ← f.1, ← f.2, tab_get _ (by omega), tab_get _ (by omega), eqt_N _ (by omega), eqt_N _ (by omega), show (512 * t + j) / 32 / 16 = t by omega, k,
    eqN_add _ 5 4, show (512 * t + j) % 32 = j % 2 ^ 5 by omega, show (512 * t + j) / 32 % 16 = j / 2 ^ 5 by omega]
  ring_nf
noncomputable def ub (a : St) : KN → F := Seal.up F (bits a)
theorem ub_bit (a : St) (n) : F.ofBool (ubit a[lno n]! n.2.2) = ub a n := ofBool_eq _
theorem tm_eq (U x) (s : KY) (i k : Fin 5) : tm U x s.1 s.2 i k = row (vec U) s i * row (ub x) s k := by
  rw [row, row, ← ub_bit, tm, F.ofBool, mul_ite, mul_one, mul_zero]; rfl
theorem dotB_eq (U x) : dotB U x = ip (vec U) (ub x) := by
  rw [dotB, sum_eq, sum_vec]
  exact sum_congr rfl fun n _ => by rw [← ub_bit, F.ofBool, mul_ite, mul_one, mul_zero, show eno n / 64 = lno n by unfold eno; omega, show eno n % 64 = n.2.2 by unfold eno; omega]; rfl
theorem slots {U x lo a b} (f : ℕ → ℕ → F → F → F) (f0 : ∀ s z, f s z 0 0 = 0) : let R := rows U x lo a b
    ∑ n ∈ range 2048, f (n % 32) (n / 32) R.1[n]! R.2[n]! = f 30 0 1 lo + (∑ i : Fin 3 × KY, f (0 + 3 * i.2.1 + i.1) i.2.2 (ub x (![0, 2, 4] i.1, i.2)) (bC (row (vec U) i.2) (row (ub x) i.2) i.1) +
      ∑ i : Fin 3 × KY, f (15 + 3 * i.2.1 + i.1) i.2.2 (.ofBool (a i.2.1 i.1 i.2.2)) (b i.2.1 i.1 i.2.2)) := by
  have : ∀ h : ℕ → F, ∑ u ∈ range 32, h u = h 30 + h 31 + (∑ j : Fin 3, ∑ y : Fin 5, h (0 + 3 * y + j) + ∑ j : Fin 3, ∑ y : Fin 5, h (15 + 3 * y + j)) := fun h => by
    simp [sum_range_succ, Fin.sum_univ_succ]; ring
  have c : ∀ h : Fin 3 × KY → F, ∑ i, h i = ∑ z, ∑ j, ∑ y, h (j, y, z) := fun h => by
    simp only [Fintype.sum_prod_type]; exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  intro R
  rw [show 2048 = 32 * 64 from rfl, sum_mul_range, sum_range, c, c]
  simp only [this, sum_add_distrib, R, rows]
  refine congrArg₂ _ ?_ (congrArg₂ _ (sum_congr rfl fun z _ => sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_) (sum_congr rfl fun z _ => sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_))
  · rw [sum_eq_single 0 (fun z _ n => ?_) (by simp), sum_eq_zero fun z _ => ?_, add_zero]
    · rw [tab_get _ (by decide), tab_get _ (by decide)]; rfl
    all_goals rw [tab_get _ (by omega), tab_get _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), decide_eq_false (by omega)]; exact f0 ..
  all_goals rw [tab_get _ (by omega), tab_get _ (by omega), mod_of (by omega), div_of (by omega)]
  · rw [if_pos (by omega), if_pos (by omega), show (0 + 3 * y.1 + j.1) / 3 = y.1 by omega, show (0 + 3 * y.1 + j.1) % 3 = j.1 by omega, ← ub_bit]
    fin_cases j <;> simp only [bC, ← tm_eq] <;> rfl
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), show (15 + 3 * y.1 + j.1) / 3 - 5 = y.1 by omega, show (15 + 3 * y.1 + j.1) % 3 = j.1 by omega]
theorem ub_lin (a) : ub (lin a) = Lr (ub a) := by
  rw [ub, bits_lin]; exact funext fun n => (congrFun (conv_map (algebraMap F2 F) T0 (bits a)) (sg n)).symm
theorem ub_chi (a) : ub (chi a) = Seal.chi (ub a) := funext fun n => by simp [ub, bits_chi, Seal.chi, Seal.up]
theorem ub_st (a r) : ub (st a (r + 1)) = ub (mid a r) + Seal.up F (kp.RC r) := funext fun n => by rw [ub, ub, bits_st, bits_mid]; exact map_add (algebraMap F2 F) ..
theorem ub_ns (a) : ub (nsS a) = ns (ub a) := funext fun ⟨x, y, z⟩ => by
  rw [ns, ← ub_chi, ub, Seal.up, bits, nsS, St_get (lno_lt _)]
  by_cases h : x = 4
  · subst h
    rw [if_pos (by simp [lno]), if_pos rfl, ubit_and, ubit_not _ z.2, b2_and, b2_not, map_mul, map_add, map_one, show lno (4, y, z) - 3 = lno (1, y, z) by simp [lno]; omega,
      show lno (4, y, z) - 1 = lno (3, y, z) by simp [lno]]; rfl
  · rw [if_neg (by simp only [lno]; omega), if_neg h]; rfl
theorem ub_back (a r) : Li (inv2 (ub (mid a r)) (ub (nsS (mid a r)))) = ub (st a r) := by
  rw [ub_ns, identity, ← Li_Lr (ub (st a r)), ← ub_lin]
  refine congrArg _ (funext fun n => ?_)
  rw [ub, ub, mid, bits_chi, Seal.up, ← congrFun (chiInv_chi (bits (lin (st a r)))) n]
  simp [chiInv, Seal.chi, Seal.up]
theorem ip_rc (U a r) : ip (vec U) (ub (st a (r + 1))) + urc U r = ip (vec U) (ub (mid a r)) := by
  rw [ub_st, urc_eq, ip, ip, ← sum_add_distrib]; exact sum_congr rfl fun n _ => by rw [Pi.add_apply, mul_add, CharTwo.add_cancel_right]
theorem g0_e (i : ℕ) : g0.e[i]! = 0 := by by_cases h : i < 32 <;> simp [g0, h]
/-- The claim below double stage d. -/
def Cl (l : ℕ) (In : ℕ → St) (d : ℕ) (a : Front) : Prop := a.r.size = l ∧
  a.v = ml a.r.toList fun c => ip (vec a.UF) (ub (st (In c) (4 + 2 * d))) + ip (vec a.UB) (ub (if d < 4 then mid (In c) (3 - d) else In c))
attribute [local irreducible] ip rows stage stageP Sg.na Sg.nb Sg.nn Sg.ny LTV LiTV ub in
theorem ft_tower {l In} : ∀ d ≤ 4, ∀ a, Cl l In d a → Ft (fun a _ => Cl l In 0 a) (tower l d a) (towerP l In d a) (d * (36 * l + 364))
  | 0, _, _, h => .pure h
  | d + 1, u, a, ⟨h1, h2⟩ => by
    have z : ∀ {U x lo a b}, (rows U x lo a b).1.size = 2048 ∧ (rows U x lo a b).2.size = 2048 := by simp only [rows, tab_size, and_self, implies_true]
    have q0 : g0.q = 1 := rfl
    have L : ∀ U x, ip (vec (LTV U)) (ub x) = ip (vec U) (ub (lin x)) := fun U x => by rw [ub_lin]; unfold ip; exact vec_LTV ..
    have aI : ∀ y (i : Fin 3 × KY), F.ofBool (ubit y[2 * i.1.1 + 5 * i.2.1.1]! i.2.2) = ub y (![0, 2, 4] i.1, i.2) ∧
        F.ofBool (ubit y[(if i.1.1 = 0 then 1 else i.1.1 + 2) + 5 * i.2.1.1]! i.2.2) = ub y (![1, 3, 4] i.1, i.2) := fun y ⟨j, s⟩ => by
      rw [← ub_bit, ← ub_bit]; fin_cases j <;> exact ⟨rfl, rfl⟩
    have bI' : ∀ T y (i : Fin 3 × KY), let t := tm T y i.2.1 i.2.2; (if i.1.1 = 0 then t 2 4 + t 4 1 else if i.1.1 = 1 then t 1 3 else t 0 4 + t 3 0) = bI (row (vec T) i.2) (row (ub y) i.2) i.1 ∧
        (if i.1.1 = 0 then t 0 2 else if i.1.1 = 1 then t 1 2 + t 2 4 + t 4 1 else t 3 0) = bN (row (vec T) i.2) (row (ub y) i.2) i.1 := fun T y ⟨j, s⟩ => by
      fin_cases j <;> simp only [bI, bN, ← tm_eq] <;> exact ⟨rfl, rfl⟩
    have S := fun (g : Sg) {U x lo a b} => slots (U := U) (x := x) (lo := lo) (a := a) (b := b) (fun s z a b => g.e[s]! * (g.et[z]! * b + g.ea[z]! * a)) (by simp)
    have P := fun {U x lo a b} => slots (U := U) (x := x) (lo := lo) (a := a) (b := b) (fun _ _ a b => a * b) (by simp)
    have C : ∀ {r k v f g}, v = k + ml r f → (∀ c, f c = k + g c) → v = ml r g := fun e h => by rw [e, funext h, ml_add, ml_const, CharTwo.add_cancel_left]
    dsimp only at S P bI'
    rw [tower, towerP]
    refine ((ft_stage h1 (fun _ => z) ?_).along (m := 18 * l + 182 + d * (36 * l + 364)) fun s _ ⟨⟨s1, s2⟩, s3⟩ => (ft_stage s1 (fun _ => z) ?_).along fun t _ ⟨⟨t1, t2⟩, t3⟩ => ft_tower d (by omega) _ ⟨t1, C t3 fun c => ?_⟩).le (by
      rw [Nat.succ_mul d]; omega)
    · rw [h2, ← ml_const a.r.toList (urc _ _ + _), ← ml_add]
      refine congrArg _ (funext fun c => ?_)
      have : ip (vec a.UB) (ub (if d + 1 < 4 then mid (In c) (3 - (d + 1)) else In c)) + (if d < 3 then urc a.UB (3 - 1 - d) else 0) = ip (vec a.UB) (ub (st (In c) (3 - d))) := by
        by_cases k : d < 3
        · rw [if_pos k, if_pos (by omega), show 3 - d = 3 - 1 - d + 1 by omega, show 3 - (d + 1) = 3 - 1 - d by omega, ← ip_rc, CharTwo.add_cancel_right]
        · rw [if_neg k, if_neg (by omega), show 3 - d = 0 by omega, add_zero]; rfl
      rw [add_add_add_comm, this, show 4 + 2 * (d + 1) = 3 + 2 * d + 2 + 1 by omega, ip_rc, ← ub_back, show ∀ x, ip (vec a.UB) (Li x) = ip (vec (LiTV a.UB)) x from fun x => by
        unfold ip; exact (vec_LiTV ..).symm, mid, ub_chi, ip_chi, ip_inv, P]
      simp only [dotB_eq, ip_na, ip_ny, g0_e, q0, aI, bI', zero_mul, sum_const_zero]; ring
    · rw [C (g := fun c => ip (vec (LTV (s.na a.UF))) (ub (st (In c) (3 + 2 * d + 1 + 1))) + (ip (vec (s.ny (LiTV a.UB))) (ub (mid (In c) (3 - d))) +
        ip (vec (s.nn (LiTV a.UB))) (ub (nsS (mid (In c) (3 - d)))))) s3 fun c => ?_, ← ml_const s.r.toList (urc ..), ← ml_add]
      · refine congrArg _ (funext fun c => ?_)
        rw [add_right_comm, ip_rc, mid, ub_chi, ip_chi, ub_ns, ip_ns, P]
        simp only [dotB_eq, ip_na g0, ip_nb g0, g0_e, q0, aI, bI', zero_mul, sum_const_zero]; ring
      · rw [S, L]
        simp only [dotB_eq, ip_na, ip_ny, g0_e, q0, s2, aI, bI', zero_mul, sum_const_zero]; ring
    · rw [S, L, if_pos (by omega), show 4 + 2 * d = 3 + 2 * d + 1 by omega]
      simp only [dotB_eq, ip_na g0, ip_nb g0, ip_na t, ip_nb t, g0_e, q0, t2, aI, bI', zero_mul, sum_const_zero]; ring
end ByteValidator.SealLevels
#print axioms ByteValidator.SealLevels.ft_tower
