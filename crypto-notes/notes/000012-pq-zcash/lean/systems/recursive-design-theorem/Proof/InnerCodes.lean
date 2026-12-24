import Proof.ReedSolomonRows
import Proof.PathColumns
import Proof.AdditiveDegrees
import Validator.InnerShared
/-! The inner codes: one step back of the model's decoder is one level of Reads. -/
open Finset Classical
set_option linter.deprecated false
namespace ReadStatement.InnerProofs
open TowerProofs TowerProofs.HiddenFolds TowerField LedgerRules.BackendDecider RecursiveVerifier.ProductDecider
local notation "ψ" => RecursiveVerifier.ProductDecider.φ
local notation "ϕ" => TowerProofs.HiddenFolds.φ
theorem tw_eq (w) : eu (tw w) = ∑ z ∈ range 32, TF z * if w.toNat.testBit z then 1 else 0 := by
  rw [tw, sum_range, Fin.sum_univ_def, ← List.map_coe_finRange_eq_range, List.foldr_map]
  induction List.finRange 32 with | nil => exact ek_0 | cons a l i => rw [List.foldr_cons, eu_xor, i, List.map_cons, List.sum_cons]; split <;> simp [eu, TF, ek_0]
theorem tw_fix (w) : ϕ (eu (tw w)) = eu (tw w) := by rw [tw_eq, map_sum]; exact sum_congr rfl fun z _ => by rw [map_mul, φ_TF]; split <;> simp
theorem tw_cg {a b : U} : eu (tw a) = eu (tw b) ↔ ∀ z < 32, a.toNat.testBit z = b.toNat.testBit z := ⟨fun e z l => by
  have := @TF_ind {i | a.toNat.testBit i} {i | b.toNat.testBit i} (by simpa only [tw_eq, sum_filter, sum_range, mul_ite, mul_one, mul_zero] using e)
  simpa using Finset.ext_iff.1 this ⟨z, l⟩, fun h => by rw [tw_eq, tw_eq]; exact sum_congr rfl fun z m => by rw [h z (mem_range.1 m)]⟩
/-- bits c of a symbol, as a word -/
theorem tw_ex {c : ℕ → FF} (b : ∀ z, Bit (c z)) : ∃ w : U, w.toNat < 2 ^ 32 ∧ (∀ z < 32, w.toNat.testBit z ↔ c z = 1) ∧ eu (tw w) = ∑ z ∈ range 32, TF z * c z := by
  have l := Nat.ofBits_lt_two_pow fun i : Fin 32 => decide (c i = 1); have e := UInt64.toNat_ofNat_of_lt' (n := Nat.ofBits fun i : Fin 32 => decide (c i = 1)) (l.trans (by decide))
  have t : ∀ z < 32, (UInt64.ofNat (Nat.ofBits fun i : Fin 32 => decide (c i = 1))).toNat.testBit z ↔ c z = 1 := fun z h => by simp [e, h]
  exact ⟨_, e.trans_lt l, t, (tw_eq _).trans (sum_congr rfl fun z m => by simp only [t z (mem_range.1 m)]; rcases b z with y | y <;> simp [y])⟩
theorem half (c p q : FF) : p + c * q + c * (p + c * q + (p + (c + 1) * q)) = p ∧ p + c * q + (p + (c + 1) * q) = q := ⟨by linear_combination c * (p + q + c * q) * f2, by linear_combination (p + c * q) * f2⟩
theorem c_φ : ϕ (eu c32) = eu c32 + 1 := cb_pow (n := 5) le_rfl le_rfl
theorem co_0 (w) : eu (co 0 w) = eu (tw w) + eu c32 * eu (tw (w >>> 32)) := (eu_xor ..).trans (congrArg _ (eu_mul ..))
theorem co_inj (l) : Function.Injective (co l) := fun a b e => by
  cases l; swap; exact e
  have e := congrArg eu e; have p := congrArg ϕ e; simp only [co_0, map_add, map_mul, tw_fix, c_φ] at e p
  have h := (half ..).2.symm.trans ((congrArg₂ (· + ·) e p).trans (half ..).2); rw [h, add_left_inj, tw_cg] at e; rw [tw_cg] at h
  refine UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases u : i < 32; exact e i u
  by_cases v : i < 64; simpa [show 32 + (i - 32) = i by omega] using h (i - 32) (by omega)
  rw [Nat.testBit_lt_two_pow (a.toNat_lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))), Nat.testBit_lt_two_pow (b.toNat_lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem lin_tw : Lin tw := fun a b => eu_inj (by
  simp only [eu_xor, tw_eq, ← sum_add_distrib, UInt64.toNat_xor, Nat.testBit_xor]; exact sum_congr rfl fun z _ => by cases a.toNat.testBit z <;> cases b.toNat.testBit z <;> simp [CharTwo.add_self_eq_zero])
theorem lin_kU (c) : Lin (RowChecker.kU c) := fun a b => eu_inj (by simp only [eu_xor, eu_mul, mul_add])
theorem lin_co (l) : Lin (co l) := fun a b => by unfold co; split; swap; rfl; rw [lin_tw, UInt64.shiftRight_xor, lin_tw, km, lin_kU, km, km]; ac_rfl
theorem _root_.ReadStatement.Lin.zero {L} (l : Lin L) : L 0 = 0 := by have := l 0 0; rwa [UInt64.xor_self, UInt64.xor_self] at this
theorem fold_eq : ∀ r f i, ψ (InnerProofs.fold r f i) = fF (r.map ψ) (fun j => ψ (f j)) i
  | [], _, _ => rfl
  | _ :: r, _, _ => by rw [InnerProofs.fold, fold_eq r]; simp only [φ_add, φ_mul, List.map_cons, HiddenFolds.fF, HiddenFolds.steps, List.length_map]; rfl
theorem ψ_mk (a b c) : ψ ⟨a, b, c⟩ = eu a + eu b * yF + eu c * yF ^ 2 := rfl
theorem ev3 {q k} (a : q < 2 ^ 24) (b : k ≤ 2 ^ 32) (g : ℕ → F) : ψ ⟨evU q k (g · |>.a), evU q k (g · |>.b), evU q k (g · |>.c)⟩ = (cmb XP k fun i => ψ (g i)).eval (ptE q) := by
  simp only [ψ_mk, eu_ev a b, cmb_ev, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [show ψ (g i) = _ from ψ_mk ..]; ring
theorem ψ_frob : ∀ n x, ψ (frob n x) = ψ x ^ 2 ^ n
  | 0, _ => (pow_one _).symm
  | n + 1, x => by rw [frob, ψ_frob n, φ_mul, ← pow_two, ← pow_mul, pow_succ']
theorem xw_fix (x i) : ϕ (xw (ptE x) i) = xw (ptE x) i := by
  have : ∀ b, ϕ (σ^[b] (ptE x)) = σ^[b] (ptE x) := fun b => by induction b with | zero => exact φ_pt x | succ b h => rw [Function.iterate_succ_apply', σ, map_add, map_mul, h]
  rw [xw_eq i i _ Nat.lt_two_pow_self, map_prod]; exact prod_congr rfl fun b _ => by split; exacts [this b, map_one _]
variable (L : InnerProofs.Lv) (l R : ℕ)
/-- one step back: the places I where u folds to g's value; the rows of F pass through u on I -/
def Bk (u : ℕ → Option (ℕ → FF)) (rs : List FF) (g F : ℕ → FF) : Prop := ∃ I : Finset (Fin L.n), L.a ≤ #I ∧ (∀ x, x ∈ I ↔ ∃ s, u x = some s ∧ (cmb XP L.k g).eval (ptE x) = fF rs s 0) ∧
  (∀ i, L.k ≤ i % 2 ^ L.m ∨ 2 ^ R ≤ i / 2 ^ L.m → F i = 0) ∧ ∀ x ∈ I, ∀ s, u x = some s → ∀ ρ < 2 ^ R, (cmb XP L.k fun i => F (i + 2 ^ L.m * ρ)).eval (ptE x) = s ρ
noncomputable def dcl (c : List K) : ℕ → FF := if l = 0 then dec0 64 c else dec3 (L.w / 3) c
def Ok : Prop := (L.n ≤ 2 ^ 24 ∧ L.k ≤ L.a ∧ L.a ≤ L.n) ∧ L.k ≤ 2 ^ L.m ∧ if l = 0 then L.w = 64 ∧ R = 7 else L.w % 3 = 0 ∧ L.w ≤ 3 * 2 ^ R
def Tags (q : ℕ) (s : List U) : Prop := ∀ t ∈ (L.rt q).reverse.zipIdx, s.getD (14 * t.2 + 14) 0 = ⟨t.1.1⟩ ∧ s.getD (14 * t.2 + 15) 0 = 0x1b00000040
/-- the table T opens just where a column with its tags lies under d -/
def Opens (f : Cf) (C : Set Call) (d : W) (h : List U) (T : ℕ → Option (List K)) : Prop := ∀ q < L.n, (∀ s, Col f C d (L.rs.route q) s → Tags L q (h ++ s) →
  ∃ c, T q = some c ∧ ∀ j < L.w, c.getD j 0 = ((h ++ s).getD (wix j) 0).toBitVec) ∧ ∀ c, T q = some c → ∃ s, Col f C d (L.rs.route q) s ∧ Tags L q (h ++ s)
def Reps (v : Table) (F : ℕ → FF) : Prop := ∀ i, if l = 0 then eu (tw (L.sy (v.getD · 0) i)) = F i else i % 2 ^ L.m < L.k → 3 * (i / 2 ^ L.m) < L.w → ψ (L.el (v.getD · 0) i) = F i
variable {L l R} (z : Ok L l R)
theorem co_get (v : Table) (i) : (v.map (co l)).getD i 0 = co l (v.getD i 0) := by nth_rw 1 [← (lin_co l).zero]; exact List.getD_map ..
theorem at_co (v : Table) (q) : (L.code l).at v q = L.rs.at (v.map (co l)) q := by
  rw [Code.at, Code.at, funext (co_get v)]; rfl
theorem on_ix : ∀ y < L.w * L.k, ∃ j < L.w, ∃ i < L.k, L.k * j + i = y := fun y h => ⟨_, Nat.div_lt_of_lt_mul (mul_comm L.w _ ▸ h), _, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (h.trans_le' y.zero_le)), Nat.div_add_mod ..⟩
theorem tab_get (g : ℕ → ℕ → U) : ∃ v : Table, v.length = L.w * L.k ∧ ∀ j i, j < L.w → i < L.k → v.getD (L.k * j + i) 0 = g j i := ⟨(List.range (L.w * L.k)).map fun y => g (y / L.k) (y % L.k), by simp, fun j i a b => by
  rw [List.getD_eq_getElem _ _ (by simp; nlinarith), List.getElem_map, List.getElem_range, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b, Nat.mul_add_mod, Nat.mod_eq_of_lt b, add_zero]⟩
include z
theorem dec_eq {c : List K} {x : ℕ → U} (e : ∀ j < L.w, c.getD j 0 = (x j).toBitVec) (ρ) : ψ (L.dec l x ρ) = dcl L l c ρ := by
  have t : ∀ j, eu (if j < L.w then x j else 0) = trunc L.w (wdE c) j := fun j => by unfold trunc; split; exacts [congrArg ek (e j ‹_›).symm, ek_0]
  have z := z.2.2; unfold Lv.dec dcl; split <;> simp only [*, if_true, if_false] at z
  · unfold dec0; rw [← z.1, ← t]; dsimp only; split <;> simp only [φ_add, φ_mul, ψ_frob, φ_kf] <;> rfl
  · simp only [f3, ψ_mk, t, dec3, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z.1), sum_range_succ, range_zero, sum_empty]; ring_nf
/-- a table whose rows pass through the columns on I -/
theorem tab_ex {T : ℕ → Option (List K)} {F} {I : Finset (Fin L.n)} (c : L.a ≤ #I) (o : ∀ x ∈ I, T x ≠ none) (s : ∀ i, L.k ≤ i % 2 ^ L.m ∨ 2 ^ R ≤ i / 2 ^ L.m → F i = 0)
    (p : ∀ x ∈ I, ∀ c, T x = some c → ∀ ρ < 2 ^ R, (cmb XP L.k fun i => F (i + 2 ^ L.m * ρ)).eval (ptE x) = dcl L l c ρ) : ∃ v : Table, v.length = L.w * L.k ∧ Reps L l v F ∧
    ∀ x ∈ I, ∀ c, T x = some c → ∀ j < L.w, (cmb XP L.k fun i => eu (co l (v.getD (L.k * j + i) 0))).eval (ptE x) = wdE c j := by
  have y := z.2.2; have md : ∀ i, i % 2 ^ L.m + 2 ^ L.m * (i / 2 ^ L.m) = i := fun i => Nat.mod_add_div ..
  unfold Reps; cases l <;> simp only [if_true, if_false, Nat.add_one_ne_zero, dcl] at y p ⊢
  · obtain ⟨w, rfl⟩ := y
    have fx : ∀ i, ϕ (F i) = F i := fun i => by
      by_cases u : L.k ≤ i % 2 ^ L.m ∨ 2 ^ 7 ≤ i / 2 ^ L.m; rw [s i u, map_zero]
      rw [← md i]; refine RecursiveVerifier.same (f := fun j => ϕ (F (j + _))) (g := fun j => F (j + _)) (RecursiveVerifier.ptE_inj (by have := z.1.1; omega)) (z.1.2.1.trans c) (fun x m => ?_) _ (by omega)
      obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 (o x m); have := p x m t e _ (show i / 2 ^ L.m < _ by omega)
      rw [this, ← dec0_fix, ← this]; simp only [cmb_ev, map_sum, map_mul, xw_fix]
    choose b b1 _ b2 using fun i => tw_ex (cd_ex.choose_spec.1 (F i))
    replace b2 := fun i => (b2 i).trans (cd_ex.choose_spec.2 _ (fx i)).symm
    have lo : ∀ i j z, z < 32 → (b i ||| b j <<< 32).toNat.testBit z = (b i).toNat.testBit z ∧ ((b i ||| b j <<< 32) >>> 32).toNat.testBit z = (b j).toNat.testBit z := fun i j z u => by
      simp [Nat.testBit_mod_two_pow _ 64, Nat.testBit_lt_two_pow ((b1 i).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right 32 z))), show ¬ 32 ≤ z by omega, show 32 + z < 64 by omega, -Nat.reducePow]
    obtain ⟨v, n, g⟩ := tab_get (L := L) fun j i => b (i + 2 ^ L.m * (2 * j)) ||| b (i + 2 ^ L.m * (2 * j + 1)) <<< 32
    refine ⟨v, n, fun i => ?_, fun x m t e j a => ?_⟩
    · unfold Lv.sy; split; swap; rw [lin_tw.zero, s i (by omega)]; exact ek_0
      dsimp only; rw [g _ _ (by omega) (And.left ‹_›), ← b2 i, tw_cg]; intro z u; split
      · rw [UInt64.toNat_and, Nat.testBit_and, (lo _ _ z u).1, show 2 * (i / 2 ^ L.m / 2) = i / 2 ^ L.m by omega, md, show UInt64.toNat 0xffffffff = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [u]
      · rw [(lo _ _ z u).2, show 2 * (i / 2 ^ L.m / 2) + 1 = i / 2 ^ L.m by omega, md]
    · have p0 := p x m t e (2 * j) (by omega); have p1 := p x m t e (2 * j + 1) (by omega)
      rw [cmb_ev] at *; rw [sum_congr rfl fun i u => by rw [g _ _ a (mem_range.1 u), co_0, tw_cg.2 fun z u => (lo _ _ z u).1, tw_cg.2 fun z u => (lo _ _ z u).2, b2, b2, mul_add (xw _ _), mul_left_comm _ (eu c32)], sum_add_distrib, ← mul_sum, p0, p1]
      simp only [dec0, trunc, Nat.mul_mod_right, Nat.mul_add_mod, if_true, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show j < 64 by omega, Nat.reduceMod, one_ne_zero, if_false]
      exact (add_assoc ..).trans ((congrArg _ (CharTwo.add_self_eq_zero _)).trans (add_zero _))
  · choose G hG using fun i => iF_sur (F i)
    obtain ⟨v, n, g⟩ := tab_get (L := L) fun j i => let t := G (i + 2 ^ L.m * (j / 3)); [(⟨t.c0⟩ : U), ⟨t.c1⟩, ⟨t.c2⟩].getD (j % 3) 0
    refine ⟨v, n, fun i a b => ?_, fun x m t e j a => ?_⟩
    · rw [Lv.el, if_pos ⟨a, b⟩, f3, g _ _ b a, g _ _ (by omega) a, g _ _ (by omega) a, ← hG]; simp only [Nat.mul_add_div three_pos, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos, Nat.reduceDiv, add_zero, md]; rfl
    · have q := (ev3 (x.2.trans_le z.1.1) (by have := z.1; omega) fun i => let t := G (i + 2 ^ L.m * (j / 3)); ⟨⟨t.c0⟩, ⟨t.c1⟩, ⟨t.c2⟩⟩).trans ((congrArg (fun r => (cmb XP L.k r).eval _) (funext fun i => hG _)).trans (p x m t e _ (by omega)))
      have := dec_eq z (c := t) (x := fun j => ⟨t.getD j 0⟩) (fun _ _ => rfl) (j / 3); rw [dcl, if_neg (Nat.add_one_ne_zero _)] at this
      have q := RecursiveGate.φ_inj (q.trans this.symm); rw [cmb_ev, sum_congr rfl fun i u => by rw [g _ _ a (mem_range.1 u)], ← cmb_ev, ← eu_ev (x.2.trans_le z.1.1) (by have := z.1; omega)]
      simp only [Lv.dec, Nat.add_one_ne_zero, if_false, f3, LedgerRules.BackendDecider.F.mk.injEq, show 3 * (j / 3) < L.w by omega, show 3 * (j / 3) + 1 < L.w by omega, show 3 * (j / 3) + 2 < L.w by omega, if_true] at q
      rw [show wdE t j = eu ⟨t.getD (3 * (j / 3) + j % 3) 0⟩ by rw [Nat.div_add_mod]; rfl]; refine congrArg eu ?_; have := Nat.mod_lt j three_pos; generalize j % 3 = r at *; interval_cases r; exacts [q.1, q.2.1, q.2.2]
theorem few {n : ℕ} (j : (L.n : ℤ) * (L.a - (L.k - 1 : ℕ)) < (n + 1) * (L.a ^ 2 - L.n * (L.k - 1 : ℕ))) (s : ℕ → List U) : let K := L.code l
    {v : Table | v.length = K.k ∧ K.a ≤ {q < K.n | K.at v q = s q}.encard}.encard ≤ n :=
  (rs_few z.1 on_ix (rt := L.rs.route) (dc := L.rs.dec) j s).trans' (Set.encard_le_encard_of_injOn (f := List.map (co l)) (fun v m => ⟨(List.length_map _).trans m.1, by have := m.2; simp only [at_co] at this; exact this⟩) (List.map_injective_iff.2 (co_inj l)).injOn)
omit z
theorem code_low (q j) : Deg 1 ((L.code l).enc q j) ∧ Deg 2 ((L.code l).dec j) := ⟨by
  show Deg 1 fun v => evU q L.k fun i => co l (v (L.k * j + i)); unfold evU; generalize L.k * j = o
  induction L.k with | zero => exact .const _ | succ n i => simp only [Nat.fold_succ]; exact i.xor (((Deg.proj _).map (lin_co l)).map (lin_kU _)), (Deg.proj _).succ⟩
end ReadStatement.InnerProofs
