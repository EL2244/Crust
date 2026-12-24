import TowerZeroKnowledge.MaskedSealProver
import TowerProofs.PlaceWords
/-! From lanes to placed bits: slots that meet the rows on true calls have a table with true rows. -/
open Finset Classical
namespace TowerProofs.ReferenceVerifier.Vs
open IndexMaps VP Vk KeccakPrograms
variable {s : Vs}
attribute [local irreducible] gath τ ub in
theorem place (h : s.NumJ) (w : ℕ → ℕ → Bool) : ∃ W : T2 Q, (∀ i c, Bit (W i c) ∧ (2 ^ s.ub * (s.blk * s.NU) ≤ i → W i c = 0)) ∧
    ∀ J < 128 * s.blk, J < 2 ^ s.LN → ∀ i, i / 2 ^ (11 + s.hb) < s.NU → (s.Wb (fun i => W (s.ix i)) J i = 1 ↔ w J i) := by
  let m := fun J i => i % 2 ^ (11 + s.hb) + 2 ^ (11 + s.hb) * (J % 2 ^ 7); let y := fun J i => i / 2 ^ (11 + s.hb) + s.NU * (J / 2 ^ 7)
  have md := fun i => Nat.mod_lt i (Nat.two_pow_pos (11 + s.hb))
  have ml : ∀ J i n, J % 2 ^ 7 < 2 ^ n → m J i < 2 ^ (11 + s.hb + n) := fun J i n l => (Nat.add_lt_add_right (md i) _).trans_le (by rw [pow_add _ _ n, add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ l)
  have tf : ∀ {a n i}, a < 2 ^ n → n ≤ i → a.testBit i = false := fun a i => Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right two_pos i))
  have g : ∀ J i, J < 2 ^ s.LN → gath s.τ (m J i) / 2 ^ 5 < 2 ^ s.ub := fun J i l => Nat.div_lt_of_lt_mul (pow_add 2 5 _ ▸ Nat.lt_pow_two_of_testBit _ fun t u => (lt_or_ge t s.τ.length).elim
    (fun v => ((gath_bit ..).2.1 t v).trans (tf (ml J i _ ((Nat.mod_le ..).trans_lt l)) (h.2.1 _ (List.mem_drop_iff_getElem.2 ⟨t - (5 + s.ub), by omega, by congr 1; omega⟩)))) (tf (gath_bit ..).1))
  refine ⟨fun a c => if ∃ J < 128 * s.blk, J < 2 ^ s.LN ∧ ∃ i, i / 2 ^ (11 + s.hb) < s.NU ∧ w J i ∧ gath s.τ (m J i) / 2 ^ 5 + 2 ^ s.ub * y J i = a ∧ gath s.τ (m J i) % 2 ^ 5 = c then 1 else 0,
    fun a c => ⟨by dsimp only; split; exacts [.inr rfl, .inl rfl], fun l => if_neg fun z => ?_⟩, fun J a b i d => ?_⟩
  · obtain ⟨J, a, b, i, d, -, rfl, -⟩ := z
    have := Nat.mul_le_mul_left s.NU (show J / 2 ^ 7 + 1 ≤ s.blk by omega)
    have := Nat.mul_le_mul_left (2 ^ s.ub) (show y J i + 1 ≤ s.blk * s.NU by rw [Nat.mul_succ, mul_comm _ s.blk] at this; unfold y; omega); have := g J i b
    rename_i t; rw [Nat.mul_succ] at t; exact ((Nat.add_lt_add_right this _).trans_le ((add_comm ..).trans_le t)).not_ge l
  have u := (g J i b).trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 13 + s.hb by rw [ub]; omega))
  unfold Wb; dsimp only; rw [if_pos d, ix, (dm u _).1, (dm u _).2, ite_eq_left_iff, imp_iff_not zero_ne_one, not_not]
  refine ⟨fun ⟨J', _, b', i', d', v, e1, e2⟩ => ?_, fun v => ⟨J, a, b, i, d, v, rfl, rfl⟩⟩
  have x : ∀ {k a b c d : ℕ}, a < k → c < k → a + k * b = c + k * d → a = c ∧ b = d := fun {k _ b _ d} p q e => ⟨(dm p b).1.symm.trans ((congrArg (· % k) e).trans (dm q d).1), (dm p b).2.symm.trans ((congrArg (· / k) e).trans (dm q d).2)⟩
  obtain ⟨e1, e3⟩ := x (g _ _ b') (g _ _ b) e1; obtain ⟨e3, e4⟩ := x d' d e3
  have e : gath s.τ (m J' i') = gath s.τ (m J i) := (Nat.div_add_mod _ (2 ^ 5)).symm.trans ((congrArg₂ (2 ^ 5 * · + ·) e1 e2).trans (Nat.div_add_mod ..))
  obtain ⟨e5, e6⟩ := x (md i') (md i) (Nat.eq_of_testBit_eq fun t => (lt_or_ge t (11 + s.hb + 7)).elim (fun l => by
    obtain ⟨j, v, rfl⟩ := List.getElem_of_mem (h.1.2.2.mem_iff.mpr (List.mem_range.mpr l)); exact ((gath_bit (m J' i') _).2.1 j v).symm.trans ((congrArg (·.testBit j) e).trans ((gath_bit (m J i) _).2.1 j v)))
    fun l => (tf (ml J' i' 7 (by omega)) l).trans (tf (ml J i 7 (by omega)) l).symm)
  rwa [show J = J' by omega, ← Nat.div_add_mod i (2 ^ (11 + s.hb)), ← e3, ← e5, Nat.div_add_mod]
theorem hon (h : s.CoreJ) {U : Prog} {g n N rd fst ad x} (e : s.k.P = U.re g) (p : U.plc s.PS s.KA n N rd fst ad = true) (c : U.ncall ≤ 64 * s.k.f.neu ∧ N ≤ 2 ^ (5 + s.hb) * s.NU)
    (a : ∀ J < 128 * s.blk, J < 2 ^ s.LN → ∃ ln val, s.k.P.Sat ln (pubK x (s.k.ni * J)) val ∧ ∀ t < U.ncall, (gate ln t).2 = KeccakPerm.f (gate ln t).1) :
    ∃ W : T2 Q, (∀ i c, Bit (W i c) ∧ (2 ^ s.ub * (s.blk * s.NU) ≤ i → W i c = 0)) ∧ s.Hon (fun i => W (s.ix i)) x := by
  choose! l val a b using a
  obtain ⟨W, u, v⟩ := place h.num fun J i => (s.KA (fst (i / 64)) ^^^ l J (2 * fst (i / 64))).getLsbD (i % 64)
  refine ⟨W, u, fun J m k => ?_⟩
  have o := (Bool.and_eq_true_iff.1 p).1
  have ev : ∀ i < n, rd i → s.inL (fun i => W (s.ix i)) J i = l J (2 * i) := fun i q r => by
    obtain ⟨y, z⟩ := Prog.plc_ok p (show ∀ r ∈ (U.re g).fx, _ from (e ▸ a J m k).2.2) i q r
    rw [z, inL]; cases t : s.PS i; rfl
    refine congrArg _ (BitVec.eq_of_getLsbD_eq fun j d => ?_)
    have := (y _ t).trans_le c.2
    simp only [Option.elim_some, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ d, d, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, v J m k _ (Nat.div_lt_of_lt_mul (by rw [show 11 + s.hb = 6 + (5 + s.hb) by omega, pow_add, mul_assoc]; omega)), (dm d _).1, (dm d _).2]
  refine Prog.sat_wval h.k.sch (Prog.lanes (e ▸ Prog.only_re o) (fun i q => ?_) (a J m k)).1
  rw [ln]; split at q <;> replace q := of_decide_eq_true q
  · rw [if_pos ‹_›, ev _ q.1 q.2]; congr 1; omega
  have := congrFun (b J m k _ q) ⟨i / 2 % 25, by omega⟩
  rw [if_neg ‹_›, if_pos (by omega), show l J i = _ from Eq.trans (congrArg _ (by dsimp only; omega)) this, KeccakPerm.f]
  refine congrArg (fun y => (KeccakPerm.fL y).getD _ 0) (List.ext_getElem (by simp) fun j d _ => ?_)
  have d : j < 25 := by simpa using d
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 o).2 (50 * (i / 50) + 2 * j) (List.mem_range.2 (by omega))
  rw [if_pos (by omega), decide_eq_true_eq, show (50 * (i / 50) + 2 * j) / 2 = 25 * (i / 50) + j by omega] at this
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ev _ this.1 this.2, gate]; congr 1; omega
#print axioms hon
end TowerProofs.ReferenceVerifier.Vs
