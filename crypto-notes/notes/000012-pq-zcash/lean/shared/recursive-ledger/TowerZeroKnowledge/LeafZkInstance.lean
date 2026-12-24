import TowerZeroKnowledge.WireTail
import CellCircuit.BuiltFieldClosure
/-! The witness-free simulator theorem closed over Q at the built tables, coins and layout (the N, P of CellTableRel.nlS); what is left is a decidable test on the shape. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs
open PT
theorem NL.rel_congr {F K Cell : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2] {N : NL F K Cell} {W W' : T3 K} {px} (D : ℕ → Prop) (e : ∀ I y c, D y → W I y c = W' I y c)
    (a : ∀ l ≤ N.dp + 1, ∀ k p y c, ¬ D y → N.Mw l k p y c = 0) (b : ∀ k η I p J y c, ¬ D y → N.gl k η I p J y c = 0) (d : ∀ i < 16, ∀ J y c, ¬ D y → N.pf i J y c = 0) (r : N.Rel W px) : N.Rel W' px := by
  have s : ∀ (u : T2 K) I, (∀ y c, ¬ D y → u y c = 0) → N.ws u (W' I) = N.ws u (W I) := fun u I z => sum_congr rfl fun y _ => by
    by_cases x : D y.1; exacts [by rw [e _ _ _ x], by rw [z _ _ x, zero_mul, zero_mul]]
  have g : ∀ u : T3 K, (∀ J y c, ¬ D y → u J y c = 0) → N.gv W' u = N.gv W u := fun u z => sum_congr rfl fun I _ => s _ _ (z I)
  have f : ∀ l ≤ N.dp + 1, ∀ k T, N.form W' l k T = N.form W l k T := fun l m k T => funext₂ fun I p => by rw [NL.form, NL.form, s _ _ (a l m k p)]
  have lo : ∀ l ≤ N.dp + 1, N.low W' l = N.low W l := fun l => by
    induction l with
    | zero => exact fun _ => rfl
    | succ l ih => intro m; rw [NL.low, NL.low, ih (by omega)]; simp only [f l (by omega)]
  have t : N.top W' = N.top W := funext₃ fun η I p => by simp only [NL.top, NL.tform, lo _ le_rfl, f _ le_rfl, fun k => g _ (b k η I p)]
  exact ⟨t ▸ r.1, fun l m I i p j => by rw [NL.Rt, lo l m]; exact r.2.1 l m I i p j, fun i m => by rw [g _ (d i m)]; exact r.2.2 i m⟩
namespace CellTableRel
open TowerField
attribute [local irreducible] instFintypeQ
def np (cb NI : ℕ) : ℕ := 2 + 4 * (8 * (NI / 2) + 2 * (NI % 2) + 55) + 52 + 2 * cb
/-- the decidable side conditions on a shape: 2^cb blocks a column, nr cells a block -/
def hzOK (cb NI ZN H nr t : ℕ) : Prop := t < ZN ∧ ZN + np cb NI ≤ 16 * H ∧ 6 + cb ≤ NI ∧ cb ≤ 1 ∧ 36 ≤ nr ∧ nr ≤ 39
instance (cb NI ZN H nr t) : Decidable (hzOK cb NI ZN H nr t) := by unfold hzOK; infer_instance
/-- d data rows, 4 ring rows, cells p and m: places that must be fresh (j2 = rows of the second rank test); places that the built prover fills -/
def mkMin (j2 n ZN t d i c : ℕ) : Prop := c < t ∨ c + 1 = ZN ∧ (i < j2 ∨ d + 4 ≤ i) ∨ d ≤ i ∧ ZN ≤ c ∧ c < ZN + 64 ∨ d + 4 ≤ i ∧ ZN ≤ c ∧ c < ZN + n ∨ d + 12 ≤ i
def mkAll (ZN d i c : ℕ) : Prop := c < ZN ∨ d ≤ i
def J1 (cb nr : ℕ) : Finset (ℕ × ℕ) := (range 64).image (2 ^ cb * ·) ×ˢ (range 4).image fun j => t5 (8 * nr + j)
theorem a5_t5 : (∀ a < 320, t5 a < 320 ∧ a5 (t5 a) = a) ∧ ∀ y < 320, t5 (a5 y) = y := by decide +kernel
variable {Cell Msg S : Type} [Fintype Cell] {c c' : Coin Cell} {cb NI ZN H nr : ℕ} {inst G o xq mx} {t nb r As gq j2 : ℕ} {mk : ℕ → ℕ → Prop}
theorem row_sp {u k i} (l : u < 2 ^ cb) (b : cb ≤ 1) (e : row cb nr u k = some i) : (k < 8 * nr ∧ i < 8 * (nr * 2 ^ cb) ∧ (u = 0 ∧ i = k ∨ u = 1 ∧ i = 8 * nr + k)) ∨
    (u = 0 ∧ 8 * nr ≤ k ∧ k < 8 * nr + 4 ∧ i + 8 * nr = 8 * (nr * 2 ^ cb) + k) := by
  obtain rfl | rfl : cb = 0 ∨ cb = 1 := by omega
  all_goals
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    all_goals unfold row at e; split_ifs at e <;> (have := Option.some.inj e; first | omega | simp_all)
theorem hz (k : hzOK cb NI ZN H nr t) (hj : j2 ≤ 24) (lo : ∀ i c, mkMin j2 (np cb NI) ZN t (8 * (nr * 2 ^ cb)) i c → mk i c) :
    (nlQ c cb NI ZN H nr inst G o xq mx).HZ (8 * (nr * 2 ^ cb) + 4 + 16) t mk (J1 cb nr) (range j2) := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  have n : (nlQ c cb NI ZN H nr inst G o xq mx).n1 + (nlQ c cb NI ZN H nr inst G o xq mx).n2 = np cb NI := by
    obtain rfl | rfl : cb = 0 ∨ cb = 1 := by omega
    all_goals simp [NL.n1, NL.n2, NL.n0, nlQ, rn, qn, np]
  have : 64 < np cb NI := by unfold np; omega
  have ge : nr ≤ nr * 2 ^ cb := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨fun i _ c l => lo _ _ (.inl l), fun i => ?_, ?_, fun i l => ?_, fun j l => ?_, fun u a u' b y d y' e i p q => ?_, fun x m => ?_, fun i m => ?_, fun x => ?_, fun x l => ⟨⟨_, om16 cantorQ (Nat.pow_lt_pow_right one_lt_two l)⟩, ?_⟩⟩
  · simp only [nlQ]; split_ifs <;> omega
  · simp only [nlQ, if_true]; omega
  · rw [n] at l ⊢; simp only [nlQ]
    exact ⟨by split_ifs <;> omega, fun j _ => lo _ _ (by unfold mkMin; split_ifs <;> omega), fun k _ => by split_ifs <;> omega⟩
  · simp only [nlQ]
    exact ⟨by omega, by omega, lo _ _ (by unfold mkMin; omega), fun _ _ => lo _ _ (by unfold mkMin; omega), fun u a y => ⟨fun e => by have := row_sp a k4 e; omega, fun e => by have := row_sp a k4 e; omega⟩, fun _ _ => by omega⟩
  · have p := row_sp a k4 p; have q := row_sp b k4 q
    simp only [nlQ] at p q
    exact ⟨by omega, (a5_t5.2 y d).symm.trans (Eq.trans (congrArg t5 (by omega)) (a5_t5.2 y' e))⟩
  · simp only [J1, mem_product, mem_image, mem_range] at m
    obtain ⟨⟨a, a1, a2⟩, j, b, e⟩ := m
    have := a5_t5.1 (8 * nr + j) (by omega); rw [e] at this
    refine ⟨?_, this.1, ?_, 8 * (nr * 2 ^ cb) + j, by omega, ?_, lo _ _ ?_⟩ <;> simp only [nlQ, this.2, mkMin, ← a2, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Nat.two_pow_pos cb)]
    · exact (Nat.mul_lt_mul_of_pos_left a1 (by positivity)).trans_le (by rw [show 64 = 2 ^ 6 from rfl, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    exacts [by omega, by rw [row, if_neg (by omega), if_pos (by omega)]; congr 1; omega, by omega]
  · have := mem_range.mp m
    simp only [nlQ, if_true]; exact ⟨by omega, lo _ _ (by unfold mkMin; omega), fun _ _ => by omega⟩
  · obtain ⟨b, hb⟩ := basis8 cantorQ card_Q X_out
    refine ⟨ex0 (b.repr x), Eq.trans ?_ (b.sum_repr x)⟩
    rw [← Fin.sum_univ_eq_sum_range fun j => (nlQ c cb NI ZN H nr inst G o xq mx).xj j * algebraMap F16 Q (ex0 (b.repr x) j)]
    exact sum_congr rfl fun i _ => by rw [hb, Algebra.smul_def, mul_comm, ex0, dif_pos i.2]; rfl
  · show om cbQ (2 ^ x) = cbQ x
    simp [om, Nat.testBit_two_pow, show x < 32 by omega]
theorem rel_tab (k : hzOK cb NI ZN H nr t) {w} (hi : ∀ i c, mk i c → mkAll ZN (8 * (nr * 2 ^ cb)) i c) (col : ∀ c, (∃ k s I, c ∈ (G k s I).map (·.1)) ∨ (o ≤ c ∧ c < o + 16) → c % 256 < 122 + 2 * nr) {W px Ω}
    (R : (nlQ c cb NI ZN H nr inst G o xq mx).Rel ((nlQ c cb NI ZN H nr inst G o xq mx).bits w W) px) (ω : (nlQ c cb NI ZN H nr inst G o xq mx).Om w Ω) :
    (nlQ c cb NI ZN H nr inst G o xq mx).Rel ((nlQ c cb NI ZN H nr inst G o xq mx).bits w ((nlQ c cb NI ZN H nr inst G o xq mx).tab mk W ω)) px := by
  obtain ⟨-, -, -, k4, k5, k6⟩ := k
  have p : ∀ j < 122 + 2 * nr, ∀ i < 64, ∀ y d, ¬ a5 y < 8 * nr → pl j i ≠ (y, d) := fun j a i b y d n e => n (by
    rw [← show _ = y from congrArg Prod.fst e, pl, (a5_t5.1 _ (by omega)).2]; omega)
  have q : ∀ e, e % 256 < 122 + 2 * nr → ∀ J y d, ¬ a5 y < 8 * nr → wf thQ inst e J y d = 0 := fun e a J y d n =>
    sum_eq_zero fun b m => if_neg fun z => p _ a b (mem_range.mp m) y d n (congrArg Prod.snd z).symm
  refine NL.rel_congr (a5 · < 8 * nr) (fun I y d l => ?_) (fun l m k x y d n => ?_) (fun k η I x J y d n => ?_) (fun i l J y d n => by simp only [nlQ]; split; exacts [q _ (col _ (.inr ⟨by omega, by omega⟩)) J y d n, rfl]) R
  · have e : row cb nr (I % 2 ^ cb) (a5 y) = some _ := if_pos l
    have := row_sp (Nat.mod_lt _ (by positivity)) k4 e
    generalize 8 * nr * (I % 2 ^ cb) + a5 y = i at e this
    have u : ∀ x, (nlQ c cb NI ZN H nr inst G o xq mx).tab mk W ω i (ZN + x) = W i (ZN + x) := fun x => by
      rw [NL.tab, dif_neg fun z => by have := hi _ _ z.2.2; unfold mkAll at this; omega, add_zero]
    generalize NL.tab _ mk W ω = V at u
    simp only [NL.bits, NL.sym, NL.sy, nlQ, e, Option.elim_some, trunc, u]
  · simp only [nlQ] at m ⊢
    rw [φ_add (by omega) k x (a := fun _ => false) (b := fun _ => false) (fun j a i b => decide_eq_false fun e => p j (by omega) i b y d n (Sum.inl.inj e)) fun _ _ => rfl, Bool.xor_self]; rfl
  · simp only [nlQ]; split_ifs; swap; rfl
    exact List.sum_eq_zero fun z m => by
      obtain ⟨e, a, rfl⟩ := List.mem_map.mp m
      rw [q _ (col _ (.inl ⟨_, _, _, List.mem_map_of_mem a⟩)) J y d n, mul_zero]
variable (dK : Msg → ℕ → Q) (dG : Msg → ℕ → TowerField.K) (dF : Msg → ℕ → F16) (dU : S → ℕ → F16) (d0 : S → fix Q 64)
/-- THEOREM at the built tables: for every valid table W, offsets U, mask set between the least and the built one, and strategy St. -/
theorem nlZ (k : nlX mx (t * 2 ^ nb) (8 * (nr * 2 ^ cb) + 4 + 16) H (r + 1) As t gq) (m : 8 ≤ c.n ∧ r < c'.n) (hx : mx ≤ 8) (b : 0 < t ∧ t ≤ 32 ∧ nb ≤ 16 ∧ gq ≤ 128 ∧ 16 * H + max r 127 ≤ 2048) (z : hzOK cb NI ZN H nr t)
    (col : ∀ c, (∃ k s I, c ∈ (G k s I).map (·.1)) ∨ (o ≤ c ∧ c < o + 16) → c % 256 < 122 + 2 * nr) (hj : j2 ≤ 24) (lo : ∀ i c, mkMin j2 (np cb NI) ZN t (8 * (nr * 2 ^ cb)) i c → mk i c)
    (hi : ∀ i c, mk i c → mkAll ZN (8 * (nr * 2 ^ cb)) i c) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (eG eF eS px) :
    let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := spQ c c' dK dG dF dU d0 t nb (8 * (nr * 2 ^ cb) + 4 + 16) H r As gq mx k.2.2.1
    ∀ W U, N.Rel (N.bits P.w W) px → ∀ St v, (pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => view St (P.prover N (Q.of 2) px (J1 cb nr) (range j2) (P.wire eG eF eS) (N.tab mk W ω) (U + ex0 ω.2)) = some v) =
      pr fun τ => view St (P.simul N px enc dK (P.wire eG eF eS) (fun x => (finProdFinEquiv.symm x).1) τ) = some v ∧ P.Good N (Q.of 2) px (J1 cb nr) (range j2) (P.wire eG eF eS) fun n => St (v.take n) := fun W U R St v =>
  SP.hide (sp_ok dK dG dF dU d0 k m hx (by
      obtain ⟨-, -, -, a, -, _⟩ := z
      have : nr * 2 ^ cb ≤ nr * 2 ^ 1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos a)
      omega)) rfl (nl_ok m.1 hx ⟨z.2.2.2.1, by have := z.2.2.1; omega⟩)
    (show Q.of 2 ≠ 0 ∧ Q.of 2 ≠ 1 from ⟨fun e => X_out (by rw [e]; exact zero_mem _), fun e => X_out (by rw [e]; exact one_mem _)⟩) hd (hz z hj lo) SP.wire_ok
    (fun _ _ => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)) W U (rel_tab z hi col R) St v
theorem min_all (z : hzOK cb NI ZN H nr t) (d i c) : mkMin j2 (np cb NI) ZN t d i c → mkAll ZN d i c := by unfold hzOK mkMin mkAll at *; omega
/-- the shape (0,26,10,1,193,2347,15; NI 11, kd 1,568, 442 pads); a 27th column; controls -/
example : hzOK 0 11 32 98 39 26 ∧ hzOK 0 11 32 98 39 27 ∧ np 0 11 = 442 ∧ ¬ hzOK 0 11 32 98 39 32 ∧ ¬ hzOK 0 11 32 29 39 26 ∧ ¬ hzOK 1 6 32 98 39 26 := by decide
#print axioms nlZ
end CellTableRel
end TowerProofs
