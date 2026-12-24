import Join.SealFullKit
/-! A toy permutation of twelve chi rounds that only moves rows, and whose sponge copies a few input bits to its output. -/
open Finset Module
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
/-- Bit i of a string of bytes, least significant first. -/
def bit (s : Str) (i : ℕ) : Bool := (s.getD (i / 8) 0).val.testBit (i % 8)
/-- The first twenty bits of the hash copy bits of the input, at four kinds of length. -/
structure Marks (h : Byte × Str → Wd 64) : Prop where
  tag : ∀ D s j, j < 5 → s.length % 136 = 135 → s.length < 136 * 34 → bit (h (D, s)).1 j = bit s (8 * (s.length - 135) + 1055 + j)
  one : ∀ D s j, j < 5 → s.length = 135 → bit (h (D, s)).1 (5 + j) = bit s (1075 + j) ∧ bit (h (D, s)).1 (10 + j) = bit s (515 + j)
  key : ∀ D s j, j < 5 → s.length = 407 → bit (h (D, s)).1 (15 + j) = bit s (50 + j)
  few : ∀ D s j, j < 5 → s.length % 136 = 135 → s.length < 136 * 4 → bit (h (D, s)).1 (5 + j) = bit s (8 * (s.length - 135) + 1075 + j)
namespace Marked
/-- The row from which row r is filled: one cycle of length 35 and three of length 5. -/
def src (r : ℕ) : ℕ :=
  if r = 0 then 211 else if r = 218 then 0 else if r = 211 then 250 else if r = 1 then 215 else if r = 251 then 1 else if r = 215 then 253
  else if r = 2 then 103 else if r = 254 then 2 else if r = 103 then 256 else if r = 257 then 10 else if r = 3 then 258 else if r = 259 then 3
  else if r = 10 then 259 else if 218 < r ∧ r < 259 then r - 1 else r
def q (r : Fin 320) : Fin 320 := Fin.ofNat 320 (src r)
theorem q35 : ∀ r, q^[35] r = r := by decide +kernel
theorem q_val : ∀ r : Fin 320, (q r).1 = src r := by decide +kernel
theorem chi4 : ∀ x : Fin 5 → F2, ∀ i : Fin 5, FlatLedger.Gate.chi (R := F2) (FlatLedger.Gate.chi (FlatLedger.Gate.chi (FlatLedger.Gate.chi x))) i = x i := by
  have : ∀ a b c d e : ZMod 2, ∀ i : Fin 5, FlatLedger.Gate.chi (R := ZMod 2) (FlatLedger.Gate.chi (FlatLedger.Gate.chi (FlatLedger.Gate.chi ![a, b, c, d, e]))) i =
    ![a, b, c, d, e] i := by
    intro a b c d e i
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases i <;> rfl
  intro x
  have e : x = ![x 0, x 1, x 2, x 3, x 4] := funext fun i => by fin_cases i <;> rfl
  rw [e]; exact this _ _ _ _ _
/-- The linear layer moves whole rows. -/
def lay : FlatLedger.Gate.St (Fin 320) F2 ≃+ FlatLedger.Gate.St (Fin 320) F2 where
  toFun s r := s (q^[3] r)
  invFun s r := s (q^[32] r)
  left_inv s := funext fun r => congrArg s ((Function.iterate_add_apply q 3 32 r).symm.trans (q35 r))
  right_inv s := funext fun r => congrArg s ((Function.iterate_add_apply q 32 3 r).symm.trans (q35 r))
  map_add' _ _ := rfl
theorem run_lay (s : FlatLedger.Gate.St (Fin 320) F2) (n : ℕ) (r) :
    FlatLedger.Gate.run lay.toEquiv 0 s n r = (FlatLedger.Gate.chi (R := F2))^[n] (s (q^[3 * n] r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', mul_add, mul_one, Function.iterate_add_apply q, ← ih]
    exact add_zero (M := ZMod 5 → F2) _
theorem run12 (s : FlatLedger.Gate.St (Fin 320) F2) (r) : FlatLedger.Gate.run lay.toEquiv 0 s 12 r = s (q r) := by
  have c : (FlatLedger.Gate.chi (R := F2))^[4] = id := funext fun x => funext (chi4 x)
  rw [run_lay, show 12 = 4 * 3 from rfl, Function.iterate_mul, c, Function.iterate_id, show 3 * (4 * 3) = 35 + 1 from rfl, Function.iterate_add_apply, q35]
  rfl
def ind (b : Bool) : F2 := cond b 1 0
theorem ind_inj : Function.Injective ind := by decide
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype B] [Fintype K]
  (β : Basis (Fin 16) F2 B) (βK : Basis (Fin 128) F2 K)
/-- Bit n of a state: 1,088 bits of rate, then the capacity. -/
noncomputable def rdb (t : St B K (Fin 68) (Fin 4)) (n : ℕ) : F2 :=
  if n < 1088 then β.repr (t.1 (Fin.ofNat 68 (n / 16))) (Fin.ofNat 16 n) else βK.repr (t.2 (Fin.ofNat 4 ((n - 1088) / 128))) (Fin.ofNat 128 (n - 1088))
/-- A state as rows of five bits. -/
noncomputable def rows : St B K (Fin 68) (Fin 4) →+ FlatLedger.Gate.St (Fin 320) F2 :=
  .mk' (fun t r c => rdb β βK t (5 * r + c.val)) fun s t => by
    funext r c; simp only [rdb, Pi.add_apply]; split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finsupp.add_apply]
theorem rows_at (t) {r j : ℕ} (h : r < 320) (l : j < 5) : rows β βK t ⟨r, h⟩ (⟨j, l⟩ : Fin 5) = rdb β βK t (5 * r + j) := rfl
theorem rows_bij : Function.Bijective (rows β βK) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun s t e => ?_, ?_⟩
  · have k : ∀ n < 1600, rdb β βK s n = rdb β βK t n := fun n l => by
      rw [← Nat.div_add_mod n 5, ← rows_at β βK s (by omega) (Nat.mod_lt _ (by omega)), e, rows_at]
    refine Prod.ext (funext fun a => β.repr.injective (Finsupp.ext fun u => ?_)) (funext fun a => βK.repr.injective (Finsupp.ext fun u => ?_))
    · have := k (16 * a + u) (by omega)
      rwa [rdb, rdb, if_pos (by omega), if_pos (by omega), show Fin.ofNat 68 ((16 * a + u : ℕ) / 16) = a from Fin.ext (by simp only [Fin.val_ofNat]; omega),
        show Fin.ofNat 16 (16 * a + u : ℕ) = u from Fin.ext (by simp only [Fin.val_ofNat]; omega)] at this
    · have := k (1088 + 128 * a + u) (by omega)
      rwa [rdb, rdb, if_neg (by omega), if_neg (by omega),
        show Fin.ofNat 4 ((1088 + 128 * a + u - 1088 : ℕ) / 128) = a from Fin.ext (by simp only [Fin.val_ofNat]; omega),
        show Fin.ofNat 128 (1088 + 128 * a + u - 1088 : ℕ) = u from Fin.ext (by simp only [Fin.val_ofNat]; omega)] at this
  · have b : Fintype.card B = 2 ^ 16 := by rw [Fintype.card_congr β.equivFun.toEquiv]; simp
    have k : Fintype.card K = 2 ^ 128 := by rw [Fintype.card_congr βK.equivFun.toEquiv]; simp
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, b, k, ← pow_mul, ← pow_add]
/-- The toy permutation, for any places in the row. -/
noncomputable def kec {k : ℕ} (ρ : (Fin 320 × ZMod 5) ⊕ Fin 4 ⊕ Unit ↪ Fin k) : Kec B K (Fin 320) (Fin 68) (Fin 4) k :=
  ⟨lay, 0, ρ, (AddEquiv.ofBijective _ (rows_bij β βK)).symm⟩
variable {k : ℕ} (ρ : (Fin 320 × ZMod 5) ⊕ Fin 4 ⊕ Unit ↪ Fin k)
theorem rdb_p (t) {r j : ℕ} (h : r < 320) (l : j < 5) : rdb β βK ((kec β βK ρ).p t) (5 * r + j) = rdb β βK t (5 * src r + j) := by
  have e : rows β βK ((kec β βK ρ).p t) = _ := (AddEquiv.ofBijective _ (rows_bij β βK)).apply_symm_apply _
  rw [← rows_at β βK _ h l, e, ← q_val ⟨r, h⟩]
  exact congrFun (run12 _ _) _
def bits (x : Byte × Byte) (u : Fin 16) : F2 := ind ((x.1.1 + 256 * x.2.1).testBit u)
theorem bits_low (x : Byte × Byte) (u : Fin 16) : bits x u = ind (bit [x.1, x.2] u) := by
  have := Nat.testBit_two_pow_mul_add x.2.1 (b := x.1.1) (i := 8) x.1.2 u
  rw [bits, add_comm, bit]
  refine (congrArg ind this).trans ?_
  split_ifs with c
  · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
  · rw [show u.1 / 8 = 1 by omega, show u.1 % 8 = u - 8 by omega]; rfl
theorem bits_tail (x y : Byte × Byte) : (∀ u : Fin 15, bits x u.succ = bits y u.succ) ↔ x.1.1 / 2 = y.1.1 / 2 ∧ x.2 = y.2 := by
  have : (∀ u : Fin 15, bits x u.succ = bits y u.succ) ↔ (x.1.1 + 256 * x.2.1) / 2 = (y.1.1 + 256 * y.2.1) / 2 := by
    simp only [bits, ind_inj.eq_iff, Fin.val_succ, Nat.testBit_succ]
    refine ⟨fun e => Nat.eq_of_testBit_eq fun i => ?_, fun e u => by rw [e]⟩
    by_cases l : i < 15
    · exact e ⟨i, l⟩
    · have : 2 ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  rw [this, Fin.ext_iff]; omega
theorem bits_bij : Function.Bijective bits := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simp⟩
  have a := (bits_tail x y).1 fun u => congrFun e _
  have b := ind_inj (congrFun e 0)
  simp only [Fin.val_zero, Nat.testBit_zero, decide_eq_decide] at b
  exact Prod.ext (Fin.ext (by omega)) a.2
/-- Two bytes as a symbol, bit by bit. -/
noncomputable def sy : Byte × Byte ≃ B := (Equiv.ofBijective _ bits_bij).trans β.equivFun.symm.toEquiv
theorem sy_repr (x u) : β.repr (sy β x) u = bits x u := congrFun (β.equivFun.apply_symm_apply _) u
theorem sy_zero : sy β (0, 0) = 0 := β.repr.injective (Finsupp.ext fun u => by rw [sy_repr]; simp [bits, ind])
theorem sy_low : ∃ π : B →ₗ[F2] K, Low (sy β) π := by
  refine ⟨(IsScalarTower.toAlgHom F2 B K).toLinearMap ∘ₗ β.equivFun.symm.toLinearMap ∘ₗ (Fin.consLinearEquiv F2 fun _ => F2).toLinearMap ∘ₗ
      .inr F2 F2 _ ∘ₗ LinearMap.funLeft F2 F2 Fin.succ ∘ₗ β.equivFun.toLinearMap, fun x y => ?_⟩
  refine (algebraMap B K).injective.eq_iff.trans (β.equivFun.symm.injective.eq_iff.trans ((Fin.consLinearEquiv F2 fun _ : Fin 16 => F2).injective.eq_iff.trans
    ((LinearMap.inr_injective (R := F2) (M := F2)).eq_iff.trans (funext_iff.trans (Iff.trans ?_ (bits_tail x y))))))
  exact forall_congr' fun u => by rw [← sy_repr β, ← sy_repr β]; rfl
theorem repr_rd : ∀ (s : Str) (n : ℕ), s.length % 2 = 0 → β.repr (rdS (sy β) s (n / 16)) (Fin.ofNat 16 n) = ind (bit s n)
  | [], n, _ => by
    show β.repr 0 _ = ind (Nat.testBit 0 _)
    rw [map_zero, Nat.zero_testBit]; rfl
  | a :: b :: s, n, h => by
    by_cases l : n < 16
    · rw [Nat.div_eq_of_lt l]
      refine (sy_repr β (a, b) _).trans ((bits_low _ _).trans (congrArg ind ?_))
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt l, bit, bit]
      obtain e | e : n / 8 = 0 ∨ n / 8 = 1 := by omega
      all_goals rw [e]; rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp l)
      have := repr_rd s m (by simp only [List.length_cons] at h; omega)
      rw [show (m + 16) / 16 = m / 16 + 1 by omega, show Fin.ofNat 16 (m + 16) = Fin.ofNat 16 m from Fin.ext (by simp), bit,
        show (m + 16) / 8 = m / 8 + 1 + 1 by omega, show (m + 16) % 8 = m % 8 by omega]
      exact this
section
variable (D : Byte) (s : Str)
/-- The state after i blocks. -/
noncomputable def st (i : ℕ) := (blocks (kec β βK ρ).p).abs ((blocks (kec β βK ρ).p).blk (strB (sy β) (D, s))) i
theorem st_zero (n) : rdb β βK (st β βK ρ D s 0) n = 0 := by
  show rdb β βK 0 n = 0
  unfold rdb; split_ifs <;> simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply]
variable {D s} (w : s.length % 136 = 135)
include w
theorem st_succ (i) {r j : ℕ} (h : r < 320) (l : j < 5) : rdb β βK (st β βK ρ D s (i + 1)) (5 * r + j) =
    (if 5 * src r + j < 1088 then ind (bit (s ++ [D + 128]) (1088 * i + (5 * src r + j))) else 0) + rdb β βK (st β βK ρ D s i) (5 * src r + j) := by
  refine (rdb_p β βK ρ _ h l).trans ?_
  generalize 5 * src r + j = n
  unfold rdb
  split_ifs with c
  · rw [← repr_rd β _ _ (by simp; omega), show Fin.ofNat 16 (1088 * i + n) = Fin.ofNat 16 n from Fin.ext (by simp only [Fin.val_ofNat]; omega),
      Prod.fst_add, Pi.add_apply, map_add, Finsupp.add_apply]
    congr 3
    simp only [Sponge.blk, strB, padB_eq_fast, Fast.padB, if_pos w, List.append_nil, rdS, Fin.val_ofNat]
    congr 1; omega
  · rw [Prod.snd_add, zero_add, zero_add]; rfl
theorem out {n : ℕ} (l : n < 512) : ind (bit (hB (sy β) (kec β βK ρ).p (D, s)).1 n) = rdb β βK (st β βK ρ D s (s.length / 136 + 1)) n := by
  rw [← repr_rd β _ _ (by simp), rdb, if_pos (by omega)]
  have := congrFun ((hshB (sy β)).apply_symm_apply ((blocks (kec β βK ρ).p).H (strB (sy β) (D, s)))) ⟨n / 16, by omega⟩
  refine congrArg (fun x => β.repr x (Fin.ofNat 16 n)) (this.trans ?_)
  have e : ((strB (sy β) (D, s)).length - 1) / 68 = s.length / 136 := by simp [strB, padB_eq_fast, Fast.padB, w]; omega
  simp only [Sponge.H, st, e]
  exact congrArg _ (Fin.ext (by simp only [Fin.val_ofNat, Fin.val_castLE]; omega))
omit w in
theorem bit_app {n : ℕ} (t) (l : n / 8 < s.length) : bit (s ++ t) n = bit s n := by rw [bit, List.getD_append _ _ _ _ l, bit]
/-- Rows 218 to 250 fill one after the other. -/
theorem quiet {j : ℕ} (l : j < 5) : ∀ i r, 218 + i ≤ r → r ≤ 250 → rdb β βK (st β βK ρ D s i) (5 * r + j) = 0
  | 0, _, _, _ => st_zero ..
  | i + 1, r, a, b => by
    have e : src r = r - 1 := (by decide : ∀ r : Fin 251, 218 < r.1 → src r = r - 1) ⟨r, by omega⟩ (by dsimp only; omega)
    rw [st_succ β βK ρ w i (by omega) l, e, if_neg (by omega), zero_add]
    exact quiet l i _ (by omega) (by omega)
end
theorem marks : Marks (hB (sy β) (kec β βK ρ).p) where
  tag D s j l w b := ind_inj <| by
    have z : rdb β βK (st β βK ρ D s (s.length / 136)) (5 * 211 + j) = 0 := by
      rcases e : s.length / 136 with _ | i
      · exact st_zero ..
      · rw [st_succ β βK ρ w i (by omega) l, show src 211 = 250 from rfl, if_neg (by omega), zero_add]
        exact quiet β βK ρ w l _ _ (by omega) le_rfl
    have := st_succ β βK ρ w (D := D) (s.length / 136) (r := 0) (by omega) l
    rw [show src 0 = 211 from rfl, z, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, zero_add] at this
    rw [out β βK ρ w (by omega), this]; congr 2; omega
  one D s j l e := by
    have w : s.length % 136 = 135 := by omega
    have a := st_succ β βK ρ w (D := D) 0 (r := 1) (by omega) l
    have b := st_succ β βK ρ w (D := D) 0 (r := 2) (by omega) l
    rw [show src 1 = 215 from rfl, st_zero, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, Nat.zero_add (_ + j)] at a
    rw [show src 2 = 103 from rfl, st_zero, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, Nat.zero_add (_ + j)] at b
    refine ⟨ind_inj ?_, ind_inj ?_⟩ <;> rw [out β βK ρ w (by omega), show s.length / 136 = 0 by omega]
    exacts [a, b]
  key D s j l e := ind_inj <| by
    have w : s.length % 136 = 135 := by omega
    have a := st_succ β βK ρ w (D := D) 0 (r := 257) (by omega) l
    have b := st_succ β βK ρ w (D := D) 1 (r := 258) (by omega) l
    have c := st_succ β βK ρ w (D := D) 2 (r := 3) (by omega) l
    rw [show src 257 = 10 from rfl, st_zero, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, Nat.zero_add (_ + j)] at a
    rw [show src 258 = 257 from rfl, if_neg (by omega), zero_add, a] at b
    rw [show src 3 = 258 from rfl, if_neg (by omega), zero_add, b] at c
    rw [out β βK ρ w (by omega), show s.length / 136 = 2 by omega]
    exact c
  few D s j l w b := ind_inj <| by
    have z : ∀ i r, 251 + i ≤ r → r ≤ 253 → rdb β βK (st β βK ρ D s i) (5 * r + j) = 0 := fun i => by
      induction i with
      | zero => exact fun _ _ _ => st_zero ..
      | succ i ih =>
        intro r a c
        have e : src r = r - 1 := (by decide : ∀ r : Fin 254, 251 < r.1 → src r = r - 1) ⟨r, by omega⟩ (by dsimp only; omega)
        rw [st_succ β βK ρ w i (by omega) l, e, if_neg (by omega), zero_add]
        exact ih _ (by omega) (by omega)
    have y : rdb β βK (st β βK ρ D s (s.length / 136)) (5 * 215 + j) = 0 := by
      rcases e : s.length / 136 with _ | i
      · exact st_zero ..
      · rw [st_succ β βK ρ w i (by omega) l, show src 215 = 253 from rfl, if_neg (by omega), zero_add]
        exact z _ _ (by omega) le_rfl
    have := st_succ β βK ρ w (D := D) (s.length / 136) (r := 1) (by omega) l
    rw [show src 1 = 215 from rfl, y, if_pos (by omega), add_zero, bit_app _ (by omega)] at this
    rw [out β βK ρ w (by omega)]
    refine this.trans ?_
    congr 2; omega
end Marked
/-- The kit of four types exists over a toy permutation whose sponge copies the marked bits. -/
theorem full_marked (A) : ∃ (B K' K1 K E : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K) (_ : Algebra B K)
    (_ : Algebra B K') (_ : Algebra K' K) (_ : IsScalarTower B K' K) (_ : IsScalarTower F2 B K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K)
    (_ : Field K1) (_ : Algebra B K1) (_ : Algebra K1 K) (_ : IsScalarTower B K1 K) (_ : Fintype K1) (_ : Field E) (_ : Algebra E B)
    (_ : Algebra E K) (_ : IsScalarTower E B K) (_ : CharP B 2) (_ : Fintype E)
    (T : Full B K' K1 K (Fin 320) E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)) (π : B →ₗ[F2] K),
    T.A = A ∧ Disjoint T.Pk.A T.Fk.A ∧ Low T.sy π ∧ Marks (hB T.sy T.P.p) ∧ T.P.RC = 0 := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, -, -, a, dj, -⟩ := full_low A
  obtain ⟨e⟩ : Nonempty (Fin 320 ≃ FlatLedger.Gate.KI) := ⟨Fintype.equivOfCardEq (by simp)⟩
  obtain ⟨π, lo⟩ := Marked.sy_low (K := K) T.β
  let ρ := ((e.prodCongr (.refl (ZMod 5))).sumCongr (.refl (Fin 4 ⊕ Unit))).toEmbedding.trans T.P.ρ
  exact ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, ‹_›, ‹_›, _, _, _, _, _, _, ‹_›, _, _, _, _, ‹_›, ‹_›, _,
    {T with P := Marked.kec T.β T.βK ρ, cι := Nat.card_fin _, ρ := ⟨fun _ => T.ρ.1 _, T.ρ.2⟩, sy := Marked.sy T.β, s0 := Marked.sy_zero _},
    π, a, dj, lo, Marked.marks _ _ _, rfl⟩
end LoggedLedger.NarrowNodeRig
#print axioms LoggedLedger.NarrowNodeRig.full_marked
