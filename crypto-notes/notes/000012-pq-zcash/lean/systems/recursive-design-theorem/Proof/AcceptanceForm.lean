import Proof.FileTests
/-! What sat says; the form of what acc shows. -/
set_option linter.deprecated false
namespace ReadStatement.NodeTexts
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider RecursiveGate RecursiveGate.RootCheck GenericNodeText Cn TowerProofs RecursiveVerifier.WholeMessageStep
open DerivationTables (ids)
open CompiledCircuits.FrameRows (v4)
variable {V : Validator} {fl : List ByteArray} {Y : Fl} {κ : W} {i : ℕ} {x : ByteArray} {y : Item} {v : Table} {f : ReadStatement.Cf} {z : Shown}
theorem kd_v {n} (l : n < 512) : (ReadStatement.kd n).1 = n := Nat.mod_eq_of_lt l
theorem limb0 {t} : (∀ l < 3, limb t l = 0) ↔ t = T.zero := ⟨fun h => T.ext (congrArg (·.toBitVec) (h 0 (by omega))) (congrArg (·.toBitVec) (h 1 (by omega))) (congrArg (·.toBitVec) (h 2 (by omega))),
  fun h l _ => by rw [h, limb]; split_ifs <;> rfl⟩
theorem rowsP_iff (κ) {a w} : let G := Y.rg κ; (∀ r ∈ rowsP Y i, r a w = 0) ↔ RowsW (G.s i) (G.kl i) (Gm (G.C i)) (stm a) w := by
  show _ ↔ RowsW ((Y.rg 0).s i) ((Y.rg 0).kl i) (Gm ((Y.rg 0).C i)) _ _
  simp only [rowsP, RowsW, forall_mem_append, forall_mem_flatMap, NodeText.R, forall_mem_map, mem_range, forall_mem_cons, not_mem_nil, false_imp_iff, implies_true, and_true, forall_and, limb0, and_assoc,
    Nat.lt_sub_iff_add_lt, eq_comm (b := T.zero), RowChecker.fadd_eq]
  refine and_congr (forall₂_congr fun _ _ => ?_) (and_congr_left' (forall₄_congr fun _ _ _ _ => ?_))
  · rw [← BitVec.xor_eq_zero_iff]; exact UInt64.toBitVec_inj.symm
  · generalize (_ && _) = p; generalize Bits.ev _ _ = q; cases p <;> cases q <;> decide
variable (n : Noded V) (h : ok (dec fl) = true) (m : i ∈ ids)
include n h m
theorem sat_rows (κ) : let G := (dec fl).rg κ; V.sat fl ⟨y, ReadStatement.kd i, v⟩ ↔ RowsW (G.s i) (G.kl i) (Gm (G.C i)) (stm (y.getD · 0)) (tabA i (v.getD · 0)) := by
  have l := (lits_id i m).1.2.1; have e := kd_v (n := i) (by omega); have d : ∀ j, (3 * j + 1) / 3 = j := by omega
  simp only [Validator.sat, n.2.1 _ _ (e.trans_lt (by omega)), rowsN, okA, h, e, l, m, if_true, forall_mem_map, Nat.mul_mod_right, Nat.mul_add_mod, Nat.mul_div_cancel_left _ three_pos, d]; exact rowsP_iff κ
theorem sat_fold : V.sat fl ⟨y, ReadStatement.kd (66 + i), v⟩ ↔ ∀ p ∈ (DerivationTables.kids (S := shpR) i).zipIdx, let b := fun c => y.getD (16 + 1536 * p.2 + c) 0; (b 0).toNat % 32 ∈ p.1 → ∀ t < 3, res (dec fl) ((b 0).toNat % 32) b t = 0 := by
  have l := (lits_id i m).1.2.1; have e := kd_v (n := 66 + i) (by omega)
  simp only [Validator.sat, n.2.1 _ _ (e.trans_lt (by omega)), rowsN, okA, h, e, Nat.not_lt.2 (Nat.le_add_right 66 i), if_true, if_false, forall_mem_map, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos,
    Nat.add_sub_cancel_left, rowsF, forall_mem_flatMap, NodeText.R, mem_range, ite_eq_right_iff, getElem!_cons_zero]
  refine forall₂_congr fun p _ => ⟨fun k a t l => φ_inj (congrArg iF (limb0.1 fun q u => ?_)), ?_⟩
  · have := k _ a (3 * t + q) (by omega) rfl; rwa [show (3 * t + q) / 3 = t by omega, show (3 * t + q) % 3 = q by omega] at this
  · rintro k _ a q l rfl; rw [k a _ (by omega)]; exact limb0.2 rfl _ (by omega)
omit n h m
theorem acc_sp (a : accN x Y f κ y = some z) : ok Y = true ∧ num y 1 ∈ ids ∧ (num y 0 = 2 ∧ (let t := txt x Y (num y 1); fold Y f κ y t (·.v (en (cf f) (vals y.toArray (16 + 1536 * t.1.2.length)))) = some z) ∨
    num y 0 ≠ 2 ∧ ∃ σ, proof Y f κ y (text x y) (·.v (en (cf f) σ)) = some z) := by
  unfold accN acc at a; split_ifs at a with p q r s; exacts [⟨p, q, .inl ⟨r, a⟩⟩, ⟨p, q, .inr ⟨r, _, a⟩⟩, ⟨p, q, .inr ⟨r, _, a⟩⟩]
theorem acc_kind (a : accN x Y f κ y = some z) : if num y 0 = 2 then z.kind = ReadStatement.kd (66 + num y 1) ∧ z.ds = [] else z.kind = ReadStatement.kd (num y 1) ∧ z.ds ≠ [] := by
  obtain ⟨-, -, ⟨e, a⟩ | ⟨e, _, a⟩⟩ := acc_sp a
  · rw [if_pos e]; cases (Option.ite_none_right_eq_some.1 a).2; exact ⟨rfl, rfl⟩
  · rw [if_neg e]; cases (Option.ite_none_right_eq_some.1 a).2; exact ⟨rfl, by simp [shown]⟩
theorem shown_ctx {i G t} : (shown i G t).ctx.drop 3072 = t := drop_left' (by simp)
theorem acc_said (a : accN x Y f κ y = some z) : ∃ l, z.ctx.drop (if num y 0 = 2 then 0 else 3072) = said f l := by
  obtain ⟨-, -, ⟨e, a⟩ | ⟨e, _, a⟩⟩ := acc_sp a
  · rw [if_pos e]; cases (Option.ite_none_right_eq_some.1 a).2; exact ⟨_, rfl⟩
  · rw [if_neg e]; cases (Option.ite_none_right_eq_some.1 a).2; exact ⟨_, shown_ctx⟩
end ReadStatement.NodeTexts
