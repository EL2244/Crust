import MergedToy.MarkedSponge
import Forms.TurboShake
/-! The design's hash is among the sponges of the theorems: with the gates of Keccak-p[1600, 12], and symbols read bit by bit,
h on bytes is TurboSHAKE256 of RFC 9861. -/
open Module
set_option exponentiation.threshold 400
namespace LoggedLedger.NarrowNodeRig.Marked
open TapeTheorems TapeTheorems.NodeRounds LoggedLedger.Frame FlatLedger.Gate Standards.Rfc9861
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype B] [Fintype K]
  (β : Basis (Fin 16) F2 B) (βK : Basis (Fin 128) F2 K)

theorem rdb_add (s t : NodeRounds.St B K (Fin 68) (Fin 4)) (n) : rdb β βK (s + t) n = rdb β βK s n + rdb β βK t n := by
  unfold rdb; split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finsupp.add_apply]
theorem store_load (f) {n} (h : n < 1600) : store (load f) n = f n := by
  rw [store, load, ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
  congr 1; omega
/-- Symbols and packs as a state of Keccak, bit for bit. -/
noncomputable def lanes : NodeRounds.St B K (Fin 68) (Fin 4) ≃+ KS :=
  .ofBijective (AddMonoidHom.mk' (fun t => load (rdb β βK t)) fun s t => funext₂ fun _ _ => rdb_add ..) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun s t e => (rows_bij β βK).1 (funext₂ fun r c => ?_), ?_⟩
    · have l : 5 * r.1 + c.val < 1600 := by have := c.val_lt; omega
      have e : load (rdb β βK s) = load (rdb β βK t) := e
      exact (store_load _ l).symm.trans ((congrArg (store · (5 * r.1 + c.val)) e).trans (store_load _ l))
    · rw [Fintype.card_of_bijective (rows_bij β βK)]; simp [← pow_mul]

open Agree.Keccak (string) in
theorem hB_turbo {k} (ρ : _ ↪ Fin k) (D : Byte) (s : Str) : (hB (sy β) (keccak ρ (lanes β βK).symm).p (D, s)).1 =
    (TurboSHAKE 136 (s.map (BitVec.ofFin (w := 8))) (.ofFin D) 64).toList.map (·.toFin) := by
  set p := (keccak ρ (lanes β βK).symm).p
  have pad : pad 136 (s.map (BitVec.ofFin (w := 8))) (.ofFin D) = (s ++ padB D s.length).map (BitVec.ofFin (w := 8)) := by
    rw [padB, pad_eq, pad_eq, List.drop_left' (by simp), List.map_append, List.map_map, List.length_map, List.length_replicate]
    exact congrArg _ (List.map_id _).symm
  have len : (s ++ padB D s.length).length = 136 * (s.length / 136 + 1) := by
    rw [padB_eq_fast, Fast.padB]; split_ifs <;> simp <;> omega
  have get (t n) (h : n < 1600) : (string (Words.Field.cube (lanes β βK t)))[n] = decide (rdb β βK t n = 1) := by
    rw [show lanes β βK t = load (rdb β βK t) from rfl, getElem_load _ n h, Words.Field.bit]
  have zero (n) : rdb β βK 0 n = 0 := by
    unfold rdb; split_ifs <;> simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply]
  have one : ∀ b, decide (ind b = 1) = b := by decide
  have xor : ∀ a b : F2, decide (a + b = 1) = (decide (b = 1) ^^ decide (a = 1)) := by decide
  have abs (bl) (i) : (List.range i).foldl (fun t k => p ((bl k, 0) + t)) 0 = (blocks p).abs bl i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.range_succ, List.foldl_append, ih]; rfl
  refine List.ext_getElem ((hB ..).2.trans (by simp)) fun i hi _ => ?_
  rw [(hB ..).2] at hi
  rw [List.getElem_map, Vector.getElem_toList]
  refine congrArg BitVec.toFin (?_ : BitVec.ofFin (w := 8) _ = _)
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [Agree.TurboShake.turbo_eq (by omega) (fun t => string (Words.Field.cube (lanes β βK t))) (fun _ => True) (f := p) (zero := 0)
    (add := fun t k => ((blocks p).blk (strB (sy β) (D, s)) k, 0) + t) _ _
    ⟨trivial, Vector.ext fun n h => by rw [get _ _ h, zero, Standards.zeros, Vector.getElem_replicate]; rfl⟩
    (fun t _ => ⟨trivial, ?_⟩) (fun t _ k => ⟨trivial, fun n h => ?_⟩) hi hj]
  · rw [get, Nat.div_eq_of_lt (show i < 136 by omega), Nat.mod_eq_of_lt (show i < 136 by omega), Nat.repeat, abs, List.length_map,
      rdb, if_pos (by omega)]
    have := congrFun ((hshB (sy β)).apply_symm_apply ((blocks p).H (strB (sy β) (D, s)))) ⟨(8 * i + j) / 16, by omega⟩
    have e : ((strB (sy β) (D, s)).length - 1) / 68 = s.length / 136 := by simp only [strB, syms_len, len]; omega
    simp only [Sponge.H, e] at this
    rw [show Fin.ofNat 68 ((8 * i + j) / 16) = (blocks p).oi ⟨(8 * i + j) / 16, (by omega : _ < 32)⟩ from
      Fin.ext (by simp only [Fin.val_ofNat, Fin.val_castLE]; omega), ← this]
    refine Eq.trans ?_ (congrArg (fun a => decide (a = 1)) (repr_rd β (hB (sy β) p (D, s)).1 (8 * i + j) (by rw [(hB ..).2]))).symm
    rw [one, bit, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, List.getD_eq_getElem]; rfl
  · have := keccak_p ρ (lanes β βK).symm (lanes β βK t)
    rw [AddEquiv.symm_apply_apply] at this
    rw [show p t = _ from this, AddEquiv.apply_symm_apply, string_perm (by omega)]
  · rw [get _ _ h, get _ _ h, rdb_add, xor, pad]
    refine congrArg _ ?_
    unfold rdb
    split_ifs with c
    · rw [decide_eq_true (show n / 8 < 136 by omega), Bool.true_and,
        show Fin.ofNat 16 n = Fin.ofNat 16 (1088 * k + n) from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
      refine (congrArg (fun a => decide (β.repr a _ = 1)) ?_).trans
        ((congrArg (fun a => decide (a = 1)) (repr_rd β (s ++ padB D s.length) (1088 * k + n) (by omega))).trans ?_)
      · simp only [Sponge.blk, strB, List.append_nil, rdS, Fin.val_ofNat]
        congr 1; omega
      · rw [one, bit, show (1088 * k + n) / 8 = 136 * k + n / 8 by omega, show (1088 * k + n) % 8 = n % 8 by omega]
        exact (congrArg (BitVec.getLsbD · _) (List.getD_map (f := BitVec.ofFin (w := 8)) _ 0)).symm
    · rw [decide_eq_false (show ¬ n / 8 < 136 by omega), Bool.false_and]
      simp only [Pi.zero_apply, map_zero, Finsupp.zero_apply]; rfl
end LoggedLedger.NarrowNodeRig.Marked
