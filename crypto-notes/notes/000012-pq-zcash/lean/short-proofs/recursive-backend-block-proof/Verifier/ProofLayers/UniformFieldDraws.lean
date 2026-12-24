import Verifier.ProofLayers.BackendTreeRefinement
import Verifier.ProofLayers.RejectionSampling
/-! Field coins, ζ and positions are uniform. -/
open Finset
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists SampledLists.BuiltInstances FieldLiftQuotients
open UniformProbability (Pr Pr_mono)
/-- field elements read off distinct bits -/
theorem Uni.fld {α J : Type} [Fintype J] [DecidableEq J] {s l n} {p : X α} {v : α → J → ℕ → Bool} (u : Uni p n fun a (j : J × Fin s) => v a j.1 j.2) (h : n ≤ 67000000)
    (P : (J → KK s l) → Prop) : Pr (fun y : Co => P fun j => TerminalVerifier.FieldLiftQuotients.ev (rt s l) s (v (p y.xof).1 j)) ≤ Pr P := by
  let e := fun b : Fin s → Bool => TerminalVerifier.FieldLiftQuotients.ev (rt s l) s fun i => if h : i < s then b ⟨i, h⟩ else false
  have b : e.Bijective := (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b z => funext fun i => by simpa using ev_inj z i i.2, by simp [card_KK]⟩
  refine le_trans (Pr_mono fun y z => ?_) ((u.pr h _).trans (Pr_bij (b.comp_left.comp (Equiv.curry J _ _).bijective) P).le)
  convert z using 2; exact ev_congr fun i x => dif_pos x
theorem F.bit_nat (a : F) (j) : a.toNat.testBit j = a.bit j := by rw [F_nat, Nat.testBit_two_pow_mul_add _ (UInt64.toNat_lt _), F.bit_eq]; rfl
theorem uni_rnd (f : GF) [Fact (f.ok = true)] : Uni f.rnd 32 fun a (j : Fin f.s) => a.bit j :=
  have z := GF.sz (f := f)
  uni_f.comp le_rfl (i := fun j => ⟨128 - f.s + j, by omega⟩) (fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))) fun x =>
    ⟨rfl, fun j => by rw [F.bit_nat]; exact (F.bit_shr _ (by omega) _).trans (by rw [z.2.2]; rfl)⟩
theorem last_bal (f : GF) [Fact (f.ok = true)] : ∀ n ≤ 9999, ∀ p, Pr (fun y => p fun i : Fin n => f.i (cns f n y)[i.1]!) ≤ Pr p :=
  fun n h p => by
    have := Uni.fld (n := n * 32) (p := X.many n f.rnd) (v := fun a (i : Fin n) => a[i.1]!.bit) ((uni_rnd f).many n) (by omega) p
    unfold GF.i cns; exact this
theorem zeta_eq (E : Ext) [Fact (E.ok = true)] [DecidableEq E.K.K] : ∀ n x, (zeta E n x).1.map E.K.i = ((X.many n E.K.rnd x).1.toList.map E.K.i).find? (· ∈ Xi E.f.K E.K.K E.D)
  | 0, x => by rw [many_zero]; rfl
  | n + 1, x => by
    have := Ext.deg_iff (E := E) (z := (E.K.rnd x).1) (GF.wf_coin _)
    change ((if E.deg (E.K.rnd x).1 then pure (some (E.K.rnd x).1) else zeta E n : X _) (E.K.rnd x).2).1.map _ = _
    rw [many_cons, List.map_cons, List.find?_cons]; split
    · rw [decide_eq_true (this.1 ‹_›)]; rfl
    · rw [decide_eq_false (mt this.2 ‹_›)]; exact zeta_eq E n _
theorem bal_ok (E : Ext) [Fact (E.ok = true)] {fo : Forest} (h : fo.n ≤ 2 ^ E.f.L) (q) : Bal E fo q := by
  classical
  have z := (Sm.oks (f := E.f)).1.1
  refine ⟨fun a b l p => ?_, fun p => ?_, ?_⟩
  · have u : Uni ((fun x => (x &&& E.f.mask).toUInt32) <$> X.u32) 8 fun a (j : Fin E.f.L) => a.toBitVec.getLsbD j :=
      uni_u32.comp le_rfl (Fin.castLE_injective z.2.1) fun x => ⟨rfl, fun j => ev_inj (Sm.i_msk _) j j.2⟩
    have := (Uni.fld (p := X.many a (E.f.rnd b)) (n := a * (b * 8)) (v := fun y (i : Fin a × Fin b) => (y[i.1.1]!)[i.2.1]!.toBitVec.getLsbD) (((u.many b).many a).comp le_rfl (Equiv.prodAssoc ..).injective fun _ => ⟨rfl, fun _ => rfl⟩)
      (by nlinarith) fun g => p fun i j => g (i, j)).trans (Pr_equiv (Equiv.curry ..) p).le
    unfold Sm.i Sm.tab; exact this
  · refine le_trans (Pr_mono fun y ⟨c, a, b⟩ => ⟨c, ?_, b⟩) ((last_bal E.K 64 (by omega) _).trans (Pr_first _ 64 p))
    obtain ⟨w, _, e, rfl⟩ := Option.pmap_eq_some_iff.1 a
    have := zeta_eq E 64 y.xof; rwa [e, many_ofFn, List.map_ofFn, eq_comm] at this
  · have := draw_pr (q := q) (h.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))) ((Sm.pt_inj (f := E.f)).mono (Set.Iio_subset_Iio h))
    rw [show image _ (range fo.n) = univ.image (xs E fo) by ext; simp [xs, Fin.exists_iff]] at this
    refine fun p => le_trans (Pr_mono fun y ⟨c, a, b⟩ => ⟨c, ?_, b⟩) (this p)
    rw [dQ] at a; split at a <;> cases a; rfl
end TerminalVerifier
#print axioms TerminalVerifier.bal_ok
