import FeeChannel.ListMode
import FeeChannel.LightWallet
/-! The nullifier list: watches tried at place 0 alone give the same record. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : Lst → W)
variable {o P Hs X au vr G dg} {bs : List (Rwf W)} {ms : Ms W} {b : Rwf W} {g : GoF W} {x : It W} {tip : Nat}
local notation "Y" => FeePay.sys o P Hs X au vr
local notation "YL" => FeePay.sysL o P Hs X au vr
theorem filesL (u : (YL).files x b = true) : (Y).files ((Y).key x) b = true := by
  simp only [sysL] at u; split at u
  · exact contains_iff_mem.2 (mem_of_mem_head? (beq_iff_eq.1 (Bool.and_eq_true_iff.1 u).2))
  · exact u
theorem hitL {y} (u : (Y).hit x b = true) (m : y ∈ (Y).next x b) : (YL).hit x b = true := by
  cases x with
  | rcv a g =>
    obtain ⟨_, e, _⟩ := mem_flatMap.1 m
    exact (Option.filter_eq_some_iff.1 (Option.mem_toList.1 e)).2
  | _ => exact u
/-- both modes have ONE record -/
theorem recL {l} : (YL).Rec l bs x ↔ (Y).Rec l bs x :=
  ⟨fun r => by induction r with
    | base m => exact .base m
    | next _ m u v ih => exact .next ih m (Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 u).imp_right filesL)) v,
   fun r => by induction r with
    | base m => exact .base m
    | next _ m u v ih => exact .next ih m (hitL u v) v⟩
theorem tdL (T : Td o P Hs X au vr tip bs ms) : (YL).Tidy tip (base o P X au vr bs ms) bs :=
  ⟨T.born, fun x r b m u => T.above x (recL.1 r) b m (filesL u), fun x r b m b' m' u u' => T.once x (recL.1 r) b m b' m' (filesL u) (filesL u'), T.tip⟩
theorem cover {α} {ys L : List α} {p : α → Bool} (n : ys.Nodup) (s : ∀ y ∈ ys, y ∈ L ∧ p y = true) (l : ys.length = (L.filter p).length) {y} (m : y ∈ L) (e : p y = true) : y ∈ ys :=
  ((subperm_of_subset (l₂ := L.filter p) n fun u v => mem_filter.2 (s u v)).perm_of_length_le (Nat.le_of_eq l.symm)).symm.subset (mem_filter.2 ⟨m, e⟩)
variable (on : ∀ c, P.off c = false) (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E)
include on G0 al
omit on al in
theorem lists_cut {h u} (l : u < h / G) : X.lists o P G (bs.filter (·.1 < h)) u = X.lists o P G bs u := by
  have k (b : Rwf W) (e : (b.1 / G == u) = true) : b.1 < h := Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul G0).1 (beq_iff_eq.1 e ▸ l)) (Nat.div_mul_le_self ..)
  have i : X.ix o (bs.filter (·.1 < h)) = (X.ix o bs).filter (·.1.1 < h) := by
    simp only [ix, filter_flatMap, filter_map, Function.comp_def]
    induction bs with
    | nil => rfl
    | cons b r ih => by_cases e : b.1 < h <;> simp [e, ih]
  simp only [lists, win, i, filter_filter]
  congr 2 <;> exact filter_congr fun b _ => Bool.and_eq_left_iff_imp.2 fun e => decide_eq_true (k _ (by first | exact e | exact (Bool.and_eq_true_iff.1 e).1))
end LedgerRules.ChainCircuits.FeePay
