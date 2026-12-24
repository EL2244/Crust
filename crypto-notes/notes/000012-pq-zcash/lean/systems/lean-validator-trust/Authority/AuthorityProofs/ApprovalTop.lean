import Authority.AuthorityProofs.ApprovalColumns
/-! ByteValidator.apV. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs LoggedLedger.ApprovalProof
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.ApprovalWords
open _root_.ByteValidator.Core
attribute [local irreducible] tab ByteValidator.sum wts des rhos lk vk KA nvP ApTab.words apPlaces unit
variable {T : ApTab} {rt m2 m3 : Str} {col : ℕ → Str}
def chkA (T : ApTab) (hm co rt m2 m3 : Str) : Prop := Clear (inner T hm (ckw rt)) kaB xk 68 (pre T (k1 co) (k2 (co.drop 416)) m2 m3)
def keepA (T : ApTab) (hm co m2 m3 : Str) (p : ℕ) (u : Str) : Prop :=
  Fits (inner T hm 0) kaB xk (Xr B16 32) Γ (pre T (k1 co) (k2 (co.drop 416)) m2 m3) (wtB (p + 32)) (colA u)
theorem fits_c {n n' : LoggedLedger.ApprovalProof.Inner B16 F (Fin 135) (Fin 32) (Fin 136) (Fin 4 → F)} (e : n.a = n'.a) {z y u} (h : Fits n kaB xk (Xr B16 32) Γ z y u) :
    Fits n' kaB xk (Xr B16 32) Γ z y u := by unfold Fits LoggedLedger.ApprovalProof.wt at h ⊢; rwa [← e]
theorem two {α : Type} [Inhabited α] (a b : α) : ([] ++ [a] ++ [b])[0]! = a ∧ ([] ++ [a] ++ [b])[1]! = b := ⟨rfl, rfl⟩
theorem k1_app {s : Str} (t) (n : s.length = 416) : k1 (s ++ t) = k1 s := Prod.ext (funext fun i => congrArg (fun s => syB (val s)) (by
  rw [sl, sl, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)])) (funext fun s => ckw_app _ (by omega))
theorem last {hm} (f : ℕ → Str) {z} {c : ℕ → F} (k : Clear (inner T hm c) kaB xk 68 z) : (U Ans).P (fun a => ∀ p ∈ apPlaces (acoin 2 a),
    Fits (inner T hm 0) kaB xk (Xr B16 32) Γ z (wtB (p + 32)) (colA (f p))) ≤ ClaimLayer.Pr (LoggedLedger.ApprovalProof.Acc (inner T hm c) kaB xk (Xr B16 32) Γ 68 pa
      (Draw.spec (N := 2 ^ 32) (l := 37) Draw.shift (by norm_num) (Fin.modNat : Fin (4096 * 16) → Fin 16) 0) z (fun a => colA (f (ixB a - 32))) univ) := by
  obtain ⟨k3, d, e⟩ := law3
  refine le_trans (TapeTheorems.Law.P_mono _ fun a x => ?_) ((d _).trans_eq ((congrArg (· * _) (by norm_num)).trans (one_mul _)))
  refine ⟨trivial, k, (Draw.opens_iff _ _ _ _ _ _).2 fun i => ⟨mem_univ _, ?_⟩⟩
  have : ∀ u v, pa (u, v) = wtB (16 * u.1 + v.1 + 32) := fun _ _ => rfl
  beta_reduce
  rw [this, ixB_eq (by omega), Nat.add_sub_cancel]
  exact fits_c (by simp -implicitDefEqProofs only [ApprovalWords.inner]) (x _ (e a i))
theorem of_op {hm rt : Str} (l : 112 ≤ rt.length) : Op hm (ckw rt) → ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ sl rt 0 112 = lk hm k (vk z) := fun ⟨k, z, a, b, o⟩ =>
  ⟨k, z, a, b, words_inj (n := 7) (sl_len l) (by unfold lk; exact (flat_get _ (fun _ => bytes_len _) 7).1) fun i m => .trans (congrArg phi (by
    rw [sl, List.drop_zero, F.word, F.word, lane_take _ (by omega), lane_take _ (by omega)])) (o i m)⟩
theorem know {hm} (ts : T.test hm) (rt : Str) (f : ℕ → Str) (l : 112 ≤ rt.length) : Core.Safe (8 * mA) (fun _ _ => True) (fun (ms : List Str) as =>
    chkA T hm (acoin 0 as[0]! ++ acoin 1 as[1]!) rt ms[0]! ms[1]! → mA < (U Ans).P (fun a => ∀ p ∈ apPlaces (acoin 2 a),
      keepA T hm (acoin 0 as[0]! ++ acoin 1 as[1]!) ms[0]! ms[1]! p (f p)) → ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ sl rt 0 112 = lk hm k (vk z)) 2 [] [] := by
  refine step0 (knows ts (ckw rt) fun a => colA (f (ixB a - 32))) law1 fun a0 h m2 => ?_
  have n : (acoin 0 a0).length = 416 := out_len _ _ _
  generalize e : acoin 0 a0 = s at h n
  obtain ⟨_, h⟩ := h (pre T (k1 s) 0 m2 []).R (pre T (k1 s) 0 m2 []).y
  refine step0 h law2 fun a1 h m3 => ?_
  rw [Safe]
  simp only [two, e, chkA, keepA, k1_app _ n, List.drop_left' n]
  exact fun c big => of_op l (h (pre T (k1 s) 0 m2 m3).W univ (big.trans_le (last f c))).1
theorem words_ok {hm} (ts : T.test hm) {as m ac : Str} (g) (l : as.length = 180 ∧ m.length = 32 ∧ ac.length = 1454)
    (h : ApAlg ((T.words as m g ac).a2[·]!) (T.words as m g ac).p5 rt m2 m3 col) : chkA T hm (ac.take 1232) rt m2 m3 ∧
    ∀ q < 37, keepA T hm (ac.take 1232) m2 m3 ((apPlaces (ac.drop 1232)).getD q 0) (col q) := by
  have := pieces T g l
  simp only [rs_eq, ths_eq] at this
  generalize T.words as m g ac = W, apPlaces _ = pl, ac.take 1232 = co at h this ⊢
  exact ⟨clear (test_ok ts).1 hm h this.1 this.2.1 this.2.2.1, fun q l => fits (test_ok ts).1 hm h l (this.2.2.2 q l).1 (this.2.2.2 q l).2⟩
end ApprovalWords
theorem apV : ApV := fun T hm ts => ⟨⟨ApprovalWords.chkA T hm, ApprovalWords.keepA T hm, ApprovalWords.know ts, fun _ _ g _ a b c => ⟨ApprovalWords.low T g ⟨a, b, c⟩, fun _ _ _ _ => ApprovalWords.words_ok ts g ⟨a, b, c⟩⟩⟩⟩
end ByteValidator
#print axioms ByteValidator.apV
