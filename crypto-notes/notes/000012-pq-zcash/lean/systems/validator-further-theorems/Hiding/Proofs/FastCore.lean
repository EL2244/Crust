import Hiding.Proofs.Transforms
import Hiding.Proofs.SixMessages
/-! The fast code computes body and aim. -/
open Finset Polynomial ClaimLayer
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.Mk
open ApprovalWords SealProver Tables
abbrev nz (l : List (ℕ × F)) := l.filter (·.2 != 0)
theorem scat_nz {n l l'} (h : nz l = nz l') : scat n l = scat n l' := by
  have : ∀ (l) (a : V), (nz l).foldl (fun a z => a.modify z.1 (· + z.2)) a = l.foldl (fun a z => a.modify z.1 (· + z.2)) a := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons z l ih =>
      intro a
      rw [nz, List.filter_cons]; split; · exact ih _
      rw [List.foldl_cons, show z.2 = 0 from not_not.1 (mt bne_iff_ne.2 ‹_›), show a.modify z.1 (· + 0) = a from Array.ext (by simp) fun i _ _ => by simp [Array.getElem_modify]]; exact ih _
  rw [scat, scat, ← this, h, this]
theorem nz_over {n f g} (h : ∀ k, nz (f k) = nz (g k)) : nz (ByteValidator.over n f) = nz (ByteValidator.over n g) := by simp only [nz, ByteValidator.over, List.filter_flatMap, h]
theorem nz_map {α : Type} {w : α → F} {f : α → ℕ × F} (h : ∀ z, w z = 0 → (f z).2 = 0) (l : List α) : nz ((l.filter (w · != 0)).map f) = nz (l.map f) := by
  rw [nz, nz, List.filter_map, List.filter_map, List.filter_filter]
  exact congrArg _ (List.filter_congr fun z _ => by by_cases e : w z = 0 <;> simp [e, h z])
theorem nz_scale (w : F) (l) : nz (if w = 0 then [] else scale w l) = nz (scale w l) := by
  split; swap; · rfl
  exact (List.filter_eq_nil_iff.2 (List.forall_mem_map.2 fun _ _ => by simp [*])).symm
theorem tab_map (n) (f : ℕ → F) : (Array.range n).map f = tab n f := Array.map_ofFn
theorem all0 {a : V} (h : a.all (· = 0)) (i : ℕ) : a[i]! = 0 := of_decide_eq_true (all_get h rfl i)
attribute [local irreducible] tab ptab ByteValidator.sum ByteValidator.dot dotAt ubs wbs fit fitF fft pad scat lagWith lagDen Xt geo v0 Tables.cls QW wide m1 m1F rowsF mkLin kws symsGo Tables.colW Tables.cx
variable (T : Tables) (x : Stmt) (b : Bits)
theorem ALF_eq (P u) : ALF T x P u = T.AL P x u := by
  unfold ALF Tables.AL
  extract_lets wl wx wl' wx'
  rw [show wl' = wl from (scat_nz (nz_over fun q => nz_map (fun z e => by rw [Wt.lw, e]; simp) _)).symm, show wx' = wx from (scat_nz (nz_over fun q => nz_map (fun z e => by rw [Wt.L3, e]; simp) _)).symm]
  refine scat_nz ((List.filter_append ..).trans ((congrArg₂ _ (nz_over fun _ => nz_scale ..) ((List.filter_append ..).trans
    ((congrArg₂ _ ?_ (nz_over fun _ => nz_scale ..)).trans (List.filter_append ..).symm))).trans (List.filter_append ..).symm))
  split; swap; · rfl
  refine (List.filter_eq_nil_iff.2 (List.forall_mem_flatMap.2 fun f _ => List.forall_mem_map.2 fun i _ => ?_)).symm
  simp [all0 ‹_› f]
theorem vF_eq (c r s t) : vF T (ptab 1624 (wide b 0)) (fold1 T (rowsF T b) T.pre c r).2.2 (lagWith T.pre.d1 s 32) (lagWith T.pre.d2 t T.m3) = vm T b r s t := (tab_map ..).trans <| tab_congr fun i l => by
  rw [ptab_eq, tab_get _ l, vv, tab_get _ l, ← lsum, lsum_map, sum_eq]
  refine congrArg (· + _) ?_
  simp only [List.filter_map, List.filter_filter, List.map_map, filt_sum]
  refine sum_congr rfl fun j m => ?_
  simp only [Function.comp, fold1, tab_get _ (mem_range.1 m), sum_eq]
  cases cell T j; · simp
  simp only [if_true, (rows_get T b (.inl (mem_range.1 m))).2 _ i l, Bool.and_true, Bool.true_and, bne_iff_ne, mul_sum, mul_ite, mul_zero]
  split
  · exact sum_congr rfl fun _ u => if_congr .rfl ((mul_comm ..).trans (congrArg (· * _) ((tab_get _ ((mem_range.1 u).trans (by decide))).trans (getD0 ..)))) rfl
  · exact (sum_eq_zero fun _ _ => ite_eq_right_iff.2 fun _ => mul_eq_zero_of_right _ (not_not.1 ‹_›)).symm
theorem PhF_eq (Q c r s t) : PhF T x T.pre (ptab 1624 (wide b 0)) Q (fold1 T (rowsF T b) T.pre c r) r s t = Ph T x b Q c r s t := by
  obtain ⟨-, -, -, -, -, g5, g6, g7, -⟩ := T.at_get (T.aw T.pre ⟨#[], #[], c, #[], #[], r, s, t, 0, 0⟩ x)
  unfold PhF Ph
  extract_lets c' Lb Lc u0 u v e W rw A v' e'
  rw [show e' = e from congrArg (fun v : V => tab 1664 fun n => (entIx n).elim 0 (v[·]!)) (vF_eq T b c r s t).symm]
  have w : W = A.WE := scat_nz (nz_over fun q => nz_map (fun z e => by rw [Wt.lw, show u.Lb[z.i]! = 0 from e]; simp) _)
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl
  · rw [dot_eq, sum_eq, ALF_eq]
    exact sum_congr rfl fun n m => by have := mem_range.1 m; rw [g6 _ (by omega), show ((n + 64) % 1664 + 1600) % 1664 = n by omega]; rfl
  · rw [tab_congr g7, tab_congr (g := fun i => W[i / 4]! * c'[64 + i % 4]!) fun i l => (g5 i l).trans (congrArg₂ _ (congrArg (·[i / 4]!) w.symm) (tab_get (n := 4) _ (by omega)))]
    refine ite_eq_right_iff.2 fun z => ?_
    rw [gatesV, sum_eq]
    exact (sum_eq_zero fun i m => by rw [tab_get _ (mem_range.1 m), all0 z, zero_mul, zero_mul]).symm
attribute [local irreducible] PhF Ph fold1 vF vm Tables.pre
theorem msgF_eq (n) : ∀ i, msgF T x b (rowsF T b) T.pre (ptab 1624 (wide b 0)) (QW T b) (fun p => (col T b p).drop 32) n i = msg T x b n i
  | 0 | _ + 7 => by rw [msgF] <;> omega
  | 5 => by rw [msgF, msg, vF_eq]
  | 1 => by rw [msgF, (msg_eq x n).1, m1F_eq]
  | 2 => by rw [msgF, msg, fitF_eq (by omega)]; unfold slab; simp only [PhF_eq]
  | 3 | 4 => by rw [msgF, msg, fitF_eq (by omega)]; simp only [PhF_eq]
  | 6 => by rw [msgF, (msg_eq x n).2.2.2.2.2, fitF_eq (by omega), m1F_eq]; unfold zv; with_reducible rfl
theorem shownF_eq : shownF T x b = (fun p => (col T b p).drop 32, fun s => msg T x b (T.cn s)) := by
  unfold shownF
  extract_lets A E cl P N Q
  have e : cl = fun p => (col T b p).drop 32 := funext fun p => ite_eq_right_iff.2 fun h => by
    rw [col, List.drop_left' (zero_len _), ubs]
    refine List.flatMap_congr fun j m => ?_
    simp only [E, A]
    rw [ptab_eq, tab_get _ (List.mem_range.1 m), (rows_get T b (.inr (List.mem_range.1 m))).1, tab_get _ (by omega), get_map _ (by exact (Nat.mod_lt p (by decide)).trans_eq (fft_get 13 (p / 8192) _ (by omega)).1.symm),
      fft_pad (by omega) _ (by omega) (by omega), Nat.div_add_mod, eval_nvP, sum_eq]
    exact congrArg (le 2 <| F.toNat <| phiInv ·) (sum_congr rfl fun i u => by rw [Xt_get _ _ (by have := mem_range.1 u; omega), one_mul])
  exact Prod.ext e (funext₂ fun s i => e ▸ msgF_eq T x b _ i)
theorem bodyF_eq : bodyF T x b = body T x b := by rw [bodyF, shownF_eq]; rfl
theorem bitsS_eq (X) : bitsS T X = T.bits X := funext₃ fun j c i => by simp only [bitsS, Tables.bits, cellOf, cell, Array.getElem!_eq_getD]; rfl
theorem aimF_eq (po n) : aimF T x po n = aim T x po n := by
  simp only [aimF, aim, grid, sum_eq]
  exact congrArg _ (sum_congr rfl fun a m => by rw [ptab_eq, tab_get _ (mem_range.1 m), slab]; simp only [PhF_eq, sum_eq])
theorem coreF_eq : coreF = coreB := by unfold coreF coreB; simp only [bodyF_eq, bitsS_eq]
theorem simF_eq : simF = simB := by unfold simF simB; simp only [bodyF_eq, aimF_eq]
end ByteValidator.Mk
#print axioms ByteValidator.Mk.coreF_eq
#print axioms ByteValidator.Mk.simF_eq
