import Hiding.Code.BodyChecks
import Authority.AuthorityProofs.DeviceBytes
/-! expand is fixed by the free fields of its own output. -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
namespace ByteValidator
open ApprovalWords
attribute [local irreducible] tab le zero symsGo kws wts Gam phiInv
theorem ubs_add (a b f) : ubs (a + b) f = ubs a f ++ ubs b (f <| a + ·) := by simp only [ubs, List.range_add, List.flatMap_append, List.flatMap_map]
theorem wbs_add (a b f) : wbs (a + b) f = wbs a f ++ wbs b (f <| a + ·) := by simp only [wbs, List.range_add, List.flatMap_append, List.flatMap_map]
theorem ubs_mul (w) (f : ℕ → F) : ∀ n, ((List.range n).flatMap fun q => ubs w (f <| w * q + ·)) = ubs (w * n) f
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ubs_mul w f n, Nat.mul_succ, ubs_add]
attribute [local irreducible] List.range ubs wbs
theorem free_eq (R y : V) (pc c1 c2 c0) : AP.free (msg2 R (xp pc c1 y)) (wbs 101 ((xw c2 y c0 (xp pc c1 y))[·]!)) = ubs 1794 (R[·]!) ++ wbs 232 (y[·]!) := by
  have k : ∀ i < 132, let k := i + (i + 15) / 33; k < 136 ∧ k % 34 ≠ 18 ∧ (if k % 34 < 18 then 33 * (k / 34) + k % 34 else 33 * (k / 34) + k % 34 - 1) = i := by decide +kernel
  have p : ∀ i < 132, (xp pc c1 y)[i + (i + 15) / 33]! = y[i]! := fun i l => by
    rw [xp, tab_get _ (k i l).1, if_neg (k i l).2.1, xp0, tab_get _ (k i l).1, if_neg (k i l).2.1, ← apply_ite (y[·]!), (k i l).2.2]
  generalize xp pc c1 y = P at p
  simp only [AP.free, msg2, List.append_assoc]
  rw [List.take_left' (ubs_len 1794 _), wbs_add 132 100, wbs_add 31 69, show ∀ f, (wbs 101 f).take 496 = wbs 31 f from fun f => by rw [wbs_add 31 70, List.take_left' (wbs_len 31 _)],
    show ∀ f, (wbs 101 f).drop 512 = wbs 69 (f <| 32 + ·) from fun f => by rw [wbs_add 32 69, List.drop_left' (wbs_len 32 _)]]
  refine congrArg _ (congrArg₂ _ ?_ (congrArg₂ _ (wbs_congr fun i l => ?_) (wbs_congr fun i l => ?_)))
  · rw [wbs.eq_1 132]
    refine List.flatMap_congr fun i m => ?_
    have := List.mem_range.1 m
    rw [sl, ← List.drop_drop, ← List.append_assoc, List.drop_left' (by simp [ubs_len]), ← sl, wbs.eq_1 136, sl_flat (fun _ => bytes_len _) _ _ (k i this).1, p i this]
  all_goals clear k p
  · rw [xw, tab_get _ (by omega), if_pos l]
  · rw [xw, tab_get _ (by omega), if_neg (by omega), if_neg (by omega), show 131 + (32 + i) = 132 + (31 + i) by omega]
theorem expand_re (A pc c1 c2) {pl : List ℕ} (n : pl.length = 37) (s) : let y := expand A pc c1 c2 pl s; (AP.free y.1 y.2.1).length = 7300 ∧ (∀ q < 37, y.2.2[q]!.length = 354) ∧
    expand A pc c1 c2 pl (AP.free y.1 y.2.1 ++ (List.range 37).flatMap fun q => y.2.2[q]!.take 286) = y := by
  intro y
  have f : AP.free y.1 y.2.1 = _ := free_eq ..
  have c : ∀ q < 37, ∃ d, y.2.2[q]! = ubs (143 + 34) d ∧ ∀ r < 143, d r = (symsGo 5291 (s.drop 7300) #[])[143 * q + r]! := fun q l =>
    ⟨_, by simp only [y, expand]; rw [getElem!_pos _ q (by simpa [n] using l), List.getElem_map, List.getElem_zipIdx, zero_add], fun r u => by
      simp only [xc]; rw [tab_get _ (by omega), if_pos (by omega), tab_get _ (by omega), if_pos u, tab_get _ u]⟩
  refine ⟨by rw [f, List.length_append, ubs_len, wbs_len], fun q l => by obtain ⟨d, e, -⟩ := c q l; rw [e, ubs_len], ?_⟩
  rw [f, List.flatMap_congr fun q m => show _ = ubs 143 fun r => (symsGo 5291 (s.drop 7300) #[])[143 * q + r]! by
    obtain ⟨d, e, k⟩ := c q (List.mem_range.1 m); rw [e, ubs_add, List.take_left' (ubs_len 143 _), ubs_congr k], ubs_mul 143 ((symsGo 5291 (s.drop 7300) #[])[·]!)]
  have sy : ∀ k u t, symsGo k (ubs k ((symsGo k u #[])[·]!) ++ t) #[] = symsGo k u #[] := fun k u t =>
    arr_eq (symsGo_size ..) (symsGo_size ..) fun j l => (syms0 _ (by simpa using l)).trans (sym_ubs _ (by simpa using l) (syms_mem ..))
  have z : ∀ u, (kws u 232).size = 232 := fun u => by unfold kws; simp [words_eq]
  simp only [y, expand]
  rw [List.drop_left' (i := 7300) (by rw [List.length_append, ubs_len, wbs_len]), List.append_assoc, List.drop_left' (ubs_len 1794 _), sy, ← List.append_nil (ubs _ _), sy 5291,
    arr_eq (z _) (z (s.drop 3588)) fun j l => (kws_get _ l).trans (ckw_wbs _ l)]
end ByteValidator
