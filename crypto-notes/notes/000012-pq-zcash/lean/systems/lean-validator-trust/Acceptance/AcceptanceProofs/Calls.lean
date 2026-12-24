import Acceptance.AcceptanceProofs.Prog
/-! The calls of an item are listed from the device's reply. -/
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator
open ReferenceRows
theorem tn_agree {f g : ℕ → Str} {N} (h : ∀ p < N, f p = g p) : ∀ l j, (j + 1) * 2 ^ l ≤ N → tn 29 f l j = tn 29 g l j
  | 0, j, x => h j (by omega)
  | l + 1, j, x => by
    rw [pow_succ', ← Nat.mul_assoc] at x
    rw [tn, tn, tn_agree h l _ ((Nat.mul_le_mul_right _ (by omega)).trans x), tn_agree h l _ ((Nat.mul_le_mul_right _ (by omega)).trans x)]
theorem strs_sub (e : AS) (pc x) {o : List ℕ} {pl : ℕ → ℕ} (h : ∀ q < 37, pl q ∈ o ∧ pl q < 1024) : e.strs pc x pl ⊆ replyStrs pc x (e.reply o) := by
  have g : ∀ N (t : List Str), (∀ p < N, (e.key :: e.m 1 :: e.m 2 :: (List.range N).map (H ∘ e.cs) ++ t)[3 + p]! = (H ∘ e.cs) p) ∧
      (e.key :: e.m 1 :: e.m 2 :: (List.range N).map (H ∘ e.cs) ++ t).drop (N + 3) = t := fun N t =>
    ⟨fun p l => by rw [Nat.add_comm]; simp [List.getElem?_append_left, l], List.drop_left' (by simp)⟩
  have t := tn_agree (f := fun p => (e.reply o)[3 + p]!) (g 1024 _).1
  have r : rtS pc (fun p => (e.reply o)[3 + p]!) 4 = e.rt pc := congrArg (frame _ _ <| pc ++ ·) (List.flatMap_congr fun j m => t 4 j (by have := List.mem_range.1 m; omega))
  rw [replyStrs, r, show (e.reply o).drop 1027 = _ from (g 1024 _).2]
  iterate 6 refine List.cons_subset_cons _ ?_
  refine mem_rng.2 fun q l => List.forall_mem_cons.2 ⟨List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.2
    ⟨List.mem_range.2 (h q l).2, decide_eq_true (h q l).1⟩))), mem_rng.2 fun d m => List.forall_mem_singleton.2 (List.mem_append_right _
    (List.mem_flatMap.2 ⟨d, List.mem_range.2 m, List.mem_flatMap.2 ⟨pl q / 2 ^ (d + 1), ?_⟩⟩))⟩
  have := (h q l).2
  rw [t, t, List.mem_range]
  · exact ⟨by interval_cases d <;> omega, .head _⟩
  all_goals interval_cases d <;> omega
theorem calls_sub (fl : Files Lib) (i : Item) (b e) : callsOf fl i b e ⊆ callsR fl.tb i.st i.co b (e.reply (apPlaces (i.ac.drop 1232))) := fun z m => by
  refine List.mem_append.2 ((List.mem_append.1 m).imp_right fun m => List.mem_flatMap.2 ((List.mem_flatMap.1 m).imp fun u y =>
    ⟨List.mem_append.2 ((List.mem_append.1 y.1).imp_right fun v => ?_), y.2⟩))
  split at v
  · refine strs_sub e _ _ (fun q l => ?_) v
    have k := ApprovalWords.places_ok (i.ac.drop 1232)
    rw [getElem!_pos (apPlaces _) q (l.trans_eq k.1.symm)]
    exact ⟨List.getElem_mem _, k.2.2 _ (List.getElem_mem _)⟩
  · cases v
theorem prog_reply {fl : Files Lib} {i b e} (ok : fl.Full) (p : i.pair) (h : MadeBy fl i b e) : ∃ In, SealFront.Item0 fl.W fl.x.pair i In 0 ∧
    ∀ m < fl.x.pair.P.ncall, In m ∈ callsR fl.tb i.st i.co b (e.reply (apPlaces (i.ac.drop 1232))) :=
  (prog_calls fl i b e ok p h).imp fun _ x => ⟨x.1, fun m l => calls_sub _ _ _ _ (x.2 m l)⟩
end ByteValidator
#print axioms ByteValidator.prog_reply
