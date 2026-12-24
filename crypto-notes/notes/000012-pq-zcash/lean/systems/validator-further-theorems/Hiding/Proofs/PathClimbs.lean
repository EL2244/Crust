import Hiding.Proofs.BodyTests
import Hiding.Proofs.JoinInterface
/-! Paths cut from all leaves climb to their tops; runs with set answers. -/
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace ByteValidator
theorem upTo_tn {lv u s p D} (h : lv p = H (frame 28 0 u)) (e : ∀ l < D, s l = tn 29 lv l (p / 2 ^ l ^^^ 1)) : ∀ l ≤ D, upTo u s p l = tn 29 lv l (p / 2 ^ l)
  | 0, _ => h.symm.trans (congrArg lv (Nat.div_one p).symm)
  | l + 1, m => by
    have := upTo_tn h e l (by omega)
    rw [upTo] at this ⊢
    rw [climb, this, e l m, tn, pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq, pairOf]
    generalize p / 2 ^ l = x
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rw [Nat.xor_one_of_even (even_two_mul y), if_neg (by simp), Nat.mul_div_cancel_left _ two_pos]
    · rw [Nat.xor_one_of_odd (odd_two_mul_add_one y), if_pos (by simp), show (2 * y + 1) / 2 = y by omega]; rfl
theorem shut_len {D} {pl : List ℕ} (n : (pl.map (· / 2 ^ D)).Nodup) (l : ∀ p ∈ pl, p / 2 ^ D < 64) : (shutT D pl).length + pl.length = 64 := by
  have := List.length_eq_length_filter_add (l := List.range 64) (· ∉ pl.map (· / 2 ^ D))
  refine Eq.trans (congrArg _ ((List.length_map (· / 2 ^ D)).symm.trans (((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) n).2 fun a => ?_).length_eq).symm)) this.symm
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_not, and_iff_right_iff_imp]
  exact fun m => let ⟨p, u, v⟩ := List.mem_map.1 m; v ▸ l p u
theorem Opn.top_tn {D lv col path rs} {pl : List ℕ} (h : ∀ q < pl.length, lv pl[q]! = H (frame 28 0 (col q)) ∧ ∀ l < D, path q l = tn 29 lv l (pl[q]! / 2 ^ l ^^^ 1))
    (r : ∀ k < (shutT D pl).length, rs k = tn 29 lv D (shutT D pl)[k]!) {t} (l : t < 64) : (Opn.of D pl col path rs).top t = tn 29 lv D t := by
  refine (tab_get _ l).trans ?_
  split
  · have u := List.idxOf_lt_length_of_mem ‹_›
    have v := List.getElem_idxOf u
    rw [List.length_map] at u
    rw [List.getElem_map, ← getElem!_pos pl] at v
    exact (upTo_tn (h _ u).1 (h _ u).2 D le_rfl).trans (congrArg _ v)
  · have u := List.idxOf_lt_length_of_mem (l := shutT D pl) (List.mem_filter.2 ⟨List.mem_range.2 l, decide_eq_true ‹_›⟩)
    rw [r _ u, getElem!_pos (shutT D pl) _ u, List.getElem_idxOf]
theorem shut_lt {D pl k} (h : k < (shutT D pl).length) : (shutT D pl)[k]! < 64 := by
  rw [getElem!_pos (shutT D pl) _ h]; exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1
theorem filter_rise {n} {o : List ℕ} (s : o.Pairwise (· < ·)) (l : ∀ p ∈ o, p < n) : (List.range n).filter (· ∈ o) = o :=
  ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (s.imp ne_of_lt)).2 fun a => by simpa using l a).eq_of_pairwise (fun _ _ _ _ a b => absurd a b.not_gt)
    (List.pairwise_lt_range.filter _) s
theorem tn_len {lv : ℕ → Str} : ∀ d p, (d = 0 → (lv p).length = 64) → (tn 29 lv d p).length = 64
  | 0, _, h => h rfl
  | _ + 1, _, _ => H_len _
variable {α β γ : Type} {g : Log} {y : α}
theorem chain_ran {a n} {e : Ans → Q α} : ∀ k i f r c p d o, (chainQ a n e k i f r c p d).Ran g y → ∃ z, gbGo g a k i f r c p d o = some z ∧ (Q.ask z.1 n e).Ran g y
  | 0, _, _, _, _, _, _, _, h => ⟨_, rfl, h⟩
  | k + 1, _, _, _, _, _, _, _, ⟨_, u, _, h⟩ => by rw [gbGo, u]; exact chain_ran k _ _ _ _ _ _ _ h
/-- The answer b that the run heard is heard again. -/
theorem call_ran {a ro d n} {e : Ans → Q α} (h : (callQ a ro d n e).Ran g y) : ∃ z b, (gb g a (role ro) d = some z ∧ g z.1 = some b) ∧
    (∀ m ∈ n, (m.u = 1 → Play.clear z.1 b = b) → b = mix m.put b) ∧ (e b).Ran g y ∧ ∀ n (e : Ans → Q β), (callQ a ro d n e).run g = (e b).run g :=
  let ⟨z, u, b, v, w, x⟩ := chain_ran _ _ _ _ _ _ _ [] h; ⟨z, b, ⟨u, v⟩, w, x, fun _ _ => by rw [call_run, show gb _ _ _ _ = _ from u, Option.bind_some, v]; rfl⟩
theorem out_mix (x a : Ans) {n} (h : n ≤ 32704) : (mix (some x) a).out n 1 = x.out n 1 := by
  unfold Ans.out
  rw [List.map_congr_left fun i m => by rw [mix, if_neg fun e => by have := List.mem_range.1 m; have := congrArg Fin.val e; simp at this; omega]]; rfl
theorem Pg.bind_play (f : α → Pg 0 β) (e : β → Q γ) : ∀ t : Pg 0 α, (t.bind f).play (·.u.elim0) e = t.play (·.u.elim0) fun o => (f o).play (·.u.elim0) e
  | .out _ => rfl
  | .ask p k => congrArg (Q.ask p none) (funext fun a => bind_play f e (k a))
  | .press q _ => q.u.elim0
end ByteValidator
