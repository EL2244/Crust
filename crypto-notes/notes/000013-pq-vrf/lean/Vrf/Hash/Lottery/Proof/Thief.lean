import Vrf.Hash.Lottery.Statement.Thief
import Vrf.Hash.Lottery.Proof.Seen
/-! # A late thief -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook Terms
theorem stolen : Stolen := fun T g seed a β t r π y h => by
  obtain ⟨a1, l1, a2, n, o, c⟩ := (T.verify_iff g).1 h
  have hn := o.1
  by_cases e : π = ChainTree.prove (M := Id) g T.shape seed (T.position (t / T.window) n)
  · refine .inl ((T.claim_iff g).2 ⟨a1, a2, n, T.candidate_congr c fun s v x y _ => ?_, e⟩)
    rw [e, T.shown_input g hn x y, T.hop_secret g seed _ hn (by omega)]
    show _ = ChainTree.output (M := Id) g _ _ _ (ChainTree.secret (M := Id) g _ _ (T.position _ _).1 ((T.position _ _).2 + 1)) _
    rw [x, T.snd_add _ (y.trans_lt hn)]; congr 2
    have : s.spent ≤ n := y; omega
  have b : back g (n - n) π = π := by rw [Nat.sub_self]; rfl
  obtain ⟨u, -, k, x, z⟩ := (ChainTree.meet_root g T.shape (T.position (t / T.window) n) (π := π)
    (π' := ChainTree.prove (M := Id) g T.shape seed (T.position (t / T.window) n)) (l1.trans (siblingsI_length ..).symm)).collides (by
      rw [ChainTree.root_noted, ChainTree.root_noted, ChainTree.root_prove, ← b, T.root_back g hn le_rfl, o.2.1]) e
  exact .inr ⟨n, hn, _, List.mem_append_left _ (T.found_checked g ⟨a1, l1⟩ (T.root_found g o le_rfl (b.symm ▸ x))), _,
    List.mem_append_right _ z, k⟩
theorem exposed : Exposed := fun T g seed pk a β t t' r r' y y' π π' h h' l e => by
  obtain ⟨-, -, n, c, rfl⟩ := (T.claim_iff g).1 h
  obtain ⟨-, -, n', c', rfl⟩ := (T.claim_iff g).1 h'
  have hn : n < T.m := T.candidate_lt c
  have hn' : n' < T.m := T.candidate_lt c'
  have w := T.window_lt t.2; have w' := T.window_lt t'.2
  have f : (T.position (t' / T.window) n').1 = (T.position (t / T.window) n).1 := by
    rw [Fin.ext_iff, T.position_fst w, T.position_fst w']; exact e
  have s : (T.position (t' / T.window) n').2 ≤ (T.position (t / T.window) n).2 := by
    by_contra! s
    have d : t'.val / T.window ≤ t / T.window := Nat.div_le_div_right l
    rcases T.position_le w w' hn hn' f.symm s.le with k | ⟨k, j⟩
    · omega
    · have : n' ≤ n := T.spent_le c c' k.symm l
      rw [k, le_antisymm j this] at s; exact lt_irrefl _ s
  have := (T.position (t / T.window) n).2.2
  rw [Fin.le_def] at s
  refine ⟨(T.position (t / T.window) n).2 - (T.position (t' / T.window) n').2, by omega, Prod.ext ?_ ?_⟩
  · show ChainTree.secret (M := Id) g T.shape seed _ _ = ChainTree.down (M := Id) g _ (ChainTree.secret (M := Id) g T.shape seed _ _)
    rw [f, ← ChainTree.down_secret g T.shape seed _ (k := (T.position (t / T.window) n).2 - (T.position (t' / T.window) n').2) (by omega)]
    congr 2; omega
  · show siblings (M := Id) _ _ _ _ = siblings (M := Id) _ _ _ _
    rw [f]
theorem pick_le (T : Terms) {t n l c} (h : c ∈ T.pick t n l) : t ≤ c.slot := by
  induction l generalizing t n with
  | nil => cases h
  | cons v l ih =>
    cases v with
    | none => exact (Nat.le_succ _).trans (ih h)
    | some y =>
      rw [pick] at h; split_ifs at h
      · exact (List.mem_cons.1 h).elim (fun e => e ▸ le_rfl) fun k => (Nat.le_succ _).trans (ih k)
      · cases h
theorem pick_at (T : Terms) (P : Node → Prop) (t n l v l') : (∃ c ∈ T.pick t n (l ++ v :: l'), c.slot = t + l.length ∧ P c.output) ↔
    n + l.reduceOption.length < T.m ∧ ∃ y ∈ v, P y := by
  induction l generalizing t n with
  | nil =>
    have k {n c} (h : c ∈ T.pick (t + 1) n l') : c.slot ≠ t := by have := pick_le T h; omega
    cases v with
    | none => simpa [pick] using fun c h e => (k h e).elim
    | some y =>
      by_cases m : n < T.m
      · simpa [pick, m] using fun c h e => (k h e).elim
      · simp [pick, m]
  | cons u l ih =>
    cases u with
    | none => simpa [pick, Nat.add_assoc, Nat.add_comm 1] using ih (t + 1) n
    | some y =>
      by_cases m : n < T.m
      · simpa [pick, m, Nat.add_assoc, Nat.add_comm 1] using ih (t + 1) (n + 1)
      · simp only [List.cons_append, pick, if_neg m]; simp; omega
theorem unexposed : Unexposed := fun T r t l l' h => by
  have w := (wins T r).2.2 h
  simp only [pick_at T (T.admits r ·), Nat.zero_add]
  by_cases m : l.reduceOption.length < T.m <;> simp only [m, true_and, false_and, forall_true_left]
  · exact ⟨w.2, w.1⟩
  · have : (0 : ℝ) ≤ r.real := by unfold Rate.real; positivity
    rw [Bias.pr_false _ fun _ => id]; exact ⟨by positivity, nofun⟩
theorem tied : Tied := by
  have l : single.lottery = single.trial.bind fun a => single.trial.map fun b => single.pick 0 0 [a, b] := by
    rw [lottery, trials, show single.slots / single.window = 1 from rfl, show single.window = 2 from rfl]
    simp [List.replicate, PMF.monad_map_eq_map, PMF.map_bind, Bind.bind, Pure.pure, PMF.pure_map]
    rfl
  have c (φ : Option Node → ENNReal) : mean single.trial φ = 2⁻¹ * mean (unif Node) (fun y => φ (some y)) + 2⁻¹ * φ none := mean_coin φ
  constructor <;> rw [Bias.pr_mean, l] <;> simp only [Common.mean_bind, Common.mean_map, c] <;>
    simp [pick, single, Common.ind, Common.mean_const, ENNReal.toReal_add, ENNReal.mul_ne_top] <;> norm_num
end Vrf.Hash.Lottery
