import LinkProofs.FramesHeaders
import LinkTest.LinkSteps
set_option maxRecDepth 8000
namespace PrimeDesign.CircuitLink
attribute [local irreducible] swap
def lm (w : W) (i : Nat) : W := num (w.toNat / 2 ^ (64 * i) % 2 ^ 64)
theorem pk_inv {n : List W} {f l} (h : pk4 n f = some l) (hn : 2 ≤ n.length := by simp) : ∃ w, l = f w ∧ lm w 0 = n[0]! ∧ lm w 1 = n[1]! ∧ lm w 2 = n.getD 2 0 := by
  unfold pk4 at h; split at h
  · rename_i b; cases h
    have k : ∀ a b c : W, a.toNat < 2 ^ 64 → b.toNat < 2 ^ 64 → c.toNat < 2 ^ 64 → let w := w4 (lo a) (lo b) (lo c) 0; lm w 0 = a ∧ lm w 1 = b ∧ lm w 2 = c := fun a b c _ _ _ => by
      refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [lm, num, w4_nat, lo, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (0 : K).toNat = 0 from rfl] <;> omega
    match n, hn, b with
    | [x, u], _, b => exact ⟨_, rfl, k x u 0 (b _ (by simp)) (b _ (by simp)) (by decide)⟩
    | x :: u :: v :: _, _, b => exact ⟨_, rfl, k x u v (b _ (by simp)) (b _ (by simp)) (b _ (by simp))⟩
  · cases h
def unf : Tag → List W → List W
  | .list, [w, r] => [lm w 0 - 1, lm w 1, swap r] | .pol, [w, r, v] => [lm w 0, lm w 1, swap r, swap v] | .sg, [a, m, c, w] => [swap a, swap m, swap c, lm w 0, lm w 1]
  | .kl, [k, r] => [32, k, swap r] | .fee, [c, f, g, v, e, t] => [swap c, f, swap g, (lo v).signExtend 256, e, swap t]
  | .rl, [w, a, b, s, _, _] => [8, lm w 1, lm w 2, swap a, swap b, swap s] | .hd, [_, _, a, Y, _, _] => [15, swap a, swap Y]
  | .yl, l | .s0, l => l | .ez, [f, e, r, a] => [swap f, e, swap r, swap a] | .cm, [r, p, v, s] | .pad, [r, p, v, s] => [swap r, swap p, v, swap s]
  | .nf, [a, e] | .cg, [a, e] | .ep, [a, e] => [swap a, e] | .st, [a, e, n] | .c, [a, e, n] => [swap a, e, swap n]
  | .c0, _ | .em, _ => [] | .ou, [t, r, p, v] => [swap t, swap r, swap p, v] | .fm, [w, r] => [lm w 0, swap r, lm w 2, lm w 1] | _, l => l.map swap
def Inv (t : Tag) (m l : List W) : Prop := (t ∈ tags.tail ∧ l ≠ [] ∧ l.length ≤ 30) ∧ unf t l = m
theorem pl {t m l} (h : (if plain t m.length then some (m.map swap) else none) = some l) : Inv t m l := by
  split at h
  · rename_i e
    cases h
    have p := plain_mem e
    have : unf t (m.map swap) = (m.map swap).map swap ∧ t ∈ tags.tail := by
      have := p.1
      cases t <;> first | exact absurd this (by decide) | exact ⟨rfl, by decide⟩
    exact ⟨⟨this.2, fun z => (by rw [List.map_eq_nil_iff.mp z] at p; cases p.2.1), by rw [List.length_map]; omega⟩, by simp only [this.1, List.map_map, Function.comp_def, swap_swap, List.map_id']⟩
  · cases h
attribute [local irreducible] pk4 plain lm
set_option hygiene false in
macro "fr_go" : tactic => `(tactic| first
    | exact pl h
    | (obtain rfl := Option.some.inj h; exact ⟨⟨by decide, List.cons_ne_nil _ _, by simp⟩, by simp only [unf, swap_swap] <;> rfl⟩)
    | (change pk4 _ _ = _ at h; obtain ⟨w, rfl, h0, h1, h2⟩ := pk_inv h; exact ⟨⟨by decide, List.cons_ne_nil _ _, by simp⟩, by simp [unf, swap_swap, h0, h1, h2]⟩))
theorem lit {t a m l} (h : frame (t, a :: m) = some l) : (t = .kl → a ≠ 32#256 → Inv t (a :: m) l) ∧ (t = .rl → a ≠ 8#256 → Inv t (a :: m) l) ∧ (t = .hd → a ≠ 15#256 → Inv t (a :: m) l) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl e <;> delta frame frame.match_1 at h <;> change @dite _ _ (_) _ _ = _ at h <;> rw [dite_eq_right e] at h <;> exact pl h
theorem frame_inv {u l} (h : frame u = some l) : Inv u.1 u.2 l := by
  obtain ⟨t, m⟩ := u
  show Inv t m l
  cases t <;> first | exact pl h | rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, m⟩⟩⟩⟩⟩⟩⟩
  all_goals first | fr_go | skip
  all_goals first
    | (refine (Decidable.em (a = 32#256)).elim (fun e => ?_) ((lit h).1 rfl); subst e; fr_go)
    | (refine (Decidable.em (a = 8#256)).elim (fun e => ?_) ((lit h).2.1 rfl); subst e; fr_go)
    | (refine (Decidable.em (a = 15#256)).elim (fun e => ?_) ((lit h).2.2 rfl); subst e; fr_go)
    | skip
  change @ite _ _ (_) _ _ = _ at h
  split at h
  · rename_i e; cases h
    exact ⟨⟨by decide, List.cons_ne_nil _ _, by simp⟩, by simp only [unf, swap_swap]; rw [show ∀ v : K, lo (v.setWidth 256) = v from fun v => by simp [lo], ← e]⟩
  · cases h
theorem apart : Apart := fun _ _ h => ⟨(frame_inv h).1.1, (frame_inv h).1.2.1, (frame_inv h).1.2.2, fun _ g => (frame_inv g).2.symm.trans (frame_inv h).2⟩
end PrimeDesign.CircuitLink
