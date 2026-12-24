import Proofs.TreeGrowth
import LinkProofs.ArchiveFromCalls
/-! Two trees that differ in one leaf. -/
namespace PrimeDesign.CircuitLink.FileCalls
variable {E : Env} {C : Ev → Prop} {c : Cfg}
inductive Tw (E : Env) (C : Ev → Prop) : Nat → W → List W → Prop
  | leaf (x) : Tw E C 0 x [x]
  | node {n a b r l m} : Tw E C n a l → Tw E C n b m → Hs E C .nd [a, b] r → Tw E C (n + 1) r (l ++ m)
theorem Tw.len {n r l} (h : Tw E C n r l) : l.length = 2 ^ n := by
  induction h with
  | leaf => rfl
  | node _ _ _ a b => rw [List.length_append, a, b, Nat.pow_succ]; omega
theorem Tw.cut {n r L} (h : Tw E C (n + 1) r L) : ∃ a b l m, L = l ++ m ∧ Tw E C n a l ∧ Tw E C n b m ∧ Hs E C .nd [a, b] r := by cases h with | node a b c => exact ⟨_, _, _, _, rfl, a, b, c⟩
theorem Tw.one {r L} (h : Tw E C 0 r L) : L = [r] := by cases h; rfl
theorem Tw.det : ∀ {n r s l}, Tw E C n r l → Tw E C n s l → r = s
  | 0, _, _, _, h, k => (List.cons.inj (h.one.symm.trans k.one)).1
  | _ + 1, _, _, _, h, k => by
    obtain ⟨_, _, _, _, rfl, a, b, c⟩ := h.cut
    obtain ⟨_, _, _, _, e, a', b', c'⟩ := k.cut
    obtain ⟨rfl, rfl⟩ := List.append_inj e (a.len.trans a'.len.symm)
    cases a.det a'; cases b.det b'; exact c.2.symm.trans c'.2
theorem void_det {d u v} (h : Ok E C (void c d) u) (k : Ok E C (void c d) v) : u = v := Option.some.inj (h.1.symm.trans k.1)
theorem Tw.void (G : Good E C) {s v} (hv : Ok E C (void c s) v) : ∀ {n r l}, Tw E C n r l → Ok E C (void c (s + n)) r → ∀ x ∈ l, x = v
  | 0, _, _, h, k, x, m => by rw [h.one] at m; cases List.mem_singleton.mp m; exact void_det k hv
  | _ + 1, _, _, h, k, x, m => by
    obtain ⟨_, _, _, _, rfl, a, b, e⟩ := h.cut
    obtain ⟨u, k1, k2⟩ := ok_bind.mp k
    cases (G.hs e (ok_h.mp k2)).2
    exact (List.mem_append.mp m).elim (a.void G hv k1 x) (b.void G hv k1 x)
theorem Tw.all {s v} (hv : Ok E C (PrimeDesign.void c s) v) : ∀ {n r l}, Tw E C n r l → (∀ x ∈ l, x = v) → Ok E C (PrimeDesign.void c (s + n)) r
  | 0, r, _, h, k => by rw [h.one] at k; rw [k r List.mem_cons_self]; exact hv
  | _ + 1, _, _, h, k => by
    obtain ⟨_, _, _, _, rfl, a, b, e⟩ := h.cut
    have a := a.all hv fun x m => k x (List.mem_append_left _ m)
    cases void_det a (b.all hv fun x m => k x (List.mem_append_right _ m))
    exact ok_bind.mpr ⟨_, a, ok_h.mpr e⟩
theorem Tw.halves {n r r' L j v z} (h : Tw E C (n + 1) r L) (k : Tw E C (n + 1) r' (L.set j z)) (hj : L[j]? = some v) : ∃ a a' b l i, Tw E C n a l ∧ Tw E C n a' (l.set i z) ∧
    l[i]? = some v ∧ (Hs E C .nd [a, b] r ∧ Hs E C .nd [a', b] r' ∨ Hs E C .nd [b, a] r ∧ Hs E C .nd [b, a'] r') := by
  obtain ⟨_, _, l, m, rfl, a, b, c⟩ := h.cut
  obtain ⟨_, _, _, _, e, a', b', c'⟩ := k.cut
  rw [List.set_append] at e; rw [List.getElem?_append] at hj
  split at e <;> rename_i t
  · obtain ⟨rfl, rfl⟩ := List.append_inj e (by rw [List.length_set, a.len, a'.len])
    rw [if_pos t] at hj; cases b.det b'; exact ⟨_, _, _, _, _, a, a', hj, .inl ⟨c, c'⟩⟩
  · obtain ⟨rfl, rfl⟩ := List.append_inj e (a.len.trans a'.len.symm)
    rw [if_neg t] at hj; cases a.det a'; exact ⟨_, _, _, _, _, b, b', hj, .inr ⟨c, c'⟩⟩
theorem path_up {x i a b r} {s : List W} (h : Ok E C (path .nd x i s) a) : (Hs E C .nd [a, b] r → Ok E C (path .nd x (i % 2 ^ s.length) (b :: s)) r) ∧
    (Hs E C .nd [b, a] r → Ok E C (path .nd x (2 ^ s.length + i % 2 ^ s.length) (b :: s)) r) := by
  have t := Nat.testBit_lt_two_pow (Nat.mod_lt i (Nat.two_pow_pos s.length))
  refine ⟨fun k => ok_bind.mpr ⟨a, by rw [path_mod (Nat.le_refl _)]; exact h, by rw [t]; exact ok_h.mpr k⟩, fun k => ok_bind.mpr ⟨a, ?_, ?_⟩⟩
  · rw [← path_mod (Nat.le_refl s.length), Nat.add_mod_left, Nat.mod_mod, path_mod (Nat.le_refl _)]; exact h
  · rw [Nat.testBit_two_pow_add_eq, t]; exact ok_h.mpr k
theorem Tw.paths {v z} : ∀ {n r r' L j}, Tw E C n r L → Tw E C n r' (L.set j z) → L[j]? = some v → ∃ i s, List.length s = n ∧ Ok E C (path .nd v i s) r ∧ Ok E C (path .nd z i s) r'
  | 0, _, _, _, j, h, k, hj => by
    cases h.one
    cases j with
    | zero => cases hj; cases k.one; exact ⟨0, [], rfl, ok_pure.mpr rfl, ok_pure.mpr rfl⟩
    | succ j => cases hj
  | _ + 1, _, _, _, _, h, k, hj => by
    obtain ⟨_, _, b, _, _, a, a', hi, e⟩ := h.halves k hj
    obtain ⟨i, s, rfl, p, q⟩ := a.paths a' hi
    rcases e with ⟨c, c'⟩ | ⟨c, c'⟩
    · exact ⟨_, b :: s, rfl, (path_up p).1 c, (path_up q).1 c'⟩
    · exact ⟨_, b :: s, rfl, (path_up p).2 c, (path_up q).2 c'⟩
theorem raise_up {x d n a b r} (h1 : Ok E C (raise c x d n) a) (h2 : Ok E C (void c (d + n)) b) (h3 : Hs E C .nd [a, b] r) : Ok E C (raise c x d (n + 1)) r :=
  ok_bind.mpr ⟨a, h1, ok_bind.mpr ⟨b, h2, ok_h.mpr h3⟩⟩
theorem raise_cut {x d n r} (h : Ok E C (raise c x d (n + 1)) r) : ∃ a b, Ok E C (raise c x d n) a ∧ Ok E C (void c (d + n)) b ∧ Hs E C .nd [a, b] r :=
  let ⟨a, h1, h⟩ := ok_bind.mp h; let ⟨b, h2, h⟩ := ok_bind.mp h; ⟨a, b, h1, h2, ok_h.mp h⟩
/-- If the new tree is empty right of depth d, so is the old one, and the changed leaf lies left. -/
theorem Tw.low (G : Good E C) {s d v z x} (hv : Ok E C (PrimeDesign.void c s) v) (ne : z ≠ v) : ∀ {n r r' L j}, Tw E C (d + n) r L → Tw E C (d + n) r' (L.set j z) → L[j]? = some v →
    Ok E C (raise c x (s + d) n) r' → ∃ q i t, List.length t = d ∧ Ok E C (path .nd v i t) q ∧ Ok E C (path .nd z i t) x ∧ Ok E C (raise c q (s + d) n) r
  | 0, _, _, _, _, h, k, hj, e => by cases ok_pure.mp e; obtain ⟨i, t, a, b, c⟩ := h.paths k hj; exact ⟨_, i, t, a, b, c, ok_pure.mpr rfl⟩
  | n + 1, _, _, _, _, h, k, hj, e => by
    obtain ⟨_, _, _, _, _, a, a', hi, c⟩ := h.halves k hj
    obtain ⟨_, _, e1, e2, e3⟩ := raise_cut e
    rcases c with ⟨c, c'⟩ | ⟨_, c'⟩ <;> cases (G.hs c' e3).2
    · obtain ⟨q, i, t, p1, p2, p3, p4⟩ := a.low G hv ne a' hi e1; exact ⟨q, i, t, p1, p2, p3, raise_up p4 e2 c⟩
    · exact (ne (a'.void G hv (Nat.add_assoc .. ▸ e2) z (List.mem_set (List.getElem?_eq_some_iff.mp hi).1 z))).elim
theorem raise_cmp (G : Good E C) {x q d k} : ∀ {n r}, Ok E C (raise c x d (k + n)) r → Ok E C (raise c q (d + k) n) r → Ok E C (raise c x d k) q
  | 0, _, h, e => by cases ok_pure.mp e; exact h
  | _ + 1, _, h, e => by
    obtain ⟨_, _, h1, _, h3⟩ := raise_cut h
    obtain ⟨_, _, e1, _, e3⟩ := raise_cut e
    cases (G.hs h3 e3).2; exact raise_cmp G h1 e1
theorem raise_void {v} (hv : Ok E C (void c 0) v) : ∀ {n r}, Ok E C (void c n) r → Ok E C (raise c v 0 n) r
  | 0, _, h => ok_pure.mpr (void_det hv h)
  | _ + 1, _, h => let ⟨_, h1, h2⟩ := ok_bind.mp h; raise_up (raise_void hv h1) (by rwa [Nat.zero_add]) (ok_h.mp h2)
/-- Two left descendants of r: the name over one has the other as its tree. -/
theorem root_set (G : Good E C) {k x q d e n r A o} (hd : d ≤ n) (he : e ≤ n) (h0 : Ok E C (top c k d x) A) (h1 : Ok E C (raise c x d (n - d)) r) (h2 : Ok E C (raise c q e (n - e)) r) :
    ∃ b, Ok E C (Sub.root c ⟨d, e, b, []⟩ k [.set A o]) q := by
  simp only [Sub.root, ok_bind, ok_need]
  rcases Nat.le_total d e with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show n - d = j + (n - (d + j)) by omega] at h1
    rw [Nat.min_eq_left h, Nat.sub_self, Nat.add_sub_cancel_left]
    exact ⟨x, x, ok_pure.mpr rfl, A, h0, (), rfl, raise_cmp G h1 h2⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show n - e = j + (n - (e + j)) by omega] at h2
    rw [Nat.min_eq_right h, Nat.sub_self, Nat.add_sub_cancel_left]
    exact ⟨q, x, raise_cmp G h2 h1, A, h0, (), rfl, ok_pure.mpr rfl⟩
end PrimeDesign.CircuitLink.FileCalls
