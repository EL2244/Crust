import RecursiveGate.RegistryKey
import RecursiveGate.FastEvaluators
/-! The key binds block file, rows and circuit files, or a collision is named; the test gives the decider's premises. -/
namespace RecursiveGate
open LedgerRules.BackendDecider CompiledCircuits RecursiveVerifier.ProductDecider
def Clash {α β} (f : α → β) (x y : α) : Prop := x ≠ y ∧ f x = f y
theorem flat_inj {α} {n} (p : 0 < n) : ∀ L M : List (List α), (∀ x ∈ L, x.length = n) → (∀ x ∈ M, x.length = n) → L.flatten = M.flatten → L = M
  | [], [], _, _, _ => rfl
  | [], y :: M, _, b, e => by have := congrArg List.length e; have := b y (.head _); simp at *; omega
  | x :: L, [], a, _, e => by have := congrArg List.length e; have := a x (.head _); rw [List.flatten_cons, List.length_append] at *; simp only [List.flatten_nil, List.length_nil] at *; omega
  | x :: L, y :: M, a, b, e => have u := List.append_inj e ((a x (.head _)).trans (b y (.head _)).symm)
    congrArg₂ _ u.1 (flat_inj p L M (fun _ m => a _ (.tail _ m)) (fun _ m => b _ (.tail _ m)) u.2)
theorem flat_par {α β} {n} (p : 0 < n) {f : α → Ws} {g : β → Ws} {A B} (a : ∀ x, (f x).size = n) (b : ∀ x, (g x).size = n) (e : (par f A).flatten = (par g B).flatten) : A.size = B.size ∧ ∀ i (u : i < A.size) (v : i < B.size), f A[i] = g B[i] := by
  rw [par_eq, par_eq, ← Array.toList_inj, Array.toList_flatten, Array.toList_flatten] at e
  have := flat_inj p _ _ (by simp [a]) (by simp [b]) e
  refine ⟨by simpa using congrArg List.length this, fun i u v => ?_⟩
  simpa [u, v] using congrArg (·[i]?) this
theorem hsh_size (x) : (hsh x).size = 4 := by simp [hsh, xof, Out.root, show Array.range 1 = #[0] from rfl]
variable {k k' : ByteArray} {S S' : Array Sp} {W W' : Ws} {s s' : Sp}
theorem fileOk_sp (h : fileOk k W s = true) : (let u := unimg s.id (img k W s); (u.1, u.2.1 ++ rx s.b, u.2.2) = (s.e, s.b, nar k ++ rdg s)) ∧ cOkF s.b (zbE s.e) s.e[0]! = true ∧ (0 < s.id ∧ s.id < 256 ∧ s.r0 ≤ s.r1 ∧ s.r1 < 65536 ∧ s.ch < 65536 ∧ (s.ib = 0 ↔ (rx s.b).size ≠ 0) ∧ s.ib ≤ 8) ∧ capE s.e ≤ 2 ^ s.e[0]! := by
  simp only [fileOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2.2.2.2.2.1⟩
theorem bh_size (x) : (bytes (hsh x)).size = 32 := by
  have := hsh_size x; generalize hsh x = y at this; obtain ⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ := y <;> cases this; simp [bytes, put, List.range_succ]
attribute [local irreducible] unimg img rx hsh bytes nar in
/-- equal images, equal files -/
theorem img_inj (h : fileOk k W s = true) (h' : fileOk k' W' s' = true) (i : s.id = s'.id ∧ s.ib = s'.ib) (e : img k W s = img k' W' s') (c : bytes (hsh (rx s.b)) = bytes (hsh (rx s'.b)) → rx s.b = rx s'.b) : s.e = s'.e ∧ s.b = s'.b ∧ nar k = nar k' := by
  obtain ⟨a, -, p, -⟩ := fileOk_sp h; obtain ⟨b, -, q, -⟩ := fileOk_sp h'; rw [i.1, e] at a; simp only [Prod.mk.injEq] at a b
  have t := congrArg (·.data) (a.2.2.symm.trans b.2.2); simp only [ByteArray.data_append, rdg, ← i.2] at t q
  obtain ⟨u, v⟩ := Array.append_inj' t (by split; exacts [show ByteArray.size _ = ByteArray.size _ by rw [ByteArray.size_append, ByteArray.size_append, bh_size, bh_size], rfl])
  refine ⟨a.1.symm.trans b.1, a.2.1.symm.trans ((congrArg _ ?_).trans b.2.1), ByteArray.ext u⟩
  split at v; exact c (ByteArray.ext (Array.append_inj_left' (by simpa only [ByteArray.data_append] using v) rfl))
  exact (ByteArray.size_eq_zero_iff.1 (by omega)).trans (ByteArray.size_eq_zero_iff.1 (by omega)).symm
theorem regOk_sp (h : regOk k S = true) : blkF k = true ∧ (∀ s ∈ S, fileOk k (wW k) s = true) ∧ 0 < S.size ∧ (S.toList.map (·.id)).Nodup := by
  simp only [regOk, par_eq, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, id] at h
  exact ⟨h.2.1.1.1 none (by simp), fun s m => h.2.1.1.1 (some s) (by simpa), h.2.1.1.2, h.2.1.2⟩
theorem blkF_sp (h : blkF k = true) : blkOk k = true ∧ kOk k = true ∧ (wide k).size = 200 ∧ (cst k).size = 8 ∧ let u := par (unplane (wide k)) #[0, 1, 2]; k = nar k ++ u[0]! ++ u[1]! ++ u[2]! ++ bytes (cst k) := by
  simpa only [blkF, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
/-- THE KEY BINDS: two registries that pass the test under one key are equal, or BLAKE2b collides on their messages, or BLAKE3 on two planes, two images or two regions -/
theorem key_binds (h : regOk k S = true) (h' : regOk k' S' = true) (e : regKeyRegion k S = regKeyRegion k' S') : (k = k' ∧ S = S') ∨ Clash (b2 0x6765727170) (msg k S) (msg k' S') ∨
    (∃ i, ∃ (u : i < (wide k).size) (v : i < (wide k').size), Clash hsh (wide k)[i] (wide k')[i]) ∨ ∃ i, ∃ (u : i < S.size) (v : i < S'.size), Clash hsh (img k (wW k) S[i]) (img k' (wW k') S'[i]) ∨ Clash (bytes <| hsh ·) (rx S[i].b) (rx S'[i].b) := by
  by_contra n; simp only [not_or, not_exists, Clash, not_and', not_not] at n
  obtain ⟨a, f, p, -⟩ := regOk_sp h; obtain ⟨a', f', -⟩ := regOk_sp h'; obtain ⟨-, -, a1, a2, a3⟩ := blkF_sp a; obtain ⟨-, -, b1, b2, b3⟩ := blkF_sp a'
  have z : ∀ {k}, (wide k).size = 200 → (par hsh (wide k)).flatten.size = 800 := fun h => by simp [par_eq, Array.size_flatten, Function.comp_def, hsh_size, Array.map_const', h]
  have m := n.2.1 e; simp only [msg] at m
  obtain ⟨m, r⟩ := Array.append_inj m (by simp only [Array.size_append, wW, z a1, z b1, a2, b2])
  obtain ⟨w, c⟩ := Array.append_inj (Array.append_inj_right m rfl) ((z a1).trans (z b1).symm)
  obtain ⟨w1, w2⟩ := flat_par four_pos hsh_size hsh_size w
  obtain ⟨r1, r2⟩ := flat_par (n := 9) (by omega) (fun _ => by simp [row, hsh_size]) (fun _ => by simp [row, hsh_size]) r
  have t : ∀ i (u : i < S.size) (v : i < S'.size), S[i] = S'[i] ∧ nar k = nar k' := fun i u v => by
    have x := f _ (Array.getElem_mem u); have y := f' _ (Array.getElem_mem v); have d := n.2.2.2 i u v; have q := r2 i u v
    generalize S[i] = s at *; generalize S'[i] = s' at *
    obtain ⟨q, j⟩ := Array.append_inj q (by simp)
    have x1 := (fileOk_sp x).2.2.1; have y1 := (fileOk_sp y).2.2.1
    simp only [List.map_toArray, List.map_cons, List.map_nil, Array.mk.injEq, List.cons.injEq, and_true, ← UInt64.toNat_inj, Nat.toUInt64_eq, UInt64.toNat_ofNat'] at q
    have g := img_inj x y (by omega) (d.1 j) d.2
    refine ⟨?_, g.2.2⟩; cases s; cases s'; simp only [Sp.mk.injEq] at *; exact ⟨by omega, by omega, by omega, by omega, by omega, g.1, g.2.1⟩
  refine n.1 (Array.ext r1 fun i u v => (t i u v).1) ?_
  rw [← Array.ext w1 fun i u v => n.2.2.1 i u v (w2 i u v), ← c, ← (t 0 p (r1 ▸ p)).2] at b3; exact a3.trans b3.symm
theorem files_mem (h : (S.toList.map (·.id)).Nodup) (m : s ∈ S) : files S s.id = s.b := by
  unfold files; cases e : S.find? (·.id = s.id) with
  | none => exact absurd (Array.find?_eq_none.1 e s m) (by simp)
  | some t => exact congrArg Sp.b (List.inj_on_of_nodup_map h (Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some e)) (Array.mem_toList_iff.2 m) (by simpa using Array.find?_some e))
theorem dimB_ge {ib} (m : s ∈ S) (l : s.id < 2 ^ ib) : s.e[0]! ≤ dimB S ib := by
  have : ∀ (L : List Sp) a, let x := L.foldl (fun n s => if s.id < 2 ^ ib then max n s.e[0]! else n) a; a ≤ x ∧ (s ∈ L → s.e[0]! ≤ x) := fun L => by
    induction L with
    | nil => simp
    | cons t L i => intro a; have := i (if t.id < 2 ^ ib then max a t.e[0]! else a); refine ⟨le_trans (by split <;> omega) this.1, fun m => (List.mem_cons.1 m).elim (fun e => le_trans (by subst e; rw [if_pos l]; omega) this.1) this.2⟩
  rw [dimB, ← Array.foldl_toList]; exact (this _ _).2 (Array.mem_toList_iff.2 m)
/-- the premise of decF_ok -/
theorem files_ok (h : regOk k S = true) (ib i) (l : i < 2 ^ ib) : ∃ zb nb, nb ≤ dimB S ib ∧ cOkF (files S i) zb nb = true := by
  unfold files; cases e : S.find? (·.id = i) with
  | none => exact ⟨0, 0, Nat.zero_le _, cOkF_empty⟩
  | some t => have m := Array.mem_of_find?_eq_some e; exact ⟨_, _, dimB_ge m (by have := Array.find?_some e; simp at this; omega), (fileOk_sp ((regOk_sp h).2.1 t m)).2.1⟩
#print axioms key_binds
#print axioms files_ok
end RecursiveGate
