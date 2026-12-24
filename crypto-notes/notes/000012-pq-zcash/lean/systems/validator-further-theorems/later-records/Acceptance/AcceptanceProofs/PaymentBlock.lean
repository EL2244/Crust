import Acceptance.AcceptanceProofs.EmptyBlocks
/-! Reading columns back. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block tq grow shut zid name fmd climb ByteValidator.dig
variable {c : Cfg} {X : Type} {fl : Nets X} {L : ℕ} {g : Log}
section
variable {β : Type} {k n : ℕ} {s : List Str} {z : Option (β × List Str)}
theorem Get {f : Str → Rd β} (a r : Str) (e : s.getD k [] = a ++ r) (l : a.length = n) (h : f a (s.set k r) = z) : (get k n >>= f) s = z := (bind_eq (get_app a r e l)).trans h
theorem Num {f : ℕ → Rd β} (x) {r} (e : s.getD k [] = le n x ++ r) (l : x < 256 ^ n) (h : f x (s.set k r) = z) : (num k n >>= f) s = z := (bind_eq (num_app r e l)).trans h
theorem Leb {f : ℕ → Rd β} (x r) (e : s.getD k [] = lebE 5 x ++ r) (l : x < 2 ^ 27) (h : f x (s.set k r) = z) : (leb k 5 >>= f) s = z := (bind_eq (leb_app r 4 e (by omega))).trans h
theorem Many {f : List Str → Rd β} {w} (l : List Str) (r) (a : k < s.length) (e : s.getD k [] = l.flatten ++ r) (b : l.length = n) (u : ∀ x ∈ l, x.length = w)
    (h : f l (s.set k r) = z) : (many (get k w) n >>= f) s = z := b ▸ (bind_eq (many_get r l a e u)).trans h
theorem nil (a : Str) : a = a ++ [] := (List.append_nil a).symm
end
theorem num0 (k) : num k 0 = pure 0 := funext fun s => by
  rw [num_app (x := 0) _ rfl (by decide)]
  by_cases h : k < s.length <;> simp [pure, StateT.pure, h, List.set_eq_of_length_le, not_lt.1]
theorem parts_eq {α : Type} (t : ℕ → Str → α) (p q : Str) (a0 a1 a2 a3 a4 : Str) (cs) : ([p.length, q.length].mapM fun x => do
    let u ← get 5 (min 20 x); let r ← get 6 (x - 20); pure (t x (r ++ u)) : Rd _) (a0 :: a1 :: a2 :: a3 :: a4 :: (ptl p ++ ptl q) :: (phd p ++ phd q) :: cs) =
    some ([t p.length p, t q.length q], a0 :: a1 :: a2 :: a3 :: a4 :: [] :: [] :: cs) := by
  have l : ∀ p : Str, (ptl p).length = min 20 p.length ∧ (phd p).length = p.length - 20 ∧ phd p ++ ptl p = p := fun p => ⟨by simp [ptl]; omega, by simp [phd], List.take_append_drop _ _⟩
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  exact Get _ _ rfl (l p).1 <| Get _ _ rfl (l p).2.1 <| Get (ptl q) _ (nil _) (l q).1 <| Get (phd q) _ (nil _) (l q).2.1 (by rw [(l p).2.2, (l q).2.2]; rfl)
theorem rlog_eq {sl : Str} (l : sl.length < 2 ^ 27) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Str) : rlog [a0, a1, a2, a3, a4, a5, a6, a7, a8, [1, 0, 0, 0, 0, 1, 1], lebE 5 sl.length ++ sl, []] =
    some ([([0], sl)], [a0, a1, a2, a3, a4, a5, a6, a7, a8, [], [], []]) := by
  refine Leb 1 _ rfl (by decide) <| Get [0, 0] _ rfl rfl <| Leb 0 _ rfl (by decide) ?_
  simp only [many, bind_assoc, pure_bind]
  exact Get [0] _ rfl rfl <| Leb 1 _ rfl (by decide) <| Get [1] [] rfl rfl <| Leb _ sl rfl l <| Get sl _ (nil _) rfl
    (by rw [if_pos ⟨by decide, by decide, .inl trivial, by decide, nil _, rfl⟩]; rfl)
theorem fmd_len (i d) : (fmd i d).length = 32 := by simp [fmd]
theorem climb_len (t p y n) : (climb t p y (n + 1)).length = 64 := by rw [climb, H_len]
theorem core_gen {l fee} {bd rt zd c0 : Str} {as cm ll nf : List Str} (a : l < 2 ^ 32 ∧ fee < 2 ^ 64) (b : [bd, c0, rt, zd].map List.length = [32, 62, 64, 32])
    (u : as.map List.length = [32] ∧ cm.map List.length = [62] ∧ ll.map List.length = [36, 36]) (n : nf.length = (if c.pb l then 2 * 2 else 2) ∧ ∀ y ∈ nf, y.length = 32) :
    let k : Core := ⟨2, 1, l, 0, fee, 0, bd, [], rt, zd, as, c0 :: cm, ll, nf⟩; coreOf c k.enc = k ∧ k.enc.length ≤ 80 * 7 := by
  intro k
  have e : k.enc = le 2 2 ++ (le 2 1 ++ (le 4 l ++ (le 4 0 ++ (bd ++ (le 8 0 ++ (le 8 fee ++ (le 2 0 ++ (as.flatten ++ (cm.flatten ++ (ll.flatten ++
      (c0 ++ (nf.flatten ++ (rt ++ zd))))))))))))) := by
    simp only [k, Core.enc, Core.vb, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil, List.take_succ_cons, List.take_zero, Int.zero_emod,
      (by decide : le 4 (2 + 65536 * 1) = le 2 2 ++ le 2 1)]; rfl
  have f : ∀ {l : List Str} {n w}, l.map List.length = .replicate n w → l.length = n ∧ ∀ y ∈ l, y.length = w := fun h => by simpa using List.eq_replicate_iff.1 h
  simp only [List.map, List.cons.injEq] at b
  have v : nf.map List.length = .replicate nf.length 32 := List.eq_replicate_iff.2 (by simpa using n.2)
  suffices Core.dec c [k.enc] = some (k, [[]]) from ⟨by rw [coreOf, StateT.run', this]; rfl, by rw [e]; simp [u, b, v, n.1]; split <;> omega⟩
  rw [e]
  exact Num 2 rfl (by decide) <| Num 1 rfl (by decide) <| Num _ rfl (by omega) <| Num 0 rfl (by decide) <| Get _ _ rfl b.1 <| Num 0 rfl (by decide) <| Num _ rfl (by omega) <|
    Num 0 rfl (by decide) <| Get [] _ rfl rfl <| Many as _ Nat.one_pos rfl (f (n := 1) u.1).1 (f (n := 1) u.1).2 <| Many cm _ Nat.one_pos rfl (f (n := 1) u.2.1).1 (f (n := 1) u.2.1).2 <|
    Many ll _ Nat.one_pos rfl (f (n := 2) u.2.2).1 (f (n := 2) u.2.2).2 <| Get _ _ rfl b.2.1 <| Many nf _ Nat.one_pos rfl n.1 n.2 <| Get _ _ rfl b.2.2.1 <| Get zd _ (nil _) b.2.2.2.1 rfl
end ByteValidator.LedgerBytes
