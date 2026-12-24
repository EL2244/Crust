import Authority.Planted.Weak
/-! What each mode does NOT read, for every device; Thf at t = 2. -/
namespace ByteValidator.PlantedCases
variable {α : Type} {U : ℕ} (D : Device) (hm z z' tn tn' Y : Str) (L L' : Luck) (q : Req U) (e : List Str → Q α)
theorem blind1 : press D 1 hm z tn Y L q e = press D 1 hm z tn' Y {L' with tk := L.tk, key' := L.key'} q e := by
  simp only [press, Nat.reduceLT, ↓reduceIte, true_or, one_ne_zero]
theorem blind2 : press D 2 hm z tn Y L q e = press D 2 hm z tn' Y {L with tk := L'.tk, leaf := L'.leaf, ans := L'.ans} q e := by
  simp only [press, Nat.reduceLT, ↓reduceIte, true_or, Nat.reduceEqDiff, lt_self_iff_false]
theorem blind3 : press D 3 hm z tn Y L q e = press D 3 hm z tn' Y {L with tk := L'.tk, leaf := L'.leaf} q e := by
  simp only [press, Nat.reduceLT, ↓reduceIte, true_or, Nat.reduceEqDiff, lt_self_iff_false]
/-- Salts of unopened places. -/
theorem blind4 (h : ∀ p ∈ D.places ((L.ans 2).out 222 1), L'.salt (.ofNat _ p) = L.salt (.ofNat _ p)) :
    press D 4 hm z tn Y L q e = press D 4 hm z tn' Y {L with salt := L'.salt} q e := by
  have a : ∀ (f : Str → ℕ → Str) (g : ℕ → Str), ((List.range 1024).map fun p => if p ∈ D.places ((L.ans 2).out 222 1) then f (L.salt (.ofNat _ p)) p else g p) =
      (List.range 1024).map fun p => if p ∈ D.places ((L.ans 2).out 222 1) then f (L'.salt (.ofNat _ p)) p else g p := fun f g =>
    List.map_congr_left fun p _ => ite_congr rfl (fun m => by rw [h p m]) fun _ => rfl
  have b : ∀ f : ℕ → Str, (((List.range 1024).filter (· ∈ D.places ((L.ans 2).out 222 1))).map fun p => (L.salt (.ofNat _ p)).1 ++ f p) =
      ((List.range 1024).filter (· ∈ D.places ((L.ans 2).out 222 1))).map fun p => (L'.salt (.ofNat _ p)).1 ++ f p := fun f =>
    List.map_congr_left fun p m => by rw [h p (of_decide_eq_true (List.mem_filter.mp m).2)]
  simp only [press, Nat.reduceLT, ↓reduceIte, false_or, Nat.reduceEqDiff, lt_self_iff_false, show [416, 816, 222][(2 : Fin 3)] = 222 from rfl]
  rw [a fun s p => H (frame 28 0 (s ++ (D.core z q.k L.sy).1 p)), b]
theorem blind5 : press D 5 hm z tn Y L q e = press D 6 hm z' tn' Y L q e := by
  simp only [press, Nat.reduceLT, ↓reduceIte, false_or, Nat.reduceEqDiff, lt_self_iff_false]
/-- Thf counts places: t = 2, one place of the thief's own, one clean key. -/
theorem two_of (c Y x m) (o : Note) (f : Form) (s : Signed) (a : Acct) (t : a.t = 2) (p : a.pl = fun p => if p = 0 then .raw x else if p = 1 then kp Y else .pad)
    (k : o.ak = H a.akc) (h : f.Shows c 0 o) (e : s.m = m) (C : Str → Str → Prop) : (⟨[o], [], [], [a]⟩ : Claims).Thf c [(f, s)] C ↔ C Y m := by
  constructor
  · rintro ⟨_, i, -, -, -, _, j, -, -, d, l, g⟩
    cases List.mem_singleton.mp i; cases List.mem_singleton.mp j
    have g0 := g 0 (by decide); have g1 := g 1 (by decide)
    simp only [p, kp, ↓reduceIte, one_ne_zero, reduceCtorEq, false_and, exists_false, or_false, false_or] at g0 g1
    rcases g1 with g1 | ⟨_, _, ⟨⟩, y⟩
    · match d, l, g0, g1 with
      | [_], _, g0, g1 => cases (List.mem_singleton.mp g0).trans (List.mem_singleton.mp g1).symm
      | _ :: _ :: _, l, _, _ => simp [t] at l
    · exact e ▸ y
  · refine fun y => ⟨a, .head _, o, .head _, k, _, .head _, 0, h, [0], by simp [t], fun i _ => ?_⟩
    simp only [p]; split
    · exact .inl (by simp [*])
    · split
      · exact .inr (.inr ⟨_, _, rfl, e ▸ y⟩)
      · exact .inr (.inl rfl)
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.blind4
#print axioms ByteValidator.PlantedCases.blind5
#print axioms ByteValidator.PlantedCases.two_of
