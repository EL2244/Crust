import CommitFirst.NamedFirstBytes
/-! Time: what a log names stays; the early data are read off the calls before the call that gives the first row coin, and the squeezes of two states there. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
variable {S : Tm → Prop} {h : Hs} {β : Type} {lane : ℕ}
theorem Good.suf {L0} : ∀ L, Good S (L ++ L0) → Good S L0 ∧ ∀ d ∈ names L0, unf (L ++ L0) d = unf L0 d
  | [], g => ⟨g, fun _ _ => rfl⟩
  | e :: L, g => (Good.suf L g.1).imp_right fun k d m => (if_neg fun c : e.2.1.d = d => g.2.1 (by rw [c]; simp only [names, List.flatMap_cons, List.append_eq, List.flatMap_append, List.mem_append] at m ⊢; exact .inr (.inr m))).trans (k d m)
theorem lg_suf : ∀ (h : Hs) L, ∃ L1, lgOf h L = L1 ++ L ∧ ∀ e ∈ L1, e.1 ∈ h.map (·.1)
  | [], _ => ⟨[], rfl, nofun⟩
  | e :: h, L => by
    rw [lgOf, List.foldl_cons]; split
    · exact (lg_suf h L).imp fun _ k => ⟨k.1, fun x y => .tail _ (k.2 x y)⟩
    · obtain ⟨L1, a, b⟩ := lg_suf h ((e.1, e.2, default) :: L)
      exact ⟨L1 ++ [(e.1, e.2, default)], a.trans (List.append_assoc L1 [_] L).symm, List.forall_mem_append.2 ⟨fun x y => .tail _ (b x y), by simp⟩⟩
/-- **names keep their terms** -/
theorem time_names {h0 h1 : Hs} (g : Good S (lgOf (h0 ++ h1) [])) : ∀ d ∈ names (lgOf h0 []), unf (lgOf (h0 ++ h1) []) d = unf (lgOf h0 []) d := by
  obtain ⟨L1, a, -⟩ := lg_suf h1 (lgOf h0 [])
  rw [show lgOf (h0 ++ h1) [] = _ from List.foldl_append.trans a] at g ⊢; exact (Good.suf _ g).2
theorem first_at {z} : ∀ {h : Hs}, z ∈ h.map (·.1) → ∃ h0 h1, h = h0 ++ (z, Gh h z) :: h1 ∧ z ∉ h0.map (·.1)
  | e :: h, m => by
    by_cases y : z = e.1
    · exact ⟨[], h, by simp [y, Gh, List.lookup], nofun⟩
    · obtain ⟨h0, h1, a, b⟩ := first_at ((List.mem_cons.1 m).resolve_left y)
      exact ⟨e :: h0, h1, by rw [show Gh (e :: h) z = Gh h z by simp [Gh, List.lookup, beq_false_of_ne y], List.cons_append, ← a], by simpa [y] using b⟩
/-- the call z over the log L, before its answer -/
def pre (L : Lg) (z : In) (c : Cell := default) : Tm := .node z c (unf L z.cv) (unf L z.l) (unf L z.r)
theorem at_call (g : Good S (lgOf h [])) {z} (m : z ∈ h.map (·.1)) (n : ¬ z.sq) : unf (lgOf h []) (Gh h z).d = pre (lgOf h []) z (Gh h z, default) ∧
    ∃ h0 h1, h = h0 ++ (z, Gh h z) :: h1 ∧ z ∉ h0.map (·.1) ∧ pre (lgOf h []) z = pre (lgOf h0 []) z := by
  obtain ⟨h0, h1, a, b⟩ := first_at m
  obtain ⟨L0, c, d⟩ := lg_suf h0 []
  obtain ⟨L1, e, -⟩ := lg_suf h1 ((z, Gh h z, default) :: lgOf h0 [])
  have q : lgOf h [] = L1 ++ (z, Gh h z, default) :: lgOf h0 [] := by
    rw [← e]; conv_lhs => rw [a]
    rw [lgOf, List.foldl_append, List.foldl_cons, if_neg (not_or.2 ⟨n, fun x => ?_⟩)]; rfl
    obtain ⟨y, u, rfl⟩ := List.mem_map.1 x; exact b (d y (by rw [← List.append_nil L0, ← c]; exact u))
  refine ⟨g.unf_eq (z, Gh h z, default) (by simp [q]), h0, h1, a, b, ?_⟩
  rw [q] at g ⊢; have := Good.suf _ g
  have k : ∀ d ∈ [z.cv, z.l, z.r], unf (L1 ++ _) d = unf (lgOf h0 []) d := fun d x => (this.2 d (List.mem_append_left _ x)).trans
    (if_neg fun c : (Gh h z).d = d => this.1.2.1 (List.mem_append_left _ (c ▸ x)))
  rw [pre, k _ (by simp), k _ (by simp), k _ (by simp)]; rfl
def Tm.par : Tm → Tm | .leaf => .leaf | .node _ _ a _ _ => a
def Tm.top : Tm → List (D4 × Tm) | .leaf => [] | .node z _ _ l r => [(z.l, l), (z.r, r)]
def Tm.out : Tm → Out | .leaf => default | .node _ c .. => c.1
def Tm.back (t : Tm) : ℕ → Tm | 0 => t | n + 1 => (t.back n).par
def Tm.wins (t : Tm) : ℕ → List (D4 × Tm) | 0 => [] | n + 1 => (t.back n).top ++ t.wins n
theorem pre_any (L z c) : ∀ n, (pre L z c).back (n + 1) = (pre L z).back (n + 1) ∧ (pre L z c).wins (n + 1) = (pre L z).wins (n + 1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by have := pre_any L z c n; rw [Tm.back, Tm.wins, this.1, this.2]; exact ⟨rfl, rfl⟩
theorem walk_on (g : Good S (lgOf h [])) {k : Out → OP β} : ∀ l o, (∀ b ∈ l, ¬ sqT b.1) → (walk k l o).On h → let y := wk (Gh h) l o; let T := unf (lgOf h []) y.d
    (k y).On h ∧ T.back l.length = unf (lgOf h []) o.d ∧ T.wins l.length = wn (lgOf h []) l ∧ (l ≠ [] → ∃ z ∈ h.map (·.1), ¬ z.sq ∧ Gh h z = y)
  | [], _, _, u => ⟨u, rfl, rfl, fun n => (n rfl).elim⟩
  | b :: l, o, n, u => by
    obtain ⟨p, q, r, t⟩ := walk_on g l _ (fun b x => n b (.tail _ x)) u.2
    have s := fun x : In.sq ⟨b.1, o.d, b.2.1, b.2.2⟩ => n b (.head _) x.1
    rw [(at_call g u.1 s).1] at q
    refine ⟨p, congrArg Tm.par q, congrArg₂ (·.top ++ ·) q r, fun _ => ?_⟩
    cases l; exacts [⟨_, u.1, s, rfl⟩, t nofun]
theorem sqz_on {st} {k : List Out → OP β} : ∀ l a, (sqz st k l a).On h → ∃ q, (k q).On h
  | [], _, u => ⟨_, u⟩ | _ :: l, _, u => sqz_on l _ u.2
def Tm.msg (t : Tm) (r : Rs) : Ln := flat ((t.wins (2 * r.k)).map (·.1)) r.w
def Tm.nm (t : Tm) (r : Rs) (j : ℕ) : Tm := ((t.wins (2 * r.k)).map (·.2)).getD j .leaf
def Tm.coins (t : Tm) (G : In → Out) (lane : ℕ) (r : Rs) (s : ℕ) : A := ByteVerifier.coins r t.out ((r.tags lane s).map fun x => G ⟨x, t.out.d, fil 0, fil 8⟩)
theorem round_on (g : Good S (lgOf h [])) {k : _ → OP β} {r m nn l s st a b} (u : (chain lane k (⟨r, m, nn⟩ :: l) s st a).On h) (x : b ∈ chP (Gh h) lane (⟨r, m, nn⟩ :: l) s st) :
    ∃ z ∈ h.map (·.1), ¬ z.sq ∧ let T := unf (lgOf h []) (Gh h z).d
      T.back (2 * r.k) = unf (lgOf h []) st ∧ T.msg r = pad m r.w ∧ T.nm r = nmOf (lgOf h []) r m ∧
      ∃ b' ∈ chP (Gh h) lane l (s + r.k) (Gh h z).d, b = ((Gh h z).d, T.coins (Gh h) lane r (s + r.k)) :: b' ∧ ∃ a', (chain lane k l (s + r.k) (Gh h z).d a').On h := by
  have kp := k_pos r
  have n : (r.blks lane s m nn).length = 2 * r.k := by simp [Rs.blks]
  obtain ⟨p, q, w, t⟩ := walk_on g _ _ (by simp only [Rs.blks, List.forall_mem_map, tg_sq]; omega) u
  obtain ⟨z, z1, z2, z3⟩ := t fun e => by rw [e] at n; simp at n; omega
  rw [chP] at x; dsimp only at x p q w; rw [← z3] at x p q w; split at x; swap; · cases x
  rename_i lo; rw [if_pos lo] at p; rw [n] at q w
  replace x := Option.map_eq_some_iff.1 x; obtain ⟨b, x, rfl⟩ := x
  obtain ⟨_, p⟩ := sqz_on _ _ p
  have e : ((r.blks lane s m nn).flatMap fun b => [b.2.1, b.2.2]) = (List.range (4 * r.k)).map fun j => d4 (pad m (16 * r.k)) (4 * j) := by
    rw [Rs.blks, List.flatMap_map]; exact (pairs (d4 _) 0 _).trans (by rw [← mul_assoc]; rfl)
  refine ⟨z, z1, z2, q, ?_, ?_, b, x, by rw [(at_call g z1 z2).1]; rfl, _, p⟩
  · simp only [Tm.msg, w, wn, e, List.map_map, Function.comp_def]; exact flat_eq m (by omega) (by omega)
  · funext j; by_cases y : j < 4 * r.k <;> simp [Tm.nm, w, wn, e, nmOf, y]
/-- the early data read off the term of the call that ends round 2; G is read at squeezes of the states after rounds 0 and 1 only -/
noncomputable def earlyOf (s : Sh) (G : In → Out) (T : Tm) : Early E s := let r0 := s.rounds[0]!; let r1 := s.rounds[1]!; let r2 := s.rounds[2]!
  let T1 := T.back (2 * r2.k); let T0 := T1.back (2 * r1.k)
  (dTb toE 1 s.d _ _ (T0.nm r0), dPin _ (T0.coins G s.lane r0 (0 + r0.k)), dTb toE 0 s.d2 _ _ (T1.nm r1), dPin _ (T1.coins G s.lane r1 (0 + r0.k + r1.k)), fun j => mL (T.msg r2) j)
/-- **First.**  z is first asked after h0; its answer is the state after y^E and gives row coin 0 (the others are keyed by it or follow it) -/
theorem early_first (g : Good S (lgOf h [])) {s : Sh} {c f R a} (u : (check s c f R).On h) (x : a ∈ chP (Gh h) s.lane (msgs s R) 0 c) : let τ := trOf s (lgOf h []) R a
    ∃ h0 z o h1, h = h0 ++ (z, o) :: h1 ∧ z ∉ h0.map (·.1) ∧ a[2]!.1 = o.d ∧ τ.1.c 2 0 = o.f 2 ∧ early toE s τ = earlyOf s (Gh h) (pre (lgOf h0 []) z) := by
  obtain ⟨l, n0, n1, n2, e⟩ : ∃ l n0 n1 n2, msgs s R = ⟨s.rounds[0]!, pad R.M[0]! s.rounds[0]!.w, n0⟩ :: ⟨s.rounds[1]!, pad R.M[1]! s.rounds[1]!.w, n1⟩ ::
      ⟨s.rounds[2]!, pad R.M[2]! s.rounds[2]!.w, n2⟩ :: l := by simp [msgs, Sh.rounds]
  have u : (chain s.lane .ret (msgs s R) 0 c []).On h := on_bind _ (by rw [chain_bind]; rw [check] at u; exact u)
  simp only [early, earlyOf, trOf, Tx.c]; generalize s.rounds[0]! = r0, s.rounds[1]! = r1, s.rounds[2]! = r2 at *; rw [e] at x u ⊢
  obtain ⟨z0, -, -, -, -, a2, d1, x1, rfl, _, u1⟩ := round_on g u x
  obtain ⟨z1, -, -, b0, -, b2, d2, x2, rfl, _, u2⟩ := round_on g u1 x1
  obtain ⟨z, m, n, c0, c1, -, d3, -, rfl, -⟩ := round_on g u2 x2
  obtain ⟨t, h0, h1, p, q, r⟩ := at_call g m n
  obtain ⟨k, y⟩ : ∃ k, 2 * r2.k = k + 1 := ⟨_, (Nat.sub_add_cancel (by have := k_pos r2; omega)).symm⟩
  rw [t, Tm.msg, y, (pre_any ..).2, r, ← y, ← Tm.msg, pad_pad] at c1; rw [t, y, (pre_any ..).1, r, ← y] at c0
  refine ⟨h0, z, _, h1, p, q, rfl, by simp [t, Tm.coins, coins, pre, Tm.out], ?_⟩
  rw [c0, b0, a2, b2, c1]; rfl
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.time_names
#print axioms CommitFirst.ByteVerifier.early_first
