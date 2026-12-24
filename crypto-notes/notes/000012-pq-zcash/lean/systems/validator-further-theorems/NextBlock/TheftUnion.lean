import Authority.AuthorityProofs.Tree
/-! Corollaries of Bounds, for any W: theft as the written proof (logged-ledger-theorems) defines it; theft or a broken chain, together; what each gap's program reads.
Both is a union bound, void from M U = 2^118; Robs is silent if one press has no entry; Grab and freezing are not in it. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator
open TapeTheorems
/-- Thf, with places clean for txid, slot and input word. -/
def Claims.Robs (c : Cfg) (N : Claims) (ch : Chain) (Clean : Str → Str → ℕ → Str → Prop) : Prop := ∃ a ∈ N.accts, ∃ o ∈ N.notes, o.ak = H a.akc ∧ ∃ z ∈ ch.txs, ∃ i,
  z.1.Shows c i o ∧ ∃ dirty : List ℕ, dirty.length < a.t ∧ ∀ p < 16, p ∈ dirty ∨ a.pl p = .pad ∨ ∃ Y r, a.pl p = .key Y r ∧ Clean Y z.2.m i (wd (o.cm c) 0)
/-- Theft as the written proof defines it. Each press has an entry, named: signed data on its txid, with openings of ALL words. A key is clean if no entry
of it has this txid and this input at the slot. -/
def Play.Robs {V U T} (P : Play V U) (ω : Tape T) : Prop := P.Lost ω fun c N ch => ∃ Ent : ℕ → Signed → (ℕ → Plan) → Prop,
  (∀ n, P.Marks ω n → ∃ s ∈ N.signed, ∃ q, Ent n.u s q ∧ s.m = n.m ∧ ∀ g < s.as.length, q g ∈ N.plans ∧ s.as[g]? = name (H (q g).B)) ∧
  N.Robs c ch fun Y m i w => ∃ u, Y = P.Y u ∧ ∀ s q, Ent u s q → s.m = m → (if i % 2 = 0 then (q (i / 2)).c0 else (q (i / 2)).c1) ≠ w
/-- For T ≤ 2^114.2, U ≤ 2^100 and under both Priced hypotheses, one bound on Robs, Thf and Broken together. -/
def Both (W : Warden) : Prop := ∀ U (X : World W U) M, X.Z.Tries M → (X.T : ℝ) ^ 10 ≤ 2 ^ 1142 → U ≤ 2 ^ 100 → X.Priced 0 false → X.Priced 6 true →
  X.pr 0 (fun P ω => P.Robs ω ∨ P.Thf ω ∨ P.Broken ω) ≤ 1 / 2 + X.gaps + M * U / 2 ^ 119

/-! Proofs. -/
namespace BoundCorollaries
variable {α β : Type} {c : Cfg}
def Gives (x : Rd α) (P : α → Prop) : Prop := ∀ s r, x s = some r → P r.1
theorem Gives.bind {x : Rd α} {f : α → Rd β} {P Q} (h : Gives x P) (k : ∀ a, P a → Gives (f a) Q) : Gives (x >>= f) Q := fun s r e =>
  let ⟨a, u, v⟩ := Option.bind_eq_some_iff.1 e; k _ (h s a u) _ r v
theorem Gives.skip {x : Rd α} {f : α → Rd β} {Q} (k : ∀ a, Gives (f a) Q) : Gives (x >>= f) Q := .bind (P := fun _ => True) (fun _ _ _ => trivial) fun a _ => k a
theorem Gives.pure {a : α} {P : α → Prop} (h : P a) : Gives (pure a) P := fun _ _ e => Option.some.inj e ▸ h
def Same (z : Form × Signed) : Prop := z.2.as = z.1.as ∧ z.2.n = z.1.n
theorem all : ∀ f : List Form, Gives (f.mapM (·.clear c)) fun l => ∀ z ∈ f.zip (l.map Prod.fst), Same z
  | [] => .pure nofun
  | a :: f => by
    rw [List.mapM_cons]
    exact .bind (P := fun y => Same (a, y.1)) (.skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .pure ⟨rfl, rfl⟩) fun _ u =>
      .bind (all f) fun _ v => .pure (List.forall_mem_cons.2 ⟨u, v⟩)
theorem same : ∀ (bs : List Str) (a : Chain) {ch}, (∀ z ∈ a.txs, Same z) → bs.foldlM (Chain.add c) a = some ch → ∀ z ∈ ch.txs, Same z
  | [], _, _, h, e => Option.some.inj e ▸ h
  | b :: bs, a, _, h, e => by
    obtain ⟨a', u, v⟩ := Option.bind_eq_some_iff.1 e
    simp only [Chain.add, bind, Option.bind_eq_some_iff, StateT.run', Functor.map, Option.map_eq_some_iff, pure, Option.some.injEq] at u
    obtain ⟨-, -, _, -, _, ⟨s, -, r, w, rfl⟩, rfl⟩ := u
    have : Gives (moves c b a.len) fun y => ∀ z ∈ y.1, Same z := .skip fun _ => .skip fun f => .bind (all f) fun _ h => .pure h
    exact same bs _ (List.forall_mem_append.2 ⟨h, this s r w⟩) v
theorem rob {V U T} {P : Play V U} {ω : Tape T} : P.Robs ω → P.Thf ω ∨ P.Broken ω := by
  rintro ⟨o, R, e, h⟩
  refine or_iff_not_imp_right.2 fun nb => ⟨o, R, e, fun ch m => ?_⟩
  obtain ⟨f, Ent, en, a, a1, x, x1, x2, z, z1, i, sh, d, d1, d2⟩ := h ch m
  refine ⟨f, a, a1, x, x1, x2, z, z1, i, sh, d, d1, fun p l => (d2 p l).imp_right (.imp_right fun ⟨Y, r, k, u, y, cl⟩ => ⟨Y, r, k, u, y, fun n mk => by_contra fun w => ?_⟩)⟩
  rw [not_or, not_not, not_not] at w
  obtain ⟨s, s1, q, s2, s3, s4⟩ := en n mk
  refine nb ⟨o, R, e, fun ch' m' => Option.some.inj (m.symm.trans m') ▸ ⟨f, .inr (.inr (.inr ⟨z, z1, .inr ((Classical.em (s = z.2)).symm.imp (⟨s, s1, s3.trans w.2, ·⟩) ?_)⟩))⟩⟩
  rintro rfl
  obtain ⟨t1, t2⟩ := same _ ⟨_, [], [], [], []⟩ nofun m z z1
  have := congrArg List.length (f.2.1 _ s1).2.1
  obtain ⟨q1, q2⟩ := s4 (i / 2) (by have := sh.1; simp at *; omega)
  exact ⟨_, q1, i / 2, t1 ▸ q2, fun h => cl _ q (w.1 ▸ s2) rfl ((h.2.2.2.2.2 x x1 (i % 2) (Nat.mod_lt _ two_pos)).1.2 (by rwa [Nat.div_add_mod]))⟩
variable {W : Warden} {U : ℕ} (X : World W U)
theorem pr_or (n) {E A B} (h : ∀ P ω, E P ω → A P ω ∨ B P ω) : X.pr n E ≤ X.pr n A + X.pr n B := by
  simp only [X.pr_eq, ← Law.E_add]
  exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.E_mono _ fun _ => (Law.P_mono _ fun _ => h _ _).trans (Law.P_or _ _ _)
set_option exponentiation.threshold 2000 in
theorem two (h : Bounds W) {M} (m : X.Z.Tries M) (hT : (X.T : ℝ) ^ 10 ≤ 2 ^ 1142) (hU : U ≤ 2 ^ 100) (p0 : X.Priced 0 false) (p6 : X.Priced 6 true) {E}
    (e : ∀ P ω, E P ω → P.Thf ω ∨ P.Broken ω) : X.pr 0 E ≤ 1 / 2 + X.gaps + M * U / 2 ^ 119 := by
  obtain ⟨hN, s, w⟩ := p0; obtain ⟨-, s', w'⟩ := p6
  have n : (2 : ℝ) ^ 140 ≤ X.N := by exact_mod_cast hN
  obtain ⟨⟨a, b, -⟩, a', b'⟩ := h U X (by omega)
  have t : (X.T : ℝ) ≤ 1.1488 * 2 ^ 114 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
    (le_trans (hT : (X.T : ℝ) ^ 10 ≤ 2 ^ (2 + 114 * 10)) (by rw [mul_pow, ← pow_mul, show 1142 = 2 + 114 * 10 from rfl, pow_add]; gcongr; norm_num))
  have u : (U : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hU
  have t0 : (0 : ℝ) ≤ X.T := X.T.cast_nonneg
  have x : X.pr 0 Play.Broken ≤ 1 / 1000 := by
    refine b.trans (le_trans (b := 1.1488 * 2 ^ 114 / 2 ^ 130 + 32 * (1.1488 * 2 ^ 114 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1.1488 * 2 ^ 114 / (4 * 2 ^ 140) +
      1.1488 * 2 ^ 114 / 2 ^ 127 + 1.1488 * 2 ^ 114 * (1 + 1.1488 * 2 ^ 114 / 4) / (0.7071 * 2 ^ 240)) (add_le_add (add_le_add ?_ (s.trans ?_)) (w.trans ?_)) (by norm_num))
    iterate 2 gcongr
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (add_le_add le_rfl a) t0).trans ?_) (by positivity)
    gcongr
  have y : X.thf 0 - X.gaps - M * U / 2 ^ 119 ≤ 499 / 1000 := by
    refine (b' M m).1.trans (le_trans (b := 1.1488 * 2 ^ 114 / 2 ^ 125 + 128 * (1.1488 * 2 ^ 114 + 2 ^ 100 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * (1.1488 * 2 ^ 114) / 2 ^ 140 +
      1.1488 * 2 ^ 114 / 2 ^ 127 + 1.1488 * 2 ^ 114 * (1 + 1025 * (1.1488 * 2 ^ 114)) / (0.7071 * 2 ^ 240)) (add_le_add (add_le_add ?_ (s'.trans ?_)) (w'.trans ?_)) ?_)
    iterate 2 gcongr
    · refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (add_le_add le_rfl a') t0).trans ?_) (by positivity)
      gcongr
    · norm_num
  linarith [pr_or X 0 (E := E) (A := Play.Thf) (B := Play.Broken) e, show X.thf 0 = X.pr 0 Play.Thf from rfl]
theorem _root_.ByteValidator.both (h : Joined W) : Both W := fun _ X _ m a b p q => two X h.2.2.2.2.2.2.2.1 m a b p q fun _ _ => (·.elim rob id)
section
variable (D : Device) (hm z z' tn tn' Y : Str) (L : Luck) (q : Req U) (e : List Str → Q α)
/-- gap 5-6: press reads neither z nor tn, and is the same tree. -/
theorem g56 : press D 5 hm z tn Y L q e = press D 6 hm z' tn' Y L q e := by
  simp only [press, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, false_or, Nat.lt_irrefl]
/-- gap 1-2: mode 1 is mode 2 on the regions of tk; mode 2 reads no tk, no tn. -/
theorem g12 (L' : Luck) (a : L'.sy.1 = (List.range 69).flatMap (region L.tk 354)) (b : L'.key.1 = region L.tk 32 8192)
    (s : ∀ p : Fin 1024, (L'.salt p).1 = (region L.tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4))) (k : L'.key' = L.key') :
    press D 1 hm z tn Y L q e = press D 2 hm z tn' Y L' q e := by
  have s' : ∀ p ∈ List.range 1024, (L'.salt (.ofNat _ p)).1 = (region L.tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)) := fun p m => by
    have := s (.ofNat _ p); rwa [show ((Fin.ofNat 1024 p : Fin 1024) : ℕ) = p from Nat.mod_eq_of_lt (List.mem_range.1 m)] at this
  have x : ∀ f : ℕ → Str, ((List.range 1024).map fun p => H (frame 28 0 ((L'.salt (.ofNat _ p)).1 ++ f p))) =
      (List.range 1024).map fun p => H (frame 28 0 ((region L.tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)) ++ f p)) :=
    fun f => List.map_congr_left fun p m => by rw [s' p m]
  have y : ∀ (o : List ℕ) (f : ℕ → Str), (((List.range 1024).filter (· ∈ o)).map fun p => (L'.salt (.ofNat _ p)).1 ++ f p) =
      ((List.range 1024).filter (· ∈ o)).map fun p => (region L.tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)) ++ f p :=
    fun o f => List.map_congr_left fun p m => by rw [s' p (List.mem_filter.1 m).1]
  simp only [press, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, true_or, Nat.lt_irrefl, a, b, k, x, y]
/-- gap 3-4: mode 3 is mode 4 with the unopened leaves hashed under salts that mode 4 never reads. -/
theorem g34 (L' : Luck) (a : L'.sy = L.sy) (b : L'.key = L.key) (k : L'.key' = L.key') (c : L'.ans = L.ans)
    (s : ∀ p, p ∈ D.places ((L.ans 2).out 222 1) → L'.salt (.ofNat _ p) = L.salt (.ofNat _ p))
    (l : ∀ p < 1024, p ∉ D.places ((L.ans 2).out 222 1) → (L'.leaf (.ofNat _ p)).1 = H (frame 28 0 ((L.salt (.ofNat _ p)).1 ++ (D.core z q.k L.sy).1 p))) :
    press D 3 hm z tn Y L q e = press D 4 hm z tn' Y L' q e := by
  have x : ((List.range 1024).map fun p => if p ∈ D.places ((L.ans 2).out [416, 816, 222][(2 : Fin 3)] 1) then H (frame 28 0 ((L'.salt (.ofNat _ p)).1 ++ (D.core z q.k L.sy).1 p)) else (L'.leaf (.ofNat _ p)).1) =
      (List.range 1024).map fun p => H (frame 28 0 ((L.salt (.ofNat _ p)).1 ++ (D.core z q.k L.sy).1 p)) :=
    List.map_congr_left fun p m => by
      split
      · rename_i h; rw [s p h]
      · rename_i h; exact l p (List.mem_range.1 m) h
  have y : (((List.range 1024).filter (· ∈ D.places ((L.ans 2).out [416, 816, 222][(2 : Fin 3)] 1))).map fun p => (L'.salt (.ofNat _ p)).1 ++ (D.core z q.k L.sy).1 p) =
      ((List.range 1024).filter (· ∈ D.places ((L.ans 2).out [416, 816, 222][(2 : Fin 3)] 1))).map fun p => (L.salt (.ofNat _ p)).1 ++ (D.core z q.k L.sy).1 p :=
    List.map_congr_left fun p m => by rw [s p (of_decide_eq_true (List.mem_filter.1 m).2)]
  simp only [press, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, true_or, false_or, Nat.lt_irrefl, a, b, k, c, x, y]
theorem reg_len (tk n i) (h : n ≤ 408) : (region tk n i).length = n := xof_len ..
theorem hlen (s) : (H s).length = 64 := xof_len ..
/-- The oracle of gap 1-2: 326 calls under the hidden prefix L.tk. -/
def real12 (L : Luck) : Luck := {L with
  tk := ⟨zero 32, rfl⟩
  sy := ⟨(List.range 69).flatMap (region L.tk 354), by simp [List.length_flatMap, reg_len]⟩
  key := ⟨region L.tk 32 8192, reg_len _ _ _ (by decide)⟩
  salt := fun p => ⟨(region L.tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)), by rw [List.length_drop, reg_len _ _ _ (by omega)]; omega⟩}
/-- The oracle of gap 3-4: one call under each hidden salt; hidden salts are wiped. -/
def real34 (D : Device) (z k : Str) (L : Luck) : Luck := {L with
  leaf := fun p => ⟨H (frame 28 0 ((L.salt p).1 ++ (D.core z k L.sy).1 p)), hlen _⟩
  salt := fun p => if ∃ x ∈ D.places ((L.ans 2).out 222 1), Fin.ofNat 1024 x = p then L.salt p else ⟨zero 32, rfl⟩}
end
open World
theorem play12 (r k σ) : X.play 1 r k σ = X.play 2 r k fun q => real12 (σ q) :=
  congrArg (fun t => Play.mk _ _ (X.all t)) (funext fun z => congrArg (rest r _ z) (funext₂ fun q f => g12 _ _ _ _ _ _ _ q f _ rfl rfl (fun _ => rfl) rfl))
/-- Once the matrix h is picked. -/
theorem play34 (k σ h) : dv (α := α) 3 W k σ h = dv 4 W k (fun q : Req U => real34 (W.dev h) (k q.u).1 q.k (σ q)) h := funext₂ fun q f => g34 _ _ _ _ _ _ _ q f _ rfl rfl rfl rfl
    (fun p m => if_pos ⟨p, m, rfl⟩) fun p l _ => by show H (frame 28 0 (_ ++ (_ : ℕ → Str) (p % 1024))) = _; rw [Nat.mod_eq_of_lt l]
/-- Modes 5 and 6 are one function of the words. -/
def words (r : Coin) (σ : Req U → Luck) (Y : Fin U → Str) : Play W.1 U := ⟨r, Y, X.all fun z => rest r Y z fun q => press (W.dev z.1) 6 z.1 [] [] (Y q.u) (σ q) q⟩
theorem play56 (r k σ) : X.play 5 r k σ = words X r σ (fun u => vk (k u).1) ∧ X.play 6 r k σ = words X r σ fun u => (k u).2.2.1 ++ [0] :=
  ⟨congrArg (fun t => Play.mk _ _ (X.all t)) (funext fun z => congrArg (rest r _ z) (funext₂ fun _ _ => g56 ..)),
    congrArg (fun t => Play.mk _ _ (X.all t)) (funext fun z => congrArg (rest r _ z) (funext₂ fun _ _ => (g56 _ _ [] _ [] _ _ _ _ _).symm.trans (g56 ..)))⟩
/-- Marks less their shade. -/
def _root_.ByteValidator.Q.strip {α : Type} : Q α → Q α
  | .done a => .done a
  | .ask p n k => .ask p (n.map fun m => {m with shade := []}) fun y => (k y).strip
theorem strip_chain {α : Type} (a n) (e : Ans → Q α) : ∀ k i f r c p d, (chainQ a n e k i f r c p d).strip = chainQ a (n.map fun m => {m with shade := []}) (fun y => (e y).strip) k i f r c p d
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, _, _ => by simp only [chainQ, Q.strip, Option.map, strip_chain a n e k]
/-- Shade: key' moves no call, no answer set and no reply of mode 3. -/
theorem shade_blind {α : Type} (D hm z tn Y) (L : Luck) (κ) (q : Req U) (e : List Str → Q α) :
    (press D 3 hm z tn Y L q e).strip = (press D 3 hm z tn Y {L with key' := κ} q e).strip := by
  simp only [press, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, true_or, Nat.lt_irrefl, Nat.repeat, Q.strip, callQ, strip_chain, Option.map]
/-- In mode 0 no answer is set, and Luck moves nothing but the shade. -/
theorem real_blind {α : Type} (D hm z tn Y) (L L' : Luck) (q : Req U) (e : List Str → Q α) :
    (press D 0 hm z tn Y L q e).strip = (press D 0 hm z tn Y L' q e).strip := by
  simp only [press, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, true_or, Nat.lt_irrefl, Nat.repeat, Q.strip, callQ, strip_chain, Option.map, Nat.zero_lt_succ, Nat.ofNat_pos]
end BoundCorollaries
end ByteValidator
#print axioms ByteValidator.both
#print axioms ByteValidator.BoundCorollaries.play12
#print axioms ByteValidator.BoundCorollaries.play34
#print axioms ByteValidator.BoundCorollaries.play56
#print axioms ByteValidator.BoundCorollaries.shade_blind
