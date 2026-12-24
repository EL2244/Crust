import NodeStrings.Proofs.ProofDuties
import Validator.ValidatorProofs.CoreStep
/-! Blocks held read no branch and no stop that is not announced. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
variable {X α β : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {net : Net} {g : Log} {B : List Br} {p t : ℕ} {st : List (List (ℕ × Str))} {ks : List (Files X)}
def cx (c : Cfg) (B : List Br) (p : ℕ) : Cfg := {c with brs := c.brs ++ B, stop := p}
def nx (net : Net) (st : List (List (ℕ × Str))) : Net := {net with steps := net.steps ++ st}
def fx (nf : Nets X) (st : List (List (ℕ × Str))) (ks : List (Files X)) : Nets X := ⟨nx nf.net st, nf.k0, nf.ks ++ ks⟩
theorem test_iff {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b) : test a = test b := if_congr h rfl rfl
theorem rd_congr {x : Rd α} {f k : α → Rd β} (h : ∀ s z, x s = some z → f z.1 = k z.1) : x >>= f = x >>= k :=
  funext fun s => Option.bind_congr fun z e => congrFun (h s z e) z.2
theorem mapM_eq {f k : α → Rd β} : ∀ {l : List α}, (∀ a ∈ l, f a = k a) → l.mapM f = l.mapM k
  | [], _ => rfl
  | a :: _, h => by rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_eq fun x m => h x (.tail _ m)]
theorem forms_eq : ∀ n, forms (cx c B p) t n = forms c t n
  | 0 => rfl
  | n + 1 => by unfold forms; rw [forms_eq n]; rfl
theorem form_t : ∀ s z, form c t s = some z → z.1.t = t := by
  have b : ∀ {α} {x : Rd α} {f : α → Rd Form}, (∀ a s z, f a s = some z → z.1.t = t) → ∀ s z, (x >>= f) s = some z → z.1.t = t := fun h _ _ e =>
    let ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; h _ _ _ e
  unfold form
  dsimp only
  repeat' first | with_reducible refine b fun _ => ?_ | (rintro _ _ ⟨⟩; rfl) | split
theorem forms_t : ∀ {n s z}, forms c t n s = some z → ∀ f ∈ z.1, f.t = t
  | 0, _, _, h => by cases h; nofun
  | n + 1, _, _, h => by
    rw [forms] at h
    dsimp only at h
    split at h; · cases h; nofun
    obtain ⟨_, e, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, u, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨form_t _ _ e, forms_t u⟩
theorem no_lt : c.no (c.br t).bd < c.brs.length + 1 := List.findIdx_lt_length_of_exists
  ⟨_, (List.cons_sublist_cons.2 List.filter_sublist).subset List.getLastD_mem_cons, decide_eq_true rfl⟩
theorem no_eq : (cx c B p).no (c.br t).bd = c.no (c.br t).bd := (List.findIdx_append (l₁ := c.b0 :: c.brs)).trans (if_pos no_lt)
theorem word_eq (h : ∀ z ∈ B, t + c.notice < z.t0) (q : p = c.stop ∨ t + c.notice < min p c.stop) : (cx c B p).word t = c.word t :=
  if_congr .rfl rfl (if_congr (show t + c.notice = p ↔ _ by omega) rfl (congrArg (Option.elim · _ _) (List.find?_append.trans
    ((congrArg _ (List.find?_eq_none.2 fun z m e => (h z m).ne' (of_decide_eq_true e))).trans Option.or_none))))
section
variable (h : ∀ z ∈ B, t < z.t0) (q : p = c.stop ∨ t + 1 < p ∧ t + 1 < c.stop) (n : net.steps.length = c.brs.length + 1)
include n in
theorem st_eq : (nx net st).steps.getD (c.no (c.br t).bd) [] = net.steps.getD (c.no (c.br t).bd) [] := List.getD_append _ _ _ _ (n ▸ no_lt)
include q in
theorem stop_eq : t + 1 = (cx c B p).stop ↔ t + 1 = c.stop := show _ = p ↔ _ by omega
include h
theorem br_eq : (cx c B p).br t = c.br t := by
  rw [Cfg.br, cx, List.filter_append, List.filter_eq_nil_iff (l := B) |>.2 (by simpa using h), List.append_nil]; rfl
theorem moves_eq (b) : moves (cx c B p) b t = moves c b t := by
  unfold moves; rw [forms_eq]
  exact rd_congr fun _ _ _ => rd_congr fun _ z e => by rw [mapM_eq (k := (·.clear c)) fun f m => by unfold Form.clear; rw [forms_t e f m, br_eq h]; rfl]
include n
theorem mines_eq {s} : ∀ {fs} xs, (∀ f ∈ fs, f.t = t) → mines (cx c B p) (nx net st) g s fs xs = mines c net g s fs xs
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | f :: _, _ :: xs, e => by
    rw [mines, mines, mines_eq xs fun x m => e x (.tail _ m)]
    cases e f (.head _)
    have : ∀ k : Core, k.bd = (c.br f.t).bd → k.grp (cx c B p) (nx net st) = k.grp c net := fun k e => by
      funext; unfold Core.grp; dsimp only; rw [e, no_eq, st_eq n]; rfl
    unfold mine
    rw [br_eq h, test_iff (and_congr_left' (show f.Ok (cx c B p) ↔ f.Ok c from ⟨fun x => ⟨x.1, x.2, x.3, x.4⟩, fun x => ⟨x.1, x.2, x.3, x.4⟩⟩))]
    refine congrArg (Option.bind · _) (Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => ?_)
    dsimp only
    rw [this _ rfl]; rfl
include q
theorem ls_eq (w : (cx c B p).word t = c.word t) {s : LS} (e : s.len = t) (b) : s.step (cx c B p) (nx net st) g b = s.step c net g b := by
  subst e
  have sp : spend (cx c B p) s = spend c s := by
    funext _ _ ms fs
    unfold spend gain
    rw [test_iff (show InTime (cx c B p) s.len ms fs ↔ InTime c s.len ms fs by unfold InTime; rw [br_eq h]; exact and_congr_left' (show _ < p ↔ _ by omega)), br_eq h, w]
  unfold LS.step rdBlk
  dsimp only
  rw [forms_eq, moves_eq h, br_eq h, no_eq, sp]
  refine Option.bind_congr fun _ _ => Option.bind_congr fun u e => ?_
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, y, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  rw [mapM_eq (k := ext c) fun f m => by unfold ext; rw [forms_t y f m, br_eq h]]
  exact Option.bind_congr fun _ _ => by rw [mines_eq h n _ (forms_t y)]; rfl
theorem more_eq {ru} {s s' : LS} {m b} {k : Blk} (e : s.len = t) (u : k.br = c.no (c.br t).bd) : more (cx c B p) (nx net st) ru g s s' m b k = more c net ru g s s' m b k := by
  subst e
  unfold more
  dsimp only
  rw [br_eq h, u, st_eq n, show ru.cap (cx c B p) s.len = ru.cap c s.len from congrArg _ (if_congr (stop_eq q) rfl rfl),
    show (if s.len + 1 = (cx c B p).stop then zero 32 else ·) = (if s.len + 1 = c.stop then zero 32 else ·) from funext fun _ => if_congr (stop_eq q) rfl rfl]; rfl
end
theorem ls_out {s : LS} {b r} (e : s.step c net g b = some r) : r.2.br = c.no (c.br s.len).bd ∧ r.1.len = s.len + 1 := by
  iterate 15 obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e; exact ⟨rfl, rfl⟩
variable (n : nf.net.steps.length = c.brs.length + 1) (n' : nf.ks.length = c.brs.length)
include n n'
theorem step_eq {z : CS × List Str} (h : ∀ y ∈ B, z.1.s.len < y.t0) (q : p = c.stop ∨ z.1.s.len + 1 < p ∧ z.1.s.len + 1 < c.stop) (w : (cx c B p).word z.1.s.len = c.word z.1.s.len) (b) :
    step M (cx c B p) (fx nf st ks) g z b = step M c nf g z b := by
  have l := no_lt (c := c) (t := z.1.s.len)
  have k : (fx nf st ks).kit (c.no (c.br z.1.s.len).bd) = nf.kit (c.no (c.br z.1.s.len).bd) := List.getD_append (nf.k0 :: nf.ks) _ _ _ (l.trans_eq (congrArg (· + 1) n'.symm))
  have v : ∀ R, VS.step M (cx c B p) (fx nf st ks) g ⟨z.1.s, z.1.m, R, []⟩ b = VS.step M c nf g ⟨z.1.s, z.1.m, R, []⟩ b := fun R => by
    unfold VS.step
    rw [show LS.step _ (fx nf st ks).net g _ b = _ from ls_eq h q n w rfl b]
    cases e : z.1.s.step c nf.net g b with
    | none => rfl
    | some r =>
      show (orE _ _ >>= fun _ => more _ (nx ..) .. >>= _) = (orE _ _ >>= fun _ => more .. >>= _)
      rw [more_eq h q n rfl (ls_out e).1, (ls_out e).1, k, test_iff (b := c.no (c.br z.1.s.len).bd ≤ nf.ks.length) (by simp only [fx, List.length_append]; omega)]; rfl
  unfold step CS.step fits Chain.add evs ripe Rules.cap
  simp only [v, br_eq h, no_eq, k, forms_eq, moves_eq h, stop_eq q]; rfl
theorem trace_eq : ∀ (bs : List Str) {z : CS × List Str}, (∀ y ∈ B, z.1.s.len + bs.length + c.notice ≤ y.t0) → (p = c.stop ∨ z.1.s.len + bs.length + max 1 c.notice ≤ min p c.stop) →
    bs.foldlM (step M (cx c B p) (fx nf st ks) g) z = bs.foldlM (step M c nf g) z
  | [], _, _, _ => rfl
  | b :: bs, z, h, q => by
    rw [List.length_cons] at h q
    rw [List.foldlM_cons, List.foldlM_cons, step_eq n n' (fun y m => by have := h y m; omega) (by omega) (word_eq (fun y m => by have := h y m; omega) (by omega))]
    refine Option.bind_congr fun _ x => ?_
    obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 x
    simp only [CS.step, VS.step, bind, pure, Option.bind_eq_some_iff, opt_ok, Option.some.injEq] at e
    obtain ⟨-, -, _, e, -, -, rfl⟩ := e
    obtain ⟨_, a, e⟩ := bind_ok.1 e
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok.1 e
    cases e
    have := (ls_out (orE_ok.1 a)).2
    exact trace_eq bs (fun y m => by have := h y m; dsimp only at *; omega) (by dsimp only at *; omega)
theorem ext_eq {bs : List Str} (h : ∀ y ∈ B, bs.length + c.notice ≤ y.t0) (q : p = c.stop ∨ bs.length + max 1 c.notice ≤ min p c.stop) :
    trace M (cx c B p) (fx nf st ks) g bs = trace M c nf g bs := by
  rw [trace, show boot (cx c B p) g = boot c g by
    unfold boot CS.init LS.init
    rw [test_iff (show (cx c B p).Ok ↔ c.Ok from ⟨fun x => ⟨x.1, x.2, x.3⟩, fun x => ⟨x.1, x.2, x.3⟩⟩)]; rfl]
  refine Option.bind_congr fun _ x => ?_
  obtain ⟨_, y, rfl⟩ := Option.map_eq_some_iff.1 x
  obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 y
  iterate 2 obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e; exact trace_eq n n' bs (by simpa using h) (by simpa using q)
omit n n'
theorem all_app (f) : ∀ k (l : List ByteArray), l.length = 6 * k → Br0.all (l ++ f) = Br0.all l ++ Br0.all f ∧ (Br0.all l).length = k
  | 0, [], _ => ⟨rfl, rfl⟩
  | k + 1, _ :: _ :: _ :: _ :: _ :: _ :: l, h => (all_app f k l (by simp at h; omega)).imp (congrArg _) (congrArg _)
theorem of_app {l : List ByteArray} {k} (f) (h : l.length = 6 + 6 * k) : (Raws.of l).bs.length = k ∧
    (Raws.of (l ++ f)).load = fx (Raws.of l).load ((Br0.all f).map (·.steps)) ((Br0.all f).map (·.files)) := by
  obtain ⟨x, y⟩ := all_app f (k + 1) l (by omega)
  simp only [Raws.of, Raws.load, fx, nx, x]
  generalize Br0.all l = u at *
  obtain _ | ⟨_, u⟩ := u; · cases y
  exact ⟨Nat.succ.inj y, by simp⟩
theorem cut_eq : ∀ {l : List Br}, (l.map (·.t0)).Pairwise (· < ·) → l.filter (·.t0 < t) ++ l.filter (not ∘ (·.t0 < t)) = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.pairwise_cons, List.forall_mem_map] at h
    by_cases e : a.t0 < t
    · rw [List.filter_cons_of_pos (by simpa), List.filter_cons_of_neg (by simpa), List.cons_append, cut_eq h.2]
    · have k : ∀ x ∈ a :: l, t ≤ x.t0 := List.forall_mem_cons.2 ⟨by omega, fun x m => by have := h.1 x m; omega⟩
      rw [List.filter_eq_nil_iff.2 (by simpa using k), List.filter_eq_self.2 (by simpa using k)]; rfl
theorem later : LaterI := by
  intro y δ b f p g z h k _
  obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 k).choose_spec
  obtain ⟨⟨-, -, n, s, r⟩, -⟩ := Option.ite_none_right_eq_some.1 k
  have w := of_decide_eq_true (of_decide_eq_true (Bool.and_eq_true_iff.1 r).1).1.1
  have e := cut_eq (t := y.len + y.c.notice) (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 s).1).1).2.1.of_cons
  have v : ∀ x ∈ y.c.brs.filter (not ∘ (·.t0 < y.len + y.c.notice)), y.len + y.c.notice ≤ x.t0 := by simp
  simp only [z, Ghost.next, List.partition_eq_filter_filter]
  generalize y.c.brs.filter (·.t0 < y.len + y.c.notice) = U, y.c.brs.filter (not ∘ _) = V at *
  have l := congrArg List.length e
  change _ = 6 + 6 * (Raws.of y.fl).bs.length at w
  rw [List.length_append] at l
  have a := fun f => of_app (l := y.fl.take (y.fl.length - 6 * V.length)) (k := U.length) f (by rw [List.length_take]; omega)
  have x := fun f B p => @ext_eq _ theM {y.c with brs := U} (Raws.of _).load g B p ((Br0.all f).map (·.steps)) ((Br0.all f).map (·.files))
    (by simpa [Raws.load] using (a f).1) (by simpa [Raws.load] using (a f).1) y.bs
  rw [(a f).2]
  refine (x f b p h.1 h.2).trans (.symm (.trans ?_ (x (y.fl.drop (y.fl.length - 6 * V.length)) V y.c.stop v (.inl rfl))))
  rw [← (a _).2, List.take_append_drop, cx, e]
end ByteValidator.NodeStrings
#print axioms ByteValidator.NodeStrings.later
