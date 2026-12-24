import Authority.AuthorityProofs.Plain
import Validator.ValidatorProofs.SubsidyCap
/-! A branch's name fixes the numbers of the net and of all branches up to it. -/
set_option linter.deprecated false
namespace ByteValidator.BranchNames
variable {α : Type} {f : α → Str} {P : α → Prop}
theorem num {k a b} {s t : Str} (x : a < 256 ^ k) (y : b < 256 ^ k) (h : le k a ++ s = le k b ++ t) : a = b ∧ s = t := (List.append_inj h (by simp)).imp_left (le_inj x y)
theorem flat (i : ∀ a b s t, P a → P b → f a ++ s = f b ++ t → a = b ∧ s = t) : ∀ {l l' : List α} {s t}, l.length = l'.length → (∀ a ∈ l, P a) → (∀ a ∈ l', P a) →
    l.flatMap f ++ s = l'.flatMap f ++ t → l = l' ∧ s = t
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | a :: l, b :: l', _, _, n, x, y, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨rfl, k⟩ := i a b _ _ (x _ (.head _)) (y _ (.head _)) h
    exact (flat i (Nat.succ.inj n) (fun _ m => x _ (.tail _ m)) (fun _ m => y _ (.tail _ m)) k).imp_left (congrArg _)
/-- z's name digests its record, after the name pb, with the extension x. -/
def Rec (g : Log) (c : Cfg) (pb x : Str) (z : Br) : Prop := ∃ (Ks R : List ℕ) (f0 : Str),
  (c.pid.length = 31 ∧ z.t0 < 2 ^ 32 ∧ Ks.length ≤ 2 ∧ R.length = 38 ∧ f0.length = 32) ∧ (∀ k ∈ Ks, k < 1023) ∧ (∀ r ∈ R, r < 2 ^ 64) ∧
  ([0, 1, 2, 3, 6, 8, 5].map (R.getD · 0) = [c.E, c.lag, c.life, c.delay, z.rs, z.sub, z.price] ∧ Ks.getLast? = some z.K) ∧ ∃ D, dig g 1 (role "br")
    (zf 32 c.pid ++ pb ++ le 4 z.t0 ++ le 1 1 ++ le 1 Ks.length ++ Ks.flatMap (le 2) ++ R.flatMap (le 8) ++ f0 ++ zero 32 ++ x) = some (z.bd, D)
variable {g : Log} {c c' : Cfg}
theorem Rec.len {pb x z} : Rec g c pb x z → z.bd.length = 32 := fun ⟨_, _, _, _, _, _, _, _, h⟩ => CallFormat.dig_len h
theorem Rec.inj (b : CallFormat.Inj g) {pb x z pb' x' z'} (h : Rec g c pb x z) (h' : Rec g c' pb' x' z') (l : pb.length = pb'.length) (e : z.bd = z'.bd) : (pb = pb' ∧ x = x') ∧ z.t0 = z'.t0 ∧
    z.K = z'.K ∧ c.pid = c'.pid ∧ [c.E, c.lag, c.life, c.delay, z.rs, z.sub, z.price] = [c'.E, c'.lag, c'.life, c'.delay, z'.rs, z'.sub, z'.price] := by
  obtain ⟨_, _, _, a, a1, a2, a3, _, h⟩ := h
  obtain ⟨_, _, _, d, d1, d2, d3, _, h'⟩ := h'
  have h := CallFormat.dig_inj b (by decide) h h' e
  simp only [List.append_assoc] at h
  obtain ⟨p, h⟩ := List.append_inj h (by rw [zf_len (by omega), zf_len (by omega)])
  obtain ⟨q, h⟩ := List.append_inj h l
  obtain ⟨t, h⟩ := num a.2.1 d.2.1 h
  obtain ⟨n, h⟩ := num (by omega) (by omega) (List.append_cancel_left h)
  obtain ⟨rfl, u⟩ := flat (fun _ _ _ _ x y => num (by omega) (by omega)) n a1 d1 h
  obtain ⟨rfl, v⟩ := flat (fun _ _ _ _ => num) (by omega) a2 d2 u
  exact ⟨⟨q, List.append_cancel_left (List.append_inj v (by omega)).2⟩, t, Option.some.inj (a3.2.symm.trans d3.2), zf_inj (by omega) p, a3.1.symm.trans d3.1⟩
/-- What the set-up shows of the records. -/
structure Has (g : Log) (c : Cfg) : Prop where
  b0 : Rec g c (zero 32) (extS c true) c.b0
  nx : ∀ l z, l ++ [z] <+: c.brs → Rec g c (l.getLastD c.b0).bd [] z
  t0 : c.b0.t0 = 0
  sn : c.Sane
  gt : capsOk c
theorem at_len {β : Type} (f : α → β) (d r) : ∀ (l : List α) a, ((a :: (l ++ r)).map f).getD l.length d = f (l.getLastD a)
  | [], _ => rfl
  | b :: l, _ => by rw [List.getLastD_cons]; exact at_len f d r l b
attribute [local irreducible] CodeLoaders.tables Kit0.lib Kit0.tabB in
theorem has {f : Raws} {D} (h : f.check c g = some D) : Has g c := by
  obtain ⟨⟨n, s⟩, ⟨-, sn, gt⟩, -⟩ := roomy_ok h
  simp only [Raws.sane, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at s
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  replace h := (Option.ite_none_right_eq_some.1 h).2
  have k : ∀ i ≤ c.brs.length, let z := (c.b0 :: c.brs).getD i c.b0; Rec g c ((zero 32 :: (c.b0 :: c.brs).map (·.bd)).getD i []) (extS c (i = 0)) z := fun i l => by
    have u := List.getElem?_eq_getElem (l := f.b0 :: f.bs) (i := i) (by rw [List.length_cons]; omega)
    generalize (f.b0 :: f.bs)[i]'_ = b at u
    obtain ⟨⟨⟨o, t1, t2⟩, -, t3, -, t4, t5⟩, h⟩ := Option.ite_none_right_eq_some.1 (mapI h u [])
    simp only [Option.bind_eq_some_iff, Kit0.f0, Option.ite_none_right_eq_some] at h
    obtain ⟨_, ⟨_, -, _, -, x⟩, _, -, _, -, _, -, y, v, _, -, ⟨-, -, w, -⟩, -⟩ := h
    obtain ⟨f0, rfl, -⟩ := Tm.ev_of x
    have := s.2 b (List.mem_of_getElem? u)
    exact ⟨b.Ks, b.rules, f0.1, ⟨t2 ▸ (List.cons.inj o.2.1).1, s.1.2 _ (by rw [List.getD_eq_getElem _ _ (Nat.lt_succ_of_le l)]; exact List.getElem_mem _), t1 ▸ o.1.2.1, t4, f0.2⟩,
      this.1.1.2, this.1.2, t5, y.2, by rw [t1, v, ← t3, ← w]⟩
  refine ⟨k 0 (Nat.zero_le _), fun l z ⟨r, p⟩ => ?_, s.1.1.1, sn, gt⟩
  have := k (l.length + 1) (by simp [← p])
  rwa [List.getD_cons_succ, List.getD_cons_succ, ← p, List.append_assoc, at_len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at this
theorem Has.len (h : Has g c) {l} (p : l <+: c.brs) : (l.getLastD c.b0).bd.length = 32 := by
  obtain rfl | ⟨l, z, rfl⟩ := l.eq_nil_or_concat'
  exacts [h.b0.len, by rw [List.getLastD_concat]; exact (h.nx l z p).len]
theorem Has.two (b : CallFormat.Inj g) (h : Has g c) (h' : Has g c') {l z} (p : l ++ [z] <+: c'.brs) : c.b0.bd ≠ z.bd := fun e => by
  have := (h.b0.inj b (h'.nx l z p) (h'.len ((List.prefix_append ..).trans p)).symm e).2.1
  have := ((List.pairwise_cons.1 h'.sn.2.1).1 z (p.mem List.mem_concat_self)).1
  have := h.t0
  omega
theorem br_ext : ∀ {z z' : Br}, z.t0 = z'.t0 → z.bd = z'.bd → z.rs = z'.rs → z.sub = z'.sub → z.K = z'.K → z.price = z'.price → z = z'
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl => rfl
theorem chain (b : CallFormat.Inj g) (h : Has g c) (h' : Has g c') (l) : ∀ l', l <+: c.brs → l' <+: c'.brs → (l.getLastD c.b0).bd = (l'.getLastD c'.b0).bd →
    l = l' ∧ c.b0.bd = c'.b0.bd := by
  induction l using List.reverseRecOn <;> intro l' p p' e <;> obtain rfl | ⟨l', z', rfl⟩ := l'.eq_nil_or_concat' <;> simp only [List.getLastD_concat, List.getLastD_nil] at e
  · exact ⟨rfl, e⟩
  · exact absurd e (h.two b h' p')
  · exact absurd e.symm (h'.two b h p)
  rename_i l z ih
  have q := (List.prefix_append ..).trans p; have q' := (List.prefix_append ..).trans p'
  obtain ⟨⟨x, -⟩, t, k, -, r⟩ := (h.nx l z p).inj b (h'.nx l' z' p') ((h.len q).trans (h'.len q').symm) e
  refine (ih l' q q' x).imp_left fun u => ?_
  simp only [List.cons.injEq] at r
  rw [u, br_ext t e r.2.2.2.2.1 r.2.2.2.2.2.1 k r.2.2.2.2.2.2.1]
theorem upto (t) : ∀ {l : List Br}, l.Pairwise (·.t0 < ·.t0) → l.filter (·.t0 ≤ t) <+: l
  | [], _ => List.nil_prefix
  | a :: l, s => by
    obtain ⟨x, s⟩ := List.pairwise_cons.1 s
    rw [List.filter_cons]
    split_ifs with u
    · exact (List.prefix_cons_inj a).2 (upto t s)
    · rw [List.filter_eq_nil_iff.2 fun y m => by have := x y m; simp at u ⊢; omega]; exact List.nil_prefix
theorem first (b : CallFormat.Inj g) (h : Has g c) (h' : Has g c') (e : c.b0.bd = c'.b0.bd) : (c.b0 = c'.b0 ∧ c.pid = c'.pid ∧ c.E = c'.E ∧ c.lag = c'.lag ∧ c.life = c'.life ∧
    c.delay = c'.delay) ∧ c.cap = c'.cap ∧ c.dear = c'.dear ∧ c.flow = c'.flow ∧ c.notice = c'.notice := by
  obtain ⟨⟨-, y⟩, t, k, p, r⟩ := h.b0.inj b h'.b0 rfl e
  simp only [List.cons.injEq] at r
  refine ⟨⟨br_ext t e r.2.2.2.2.1 r.2.2.2.2.2.1 k r.2.2.2.2.2.2.1, p, r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩, ?_⟩
  have a := (Bool.and_eq_true_iff.1 h.gt).1; have a' := (Bool.and_eq_true_iff.1 h'.gt).1
  simp only [extS, if_true] at y
  split_ifs at y a a' with i j j
  · simp only [List.append_assoc] at y
    have := h.sn.1; have := h'.sn.1; have := of_decide_eq_true a; have := of_decide_eq_true a'
    iterate 3 obtain ⟨_, y⟩ := num (by omega) (by omega) y
    exact ⟨by omega, by omega, by omega, le_inj (by omega) (by omega) y⟩
  · cases y
  · cases y
  · simp only [decide_eq_true_eq] at a a'
    omega
end ByteValidator.BranchNames
namespace ByteValidator
open BranchNames
theorem plainN : Plain theN := fun c x r g bs n => ⟨plain c x r g bs n, fun c' x' r' bs' t t' n' e => or_iff_not_imp_left.2 fun q => by
  have b : CallFormat.Inj g := fun p p' y y' u u' v => by_contra fun w => q ⟨p, p', w, y, u, y', u', by
    simpa [Ans.out, SealLevels.lab, List.take_take] using congrArg (List.take 31) v⟩
  have k : ∀ {c x r bs}, theN.run c x r g bs ≠ none → Has g c := fun n => let ⟨_, e⟩ := Option.ne_none_iff_exists'.1 n; let ⟨_, _, k, _⟩ := run_in e; has k
  have p := fun {c} (h : Has g c) t => upto t (List.pairwise_cons.1 (h.sn.2.1.imp And.left)).2
  obtain ⟨u, v⟩ := BranchNames.chain b (k n) (k n') _ _ (p (k n) t) (p (k n') t') e
  obtain ⟨⟨a, y⟩, z, w⟩ := first b (k n) (k n') v
  simp only [Cfg.mk.injEq, y, z, w, true_and, and_true]
  exact ⟨a, u⟩⟩
end ByteValidator
#print axioms ByteValidator.plainN
