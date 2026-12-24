import Validator.ValidatorProofs.GFmt
/-! The rounds of an octet: what two runs through one point share (back), and what was asked before (early). -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
instance : Inhabited Rnd := ⟨⟨[], [], default⟩⟩
def Oc.rd (o : Oc) (i : ℕ) : Rnd := o.rs.getD i default
theorem Oc.an_eq (o : Oc) (i) : o.an i = (o.rd i).ans := List.getD_map (f := Rnd.ans) (d := default) ..
theorem Oc.pt_eq (o : Oc) (a b i) : (o.pub a b).pts.getD i [] = (o.rd i).pt := List.getD_map (f := Rnd.pt) (d := default) ..
theorem Oc.dp_eq (o : Oc) (a b i) : (o.pub a b).deps.getD i [] = (o.rd i).deps := List.getD_map (f := Rnd.deps) (d := default) ..
namespace CallFormat
open SealLevels
variable {g g0 g' : Log}
def lkOf (R : ℕ → Rnd) : ℕ → Str
  | 0 => zero 32
  | i + 1 => lnk (R i).ans
def ddOf (d0 : List Pt) (R : ℕ → Rnd) : ℕ → List Pt
  | 0 => d0
  | i + 1 => (R i).pt :: (R i).deps
def Stp (g : Log) (hd stub : Str) (no : ℕ) (d0 : List Pt) (R : ℕ → Rnd) (i : ℕ) : Prop := ∃ ds,
  gb g 4 rQ (hd ++ (lkOf R i ++ qs stub no (i + 1))) = some ((R i).pt, ds) ∧ g (R i).pt = some (R i).ans ∧ zbits i (R i).ans ∧ (R i).deps = ds ++ ddOf d0 R i
theorem lk_len (R) : ∀ i, (lkOf R i).length = 32
  | 0 => rfl
  | _ + 1 => lnk_len _
variable {hd stub hd' stub' : Str} {no no' : ℕ} {d0 d0' : List Pt} {R R' : ℕ → Rnd}
theorem rnds_spec : ∀ {n u}, rnds g hd stub no d0 n = some u → u.1.length = n ∧ u.2 = (lkOf (u.1.getD · default) n, ddOf d0 (u.1.getD · default) n) ∧
    ∀ i < n, Stp g hd stub no d0 (u.1.getD · default) i
  | 0, _, h => by cases h; exact ⟨rfl, rfl, nofun⟩
  | n + 1, _, h => by
    simp only [rnds, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨l, k⟩, h, z, a, y, b, c, rfl⟩ := h
    obtain ⟨e1, e2, s⟩ := rnds_spec h
    dsimp only at a s e1 e2
    subst e1 e2
    dsimp only at a ⊢
    generalize e : (⟨z.1, z.2 ++ ddOf d0 (l.getD · default) l.length, y⟩ : Rnd) = r
    have p : ∀ i < l.length, (l ++ [r]).getD i default = l.getD i default := fun i x => List.getD_append _ _ _ _ x
    have q : (l ++ [r]).getD l.length default = r := by simp
    have t : ∀ i ≤ l.length, lkOf ((l ++ [r]).getD · default) i = lkOf (l.getD · default) i ∧
        ddOf d0 ((l ++ [r]).getD · default) i = ddOf d0 (l.getD · default) i := fun i x => by
      cases i; exacts [⟨rfl, rfl⟩, by simp only [lkOf, ddOf, p _ x, and_self]]
    refine ⟨by simp, by rw [lkOf, ddOf, q, ← e], fun i x => ?_⟩
    simp only [Stp, t i (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 x with x | rfl
    · rw [p i x]; exact s i x
    · rw [q, ← e]; exact ⟨_, a, b, c, rfl⟩
theorem qd_len (l : stub.length = 420) {i} (h : i < 7) : (qd stub no i).length = 64 := by simp [qd, l]; omega
theorem qs_len (l : stub.length = 420) : ∀ {i}, i ≤ 7 → (qs stub no i).length = 64 * i
  | 0, _ => rfl
  | i + 1, h => by rw [qs, List.length_append, qs_len l (by omega), qd_len l h]; rfl
theorem Stp.tail {i} (h : Stp g hd stub no d0 R i) (l : stub.length = 420) (lt : i < 7) : (R i).pt.drop 64 = qd stub no i := by
  obtain ⟨_, a, -⟩ := h
  rw [qs, ← List.append_assoc, ← List.append_assoc] at a
  exact gb_tail a roles.2.2.2 (by simp [lk_len]; omega) (qd_len l lt)
theorem dd_sub {n} (h : ∀ i < n, Stp g hd stub no d0 R i) {i j} (l : j ≤ i) (lt : i < n) : ddOf d0 R j ⊆ (R i).deps := by
  induction l with
  | refl => obtain ⟨_, -, -, -, e⟩ := h _ lt; exact fun _ m => e ▸ List.mem_append_right _ m
  | step _ ih => obtain ⟨_, -, -, -, e⟩ := h _ lt; exact fun _ m => e ▸ List.mem_append_right _ (.tail _ (ih (by omega) m))
theorem stp_loc (h : ∀ i < 7, Stp g hd stub no d0 R i) {i} (lt : i < 7) (e : ∀ p ∈ (R i).deps, g0 p = g p) : (∀ j < i, g0 (R j).pt = some (R j).ans) ∧
    ∀ j ≤ i, ∃ ds, gb g0 4 rQ (hd ++ (lkOf R j ++ qs stub no (j + 1))) = some ((R j).pt, ds) := by
  refine ⟨fun j l => (e _ (dd_sub h (j := j + 1) l lt (.head _))).trans (h j (by omega)).choose_spec.2.1, fun j l => ?_⟩
  obtain ⟨ds, a, -, -, b⟩ := h j (by omega)
  refine ⟨ds, go_loc a fun p m => e p ?_⟩
  have : p ∈ (R j).deps := b ▸ List.mem_append_left _ m
  exact l.lt_or_eq.elim (fun l => dd_sub h (j := j + 1) l lt (.tail _ this)) (· ▸ this)
theorem back0 (b : Inj g0) (h : ∀ i < 7, Stp g hd stub no d0 R i) (h' : ∀ i < 7, Stp g' hd' stub' no' d0' R' i) (l : stub.length = 420)
    (l' : stub'.length = 420) (k : hd.length = hd'.length) {i i'} (lt : i < 7) (lt' : i' < 7) (e : ∀ p ∈ (R i).deps, g0 p = g p)
    (e' : ∀ p ∈ (R' i').deps, g0 p = g' p) (x : (R i).pt = (R' i').pt) :
    i = i' ∧ hd = hd' ∧ le 3 no = le 3 no' ∧ (∀ j ≤ i, (R j).pt = (R' j).pt) ∧ ∀ j < i, (R j).ans = (R' j).ans := by
  obtain ⟨a1, a2⟩ := stp_loc h lt e
  obtain ⟨b1, b2⟩ := stp_loc h' lt' e'
  obtain ⟨rfl, y⟩ := List.append_inj (gb_inj b roles.2.2.2 (a2 i le_rfl).choose_spec (b2 i' le_rfl).choose_spec x) k
  replace y := (List.append_inj y ((lk_len _ _).trans (lk_len _ _).symm)).2
  obtain rfl : i = i' := by have := congrArg List.length y; rw [qs_len l lt, qs_len l' lt'] at this; omega
  have q : ∀ j ≤ i, qs stub no (j + 1) = qs stub' no' (j + 1) := fun j le => by
    induction le using Nat.decreasingInduction with
    | self => exact y
    | of_succ j u ih => exact (List.append_inj ih ((qs_len l (by omega)).trans (qs_len l' (by omega)).symm)).1
  have an : ∀ j < i, (R j).pt = (R' j).pt → (R j).ans = (R' j).ans := fun j u v => Option.some.inj ((a1 j u).symm.trans (v ▸ b1 j u))
  have pt : ∀ j ≤ i, lkOf R j = lkOf R' j → (R j).pt = (R' j).pt := fun j u v => by
    obtain ⟨_, c⟩ := a2 j u
    obtain ⟨_, d⟩ := b2 j u
    rw [v, q j u, d] at c
    exact (Prod.mk.inj (Option.some.inj c)).1.symm
  have all : ∀ j ≤ i, (R j).pt = (R' j).pt := fun j => by
    induction j with
    | zero => exact fun u => pt 0 u rfl
    | succ j ih => exact fun u => pt _ u (congrArg lnk (an j u (ih (by omega))))
  exact ⟨rfl, rfl, (List.append_inj (List.append_inj (List.append_inj (q 0 i.zero_le) rfl).2 (by simp [l, l'])).2 (by simp)).1, all, fun j u => an j u (all j u.le)⟩
theorem early0 {Bf} (O : Ord g Bf) {ty : Str} {x y : Str × List Pt} (h : ∀ i < 7, Stp g (ty ++ (x.1 ++ y.1)) stub no (x.2 ++ y.2) R i) (l : stub.length = 420)
    (k : ty.length = 32 ∧ x.1.length = 32 ∧ y.1.length = 32) (tx : Top g Bf x) (ty' : Top g Bf y) : ∀ i < 7, ∀ p ∈ (R i).deps, Bf p (R i).pt := by
  intro i lt
  have ln : ∀ i < 7, (ty ++ (x.1 ++ y.1) ++ (lkOf R i ++ qs stub no (i + 1))).length = 192 + 64 * i := fun i u => by
    simp [k, lk_len, qs_len l u]; omega
  induction i with
  | zero =>
    obtain ⟨ds, a, -, -, e⟩ := h 0 lt
    rw [e]
    refine List.forall_mem_append.2 ⟨fun p m => (go_all O a p m).resolve_left nofun, List.forall_mem_append.2
      ⟨tx.bf O fun _ _ u v => gb_win O a roles.2.2.2 u 0 0 32 (by simp) (by rw [ln 0 lt]) (by rw [ln 0 lt]; omega) (.inl ?_),
        ty'.bf O fun _ _ u v => gb_win O a roles.2.2.2 u 0 32 64 (by simp) (by rw [ln 0 lt]) (by rw [ln 0 lt]; omega) (.inl ?_)⟩⟩
    · rw [List.append_assoc, List.drop_left' k.1, List.append_assoc, List.take_left' k.2.1, v]
    · rw [← List.append_assoc ty, List.append_assoc, List.drop_left' (by simp [k]), List.take_left' k.2.2, v]
  | succ i ih =>
    obtain ⟨ds, a, -, -, e⟩ := h _ lt
    have u := (h i (by omega)).choose_spec.2.1
    have w : ((ty ++ (x.1 ++ y.1) ++ (lkOf R (i + 1) ++ qs stub no (i + 1 + 1))).drop 96).take 32 = lnk (R i).ans := by
      rw [List.drop_left' (by simp [k]), List.take_left' (lk_len _ _)]; rfl
    have b : Bf (R i).pt (R (i + 1)).pt := by
      by_cases s : i = 4
      · exact gb_str O a roles.2.2.2 u (by rw [ln _ lt, s]) w
      · exact gb_win O a roles.2.2.2 u (if i % 5 = 0 then 1 else 0) (16 * (i % 5)) 96 (by simp; omega) (by rw [ln _ lt]; split <;> omega)
          (by rw [ln _ lt]; split <;> omega) (.inr w)
    rw [e]
    exact List.forall_mem_append.2 ⟨fun p m => (go_all O a p m).resolve_left nofun,
      List.forall_mem_cons.2 ⟨b, fun p m => O.trans (ih (by omega) p m) b⟩⟩
/-- What octet tests. -/
structure Is (g : Log) (o : Oc) (x : Stmt) (no : ℕ) : Prop where
  mem : x ∈ o.xs
  fits : x.Fits
  g0 : x.g = 8 * no
  len : o.xs.length = min 8 ((x.n + 1) / 2 - 8 * no) ∧ o.rs.length = 7
  each : ∀ j (h : j < o.xs.length), (o.xs[j].pre = x.pre ∧ o.xs[j].recs = x.recs ∧ o.xs[j].nx = x.nx ∧ o.xs[j].nr = x.nr) ∧
    o.xs[j].stub = x.stub ∧ o.xs[j].g = 8 * no + j
  stp : ∀ i < 7, Stp g (x.ty ++ (x.nx ++ x.nr)) x.stub no x.deps o.rd i
theorem octet_is {st no o} (h : octet g st no = some o) : o.xs = (st.drop (8 * no)).take 8 ∧ Is g o (o.xs.headD default) no := by
  simp only [octet, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨a, b, c⟩, d⟩, u, e, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  dsimp only
  generalize (st.drop (8 * no)).take 8 = xs at *
  have d := fun j (h : j < xs.length) => d (xs[j], j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h))
  cases xs with
  | nil => cases b
  | cons x t => exact ⟨.head _, a, (d 0 b).2.2, ⟨c, (rnds_spec e).1⟩, d, (rnds_spec e).2.2⟩
variable {o o' : Oc} {x x' : Stmt}
theorem Is.lens (h : Is g o x no) : (x.ty.length = 32 ∧ x.nx.length = 32 ∧ x.nr.length = 32) ∧ x.stub.length = 420 ∧ no < 256 := by
  obtain ⟨a, b, -⟩ := h.fits
  have := h.g0
  simp only [List.map, List.cons.injEq] at b
  omega
/-- The digest of round i is at bytes 64-123 of its point; the last byte is i + 1. -/
theorem Is.digest (h : Is g o x no) {i} (lt : i < 7) : ((o.rd i).pt.drop 64).take 60 = (x.stub.drop (60 * i)).take 60 ∧ (o.rd i).pt[127]! = Fin.ofNat 256 (i + 1) := by
  have e := (h.stp i lt).tail h.lens.2.1 lt
  have l : ((x.stub.drop (60 * i)).take 60).length = 60 := by simp [h.lens.2.1]; omega
  refine ⟨by rw [e, qd, List.take_left' l], ?_⟩
  rw [getElem!_def, show 127 = 64 + 63 from rfl, ← List.getElem?_drop, e, qd, List.getElem?_append_right (by omega), l]; rfl
theorem early {Bf pid so} (O : Ord g Bf) (h : Is g o x no) (b : ∀ x ∈ o.xs, Bnd pid so g x) (i) : ∀ p ∈ (o.rd i).deps, Bf p (o.rd i).pt := by
  obtain ⟨p, q, a1, a2, a3, -⟩ := b x h.mem
  by_cases lt : i < 7
  · exact early0 O (x := (x.nx, p)) (y := (x.nr, q)) (a3 ▸ h.stp) h.lens.2.1 h.lens.1 (dig_top O a1) (nr_top O a2) i lt
  · rw [Oc.rd, List.getD_eq_default _ _ (by have := h.len.2; omega)]; nofun
theorem back {pid : Str} {so} (lp : pid.length = 31) (j0 : Inj g0) (h : Is g o x no) (h' : Is g' o' x' no') (b : ∀ x ∈ o.xs, Bnd pid so g x)
    (b' : ∀ x ∈ o'.xs, Bnd pid so g' x) {i i'} (lt : i < 7) (lt' : i' < 7) (e : ∀ p ∈ (o.rd i).deps, g0 p = g p)
    (e' : ∀ p ∈ (o'.rd i').deps, g0 p = g' p) (u : (o.rd i).pt = (o'.rd i').pt) :
    i = i' ∧ o.bare = o'.bare ∧ (∀ j ≤ i, (o.rd j).pt = (o'.rd j).pt) ∧ ∀ j < i, o.an j = o'.an j := by
  obtain ⟨⟨l1, l2, l3⟩, l4, l5⟩ := h.lens
  obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := h'.lens
  obtain ⟨c1, c2, c3, c4, c5⟩ := back0 j0 h.stp h'.stp l4 m4 (by simp [*]) lt lt' e e' u
  obtain rfl := le_inj (by omega) (by omega) c3
  obtain ⟨nx, nr⟩ := List.append_inj (List.append_inj c2 (l1.trans m1.symm)).2 (l2.trans m2.symm)
  obtain ⟨p, q, a1, a2, a3, a4⟩ := b x h.mem
  obtain ⟨p', q', b1, b2, b3, b4⟩ := b' x' h'.mem
  have s := fun y m => e y (dd_sub h.stp (j := 0) i.zero_le lt (a3 ▸ m : y ∈ x.deps))
  have s' := fun y m => e' y (dd_sub h'.stp (j := 0) i'.zero_le lt' (b3 ▸ m : y ∈ x'.deps))
  have pre := dig_inj j0 roles.1 (dig_loc a1 fun y m => s y (List.mem_append_left _ m)) (dig_loc b1 fun y m => s' y (List.mem_append_left _ m)) nx
  have recs := List.reverse_injective (nr_inj j0 lp (nr_loc a2 fun y m => s y (List.mem_append_right _ m))
    (nr_loc b2 fun y m => s' y (List.mem_append_right _ m)) nr)
  have n : x.n = x'.n := congrArg Stmt.n (a₁ := x.bare) (a₂ := x'.bare) (show x.bare = x'.bare by rw [a4, b4, pre, recs, nx, nr, h.g0, h'.g0])
  refine ⟨c1, List.ext_getElem (by simp [Oc.bare, h.len.1, h'.len.1, n]) fun j v v' => ?_, c4, fun j v => by rw [Oc.an_eq, Oc.an_eq, c5 j v]⟩
  simp only [Oc.bare, List.length_map] at v v'
  obtain ⟨⟨d1, d2, d3, d4⟩, -, d5⟩ := h.each j v
  obtain ⟨⟨f1, f2, f3, f4⟩, -, f5⟩ := h'.each j v'
  obtain ⟨_, _, -, -, -, t⟩ := b _ (List.getElem_mem v)
  obtain ⟨_, _, -, -, -, t'⟩ := b' _ (List.getElem_mem v')
  simp only [Oc.bare, List.getElem_map]
  rw [t, t', d1, d2, d3, d4, d5, f1, f2, f3, f4, f5, pre, recs, nx, nr]
/-- For the glue: the octets hold all statements. -/
theorem octets_spec {st os} (h : octets g st = some os) : (∀ o ∈ os, ∃ no, octet g st no = some o) ∧ (∀ o ∈ os, o.xs ⊆ st) ∧ ∀ x ∈ st, ∃ o ∈ os, x ∈ o.xs := by
  have key : ∀ (l : List ℕ) os, l.mapM (octet g st) = some os → (∀ o ∈ os, ∃ no, octet g st no = some o) ∧ ∀ no ∈ l, ∃ o ∈ os, octet g st no = some o := fun l => by
    induction l with
    | nil => rintro _ ⟨⟩; exact ⟨nofun, nofun⟩
    | cons n l ih =>
      intro os h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨o, a, t, b, rfl⟩ := h
      exact ⟨List.forall_mem_cons.2 ⟨⟨n, a⟩, (ih t b).1⟩, List.forall_mem_cons.2 ⟨⟨o, .head _, a⟩, fun m u => ((ih t b).2 m u).imp fun _ => .imp_left (.tail _)⟩⟩
  obtain ⟨a, b⟩ := key _ _ h
  refine ⟨a, fun o m y u => ?_, fun y m => ?_⟩
  · obtain ⟨_, e⟩ := a o m
    exact List.mem_of_mem_drop (List.mem_of_mem_take ((octet_is e).1 ▸ u))
  · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    obtain ⟨o, u, e⟩ := b (i / 8) (List.mem_range.2 (by omega))
    refine ⟨o, u, (octet_is e).1 ▸ List.mem_iff_getElem.2 ⟨i % 8, by simp; omega, ?_⟩⟩
    simp [Nat.div_add_mod]
end CallFormat
end ByteValidator
