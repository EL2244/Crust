import InBandCounted.PlayCosts
/-! The terms of the recursive play -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {rs : List Nat} {w ε : Nat} {D D' : List T} {e : Entry U T}
local notation "ET" => envT (U := U) S rs
macro "psz" : tactic => `(tactic| simp [tm, tm0, sigKey, Payee.get, Keys.full, Full.pk, envT, keys, Tm.parts, Tm.partss, NatCast.natCast, Nat.cast])
theorem ord_mem {x} (g : x ∈ order .h ((ET).K e.a) e.q e.z e.dec) : x.1 ∈ e.q.ins.map Sum.inl ++ e.q.outs.map Sum.inr :=
  List.fst_mem_of_mem_zipIdx ((List.mem_insertionSort _).1 g)
def FO (w : Nat) (Y : Form) : Prop := Y.pairs.length ≤ w ∧ Y.eff.args.length ≤ w
theorem forms_snd (ch : Chain) : (forms ch).map (·.2) = ch.flatten := by
  unfold forms; generalize 0 = k; induction ch generalizing k with
  | nil => rfl
  | cons b l ih => simp [ih, Function.comp_def]
theorem ins_len (x) : ∀ l, (PrunedLedger.ins x l).length ≤ l.length + 1
  | [] => le_rfl | y :: l => by have := ins_len x l; unfold PrunedLedger.ins; split; simp; split <;> simp; omega
theorem gaps_len (s : List Nat) : (gaps s).length ≤ s.length + 1 := by
  have : (s.foldr PrunedLedger.ins []).length ≤ s.length := by
    induction s with | nil => rfl | cons a s ih => exact (ins_len _ _).trans (Nat.succ_le_succ ih)
  simpa [gaps] using this
theorem q_pk (a k) : Rq D [tm P ET (.pk a k)] 16 := .sz _ (by psz)
def NI (D : List T) (N : Note T) : Prop := In D N.pk ∧ In D N.ψ ∧ In D N.rcm
theorem NI.mono {N} (h : NI D N) (s : D ⊆ D') : NI D' N := ⟨h.1.mono s, h.2.1.mono s, h.2.2.mono s⟩
theorem NI.cm {N} (h : NI D N) : Rq D [(N.tri .h).cm .h] 3 := ((h.2.2.rq.cons h.1.rq).h.cons (h.2.1.rq.cons .w)).h
theorem q_nf (x : NT U) (h : NI D x.N) {fs : List Nat} {m} (l : fs.length ≤ m) : Rq D (fs.map fun f => tm P ET (x.nf f)) (15 + m * 2) :=
  .next (a := [(((ET).K x.a).full Tm.h x.k ⟨.w 0, 0, x.N.ψ, x.N.rcm⟩).mk' Tm.h]) ((Rq.sz (c := 6) _ (by psz)).cons
    ((Rq.sz (c := 8) _ (by psz)).cons (h.2.2.rq.cons h.2.1.rq))).h fun _ _ g => .map _ l fun _ _ => ((g _ (.head _)).rq.cons .w).h
variable (P S rs w ε) in
/-- a plan whose request, and the nullifiers of its inputs below epoch ε, are paid for -/
structure EI (D : List T) (e : Entry U T) : Prop where
  n : e.q.n ≤ w
  b : ∀ y ∈ ((ET).K e.a).hk :: e.z :: e.q.args, In D y
  f : ∀ x ∈ e.q.ins, ∀ f < ε, In D (tm P ET (NT.nf ⟨e.a, x.1, x.2⟩ f))
theorem EI.mono (h : EI P S rs w ε D e) (s : D ⊆ D') : EI P S rs w ε D' e :=
  ⟨h.n, fun y m => (h.b y m).mono s, fun x m f l => (h.f x m f l).mono s⟩
section
variable (h : EI P S rs w ε D e)
include h
theorem EI.ins {x} (m : x ∈ e.q.ins) : NI D x.2 := by
  refine ⟨h.b _ ?_, h.b _ ?_, h.b _ ?_⟩ <;> simp only [Req.args, List.mem_cons, List.mem_append, List.mem_flatMap] <;>
    exact .inr (.inr (.inl (.inl (.inl (.inl (.inr ⟨x, m, by simp⟩))))))
theorem EI.out {x} (m : x ∈ e.q.outs) : In D x.1 := h.b _ (by
  simp only [Req.args, List.mem_cons, List.mem_append, List.mem_flatMap]
  exact .inr (.inr (.inl (.inl (.inl (.inr (.inr ⟨x, m, by simp⟩)))))))
theorem EI.pks : In D e.q.pks := h.b _ (by simp [Req.args])
theorem EI.co (r i) : Rq D [coin .h ((ET).K e.a) e.q e.z r i] 2 := ((Rq.of h.b).app .w).h
theorem EI.rho : Rq D [rho .h ((ET).K e.a) e.q e.z e.dec] 6 := by
  refine ((h.co _ _).cons (d := 3) ?_).h
  unfold ground; split; exact Rq.w.h.le (by omega)
  split; swap; exact Rq.w.le (by omega)
  obtain ⟨y, a, b⟩ := List.exists_of_findSome?_eq_some ‹_›
  have := ord_mem (S := S) (rs := rs) a; rw [Sum.getLeft?_eq_some_iff.1 b] at this
  exact (h.ins (by simpa using this)).cm
theorem EI.ocm {y} (g : In D y) (i v) : Rq D [tm P ET (.cm e (some i) y v)] 14 :=
  (((h.co _ _).cons g.rq).h.cons ((h.rho.cons (h.co _ _)).h.cons .w)).h
theorem EI.item {x} (g : x ∈ items .h ((ET).K e.a) e.q e.z e.dec) :
    Rq D [alpha .h x.d.spend x.d.θ ((x.d.N.tri .h).cm .h)] 17 ∧ Rq D [x.β] 6 := by
  obtain ⟨⟨y, i⟩, a, rfl⟩ := List.mem_map.1 g
  have := ord_mem (S := S) (rs := rs) a
  rcases y with y | y
  · exact ⟨((h.co _ _).cons (h.ins (by simpa using this)).cm).h.le (by omega), .sz _ (by psz)⟩
  · exact ⟨((h.co _ _).cons (((h.co _ _).cons (h.out (by simpa using this)).rq).h.cons
      ((h.rho.cons (h.co _ _)).h.cons .w)).h).h, (h.co _ _).le (by omega)⟩
theorem EI.A (j) : Rq D [tm P ET (.A e j)] (34 * P.C + 25) := by
  show Rq D [(popen P Tm.h ((ET).K e.a) e.q e.z e.dec j).desc Tm.h] _
  have ch : ∀ x ∈ chunk P (items .h ((ET).K e.a) e.q e.z e.dec) j, _ := fun x g =>
    h.item (List.mem_of_mem_drop (List.mem_of_mem_take g))
  have ln : (chunk P (items .h ((ET).K e.a) e.q e.z e.dec) j).length ≤ P.C := List.length_take_le _ _
  refine ((((h.co _ _).cons (Rq.w.cons .w)).h.cons (Rq.map (n := 2 * P.C) (c := 8) _ ?_ fun b m => (Rq.w.cons (d := 6) ?_).h)).h.cons
    ((((Rq.map (n := P.C) (c := 17) _ (by simpa [dcell] using ln) (List.forall_mem_map.2 fun x m => (ch x m).1)).app
      (d := 1) ⟨[.w 0], fun x m => List.eq_of_mem_replicate m ▸ List.subset_append_left .., le_rfl⟩).app (d := 6) ?_).h.cons
      (h.rho.cons (Rq.w.cons (Rq.w.cons .w)))).h).h.le (by nlinarith)
  · simp only [dcell, vacantβ, List.length_map, List.length_append, List.length_range]; omega
  · simp only [dcell, vacantβ, List.mem_map, List.mem_append] at m
    rcases m with ⟨x, g, rfl⟩ | ⟨_, -, rfl⟩; exacts [(ch x g).2, (h.co _ _).le (by omega)]
  · simp only [dcell]; split; swap; exact Rq.w.le (by omega)
    rename_i f g; split at g <;> cases g
    exact (((h.co _ _).cons h.pks.rq).h.cons (Rq.w.cons .w)).h
end
def cw (P : Params) (w : Nat) := (w + P.C - 1) / P.C
variable (P S rs w) in
/-- what is paid for when a plan is named -/
def namedT (e : Entry U T) : List T := (List.range (cw P w + 1)).map (fun j => tm P ET (.A e j)) ++
  e.q.outs.zipIdx.map (fun o => tm P ET (.cm e (some o.2) o.1.1 o.1.2)) ++ (List.range (w + 1)).map (e.co ET 3) ++
  [.h .own [e.co ET 7 2, e.q.pks], tm P ET (.r 0), .w 0]
def cplan (P : Params) (w : Nat) := (cw P w + 1) * (34 * P.C + 25) + 18 * w + 11
theorem EI.named (h : EI P S rs w ε D e) : Rq D (namedT P S rs w e) ((cw P w + 1) * (34 * P.C + 25) + 16 * w + 9) :=
  ((((Rq.map (n := cw P w + 1) _ (by simp) fun j _ => h.A j).app (Rq.map (n := w) _ (by have := h.n; simp [Req.n] at *; omega) fun o m =>
    h.ocm (h.out (List.fst_mem_of_mem_zipIdx m)) _ _)).app (Rq.map (n := w + 1) _ (by simp) fun i _ => h.co 3 i)).app
    (((h.co _ _).cons h.pks.rq).h.cons ((Rq.sz (c := 3) _ (by psz)).cons .w))).le (by omega)
theorem mem_numT {x} (h : x ∈ e.ord ET) : x.2 < e.q.n ∧ ∀ y, x.1 = .inr y → (y, x.2) ∈ e.q.outs.zipIdx e.q.ins.length := by
  have h := (List.mem_insertionSort _).1 h
  refine ⟨by simpa [Req.n] using List.snd_lt_of_mem_zipIdx h, ?_⟩
  simp only [List.zipIdx_append, List.zipIdx_map, List.mem_append, List.mem_map, List.length_map, Nat.zero_add] at h
  rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · simp
  · simpa using hy
variable (P S rs w ε) in
def PI (D : List T) (e : Entry U T) : Prop := EI P S rs w ε D e ∧ ∀ y ∈ namedT P S rs w e, In D y
section
variable (h : PI P S rs w ε D e)
include h
theorem PI.A {j} (l : j ≤ cw P w) : In D (tm P ET (.A e j)) := h.2 _ (by simp [namedT]; exact .inl ⟨j, by omega, rfl⟩)
theorem PI.o {i o} (g : e.q.outs[i]? = some o) : In D (tm P ET (.cm e (some i) o.1 o.2)) := h.2 _ (List.mem_append_left _
  (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(o, i), List.mem_zipIdx_iff_getElem?.2 g, rfl⟩))))
theorem PI.own : In D (.h .own [e.co ET 7 2, e.q.pks]) := h.2 _ (by simp [namedT])
theorem PI.last : In D (tm P ET (.A e (e.q.c P - 1))) :=
  h.A ((Nat.sub_le ..).trans (Nat.div_le_div_right (by have := h.1.n; omega)))
theorem PI.tg {y f q b} (l : y + 1 < ε) : In D (tm P ET (rid ET e y f (.tg q b))) := by
  simp only [rid]; split
  · rename_i x i g
    exact h.1.f x (by simpa using ord_mem (S := S) (rs := rs) (List.mem_of_getElem? g)) _ (by cases b <;> simp <;> omega)
  · rename_i x i g
    have := h.o (List.mem_zipIdx_iff_le_and_getElem?_sub.1 ((mem_numT (List.mem_of_getElem? g)).2 x rfl)).2
    split; exacts [in_h this _ (.tail _ (.head _)), this]
  · exact h.2 _ (by simp [namedT])
theorem PI.rc (q) : In D (e.co ET 3 (actAt ET e q)) := h.2 _ (List.mem_append_left _ (List.mem_append_right _
  (List.mem_map_of_mem (List.mem_range.2 (by
    simp only [actAt, List.getD, List.getElem?_map]
    cases g : (e.ord ET)[q]?; simp
    have := (mem_numT (List.mem_of_getElem? g)).1; have := h.1.n; simp; omega)))))
theorem PI.cms (y f) : Rq D [tm P ET (rid ET e y f .cms)] 2 := (h.own.rq.cons (h.last.rq.cons .w)).h
theorem PI.chg (f) : NI D (e.change P ET f) := by
  refine ⟨h.1.pks, ?_, in_h h.own _ (.head _)⟩
  simp only [Entry.change, Entry.eff, Entry.plan, plan, Eff.a, List.getD, List.getElem?_map]
  cases g : (List.range (e.q.c P))[e.q.c P - 1]?; exact h.2 (.w 0) (by simp [namedT])
  obtain ⟨_, g⟩ := List.getElem?_eq_some_iff.1 g; rw [List.getElem_range] at g; subst g; exact h.last
theorem PI.out (i) : NI D ((e.out ET i).getD .zero) := by
  have z : In D (.w 0) := h.2 _ (by simp [namedT])
  unfold Entry.out; cases g : e.q.outs[i]?; exact ⟨z, z, z⟩
  exact ⟨h.1.out (List.mem_of_getElem? g), in_h (h.o g) _ (.tail _ (.head _)), in_h (in_h (h.o g) _ (.head _)) _ (.head _)⟩
end
/-! ### Anchors -/
theorem partss_app : ∀ a b : List T, Tm.partss (a ++ b) = Tm.partss a ++ Tm.partss b ∧ Tm.hids (a ++ b) = (Tm.hids a || Tm.hids b)
  | [], _ => ⟨rfl, rfl⟩ | x :: a, b => by simp [Tm.partss, Tm.hids, partss_app a b, Bool.or_assoc]
theorem tree_parts (t) : ∀ d (l : List T), (treeT t d l).parts.length ≤ (Tm.partss l).length + d * (2 * l.length) + 1 ∧
    (Tm.hids l = false → (treeT t d l).hid = false)
  | d, [] => by cases d <;> simp [treeT, Tm.parts, Tm.hid]
  | 0, x :: _ => ⟨by simp [treeT, Tm.partss]; omega, fun h => (Bool.or_eq_false_iff.1 h).1⟩
  | d + 1, x :: l => by
    have a := tree_parts t d ((x :: l).take (2 ^ d)); have b := tree_parts t d ((x :: l).drop (2 ^ d))
    have c := partss_app ((x :: l).take (2 ^ d)) ((x :: l).drop (2 ^ d))
    have e := List.length_append (as := (x :: l).take (2 ^ d)) (bs := (x :: l).drop (2 ^ d))
    rw [List.take_append_drop] at c e
    have : 0 < (x :: l).length := by simp
    have f : d * (2 * (x :: l).length) = d * (2 * ((x :: l).take (2 ^ d)).length) + d * (2 * ((x :: l).drop (2 ^ d)).length) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← e]
    rw [treeT, Nat.succ_mul, c.1, c.2, Bool.or_eq_false_iff]
    simp only [Tm.parts, Tm.partss, Tm.hid, Tm.hids, List.length_cons (a := Tm.h ..), List.length_append, List.length_nil]
    exact ⟨by omega, fun h => by simp [a.2 h.1, b.2 h.2]⟩
theorem partss_le {c} : ∀ l : List T, (∀ x ∈ l, x.parts.length ≤ c ∧ x.hid = false) → (Tm.partss l).length ≤ c * l.length ∧ Tm.hids l = false
  | [], _ => ⟨le_rfl, rfl⟩
  | x :: l, h => by
    have := partss_le l fun y m => h y (.tail _ m); have := h x (.head _)
    simp only [Tm.partss, Tm.hids, List.length_append, List.length_cons, Nat.mul_succ, *]; exact ⟨by omega, rfl⟩
theorem forest_parts (t) {c a b} (ls : List (List T)) (h : ∀ l ∈ ls, ∀ x ∈ l, x.parts.length ≤ c ∧ x.hid = false)
    (ha : ls.flatten.length ≤ a) (hb : ls.length ≤ b) :
    (forestT P t ls).parts.length ≤ (c + 2 * P.d) * a + (1 + 2 * P.d') * b + 1 ∧ (forestT P t ls).hid = false := by
  have : (Tm.partss (ls.map (treeT t P.d))).length ≤ (c + 2 * P.d) * ls.flatten.length + ls.length ∧
      Tm.hids (ls.map (treeT t P.d)) = false := by
    clear ha hb
    induction ls with
    | nil => exact ⟨Nat.zero_le _, rfl⟩
    | cons l ls ih =>
      have := ih fun y m => h y (.tail _ m); have a := partss_le l (h l (.head _)); have b := tree_parts t P.d l
      simp only [List.map_cons, Tm.partss, Tm.hids, List.length_append, List.flatten_cons, List.length_cons, b.2 a.2, this.2]
      exact ⟨by nlinarith [a.1, b.1, this.1], rfl⟩
  have g := tree_parts t P.d' (ls.map (treeT t P.d))
  have := Nat.mul_le_mul_left (c + 2 * P.d) ha; have := Nat.mul_le_mul_left (1 + 2 * P.d') hb
  exact ⟨by rw [List.length_map] at g; unfold forestT; nlinarith [g.1, this], g.2 (And.right ‹_›)⟩
theorem sum_filter (l : List PrunedLedger.Shown) : ∀ k, ((List.range k).map fun f => (l.filter (·.y = f)).length + 1).sum ≤
    (l.filter (·.y < k)).length + k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have := sum_filter l k
    have : (l.filter (·.y < k)).length + (l.filter (·.y = k)).length ≤ (l.filter (·.y < k + 1)).length := by
      clear this; induction l with
      | nil => exact le_rfl
      | cons a l ih => simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> (try simp only [List.length_cons]) <;> omega
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
/-- an anchor over at most n blocks of at most w forms with at most w pairs -/
def can (P : Params) (n w : Nat) := (1 + 2 * P.d) * (n * w * (w + 1)) + (1 + 2 * P.d') * (P.L + 1 + n) +
  (3 + 2 * P.d) * (n * w * w + n) + (1 + 2 * P.d') * n + 4
theorem q_an {n} {ch : Chain} (a : ch.length ≤ P.L + 1 + n) (b : ch.flatten.length ≤ n * w) (c : ∀ Y ∈ ch.flatten, FO w Y) :
    Rq D [anchorT P ch] (can P n w) ∧ (anchorT P ch).hid = false := by
  have ep' : ep P ch.length ≤ n := (Nat.div_le_self ..).trans (by omega)
  have f := forest_parts (P := P) .nd (c := 1) (a := n * w * (w + 1)) (ch.map fun b => (leaves b).map .w) (by simp [Tm.parts, Tm.hid])
    (by
      have : (ch.map fun b => (leaves b).map (Tm.w (τ := Tag))).flatten = (leaves ch.flatten).map .w := by
        clear * -; induction ch with | nil => rfl | cons b l ih => simp only [List.map_cons, List.flatten_cons, ih]; simp [leaves]
      rw [this, List.length_map]; exact fm_len _ b fun Y m => by simpa using (c Y m).1) (by simpa using a)
  have sh : (shown P ch).length ≤ n * w * w := fm_len _ (by rw [← List.length_map (·.2), forms_snd]; exact b) fun x g => by
    simpa using (c x.2 (forms_snd ch ▸ List.mem_map_of_mem g)).1
  have g := forest_parts (P := P) .hn (c := 3) (a := n * w * w + n) (b := n) ((List.range (ep P ch.length)).map fun f =>
    (gaps (F P ch f)).map fun g => .h .gap [.w g.1, .w g.2]) (List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => ⟨le_rfl, rfl⟩) (by
      rw [List.length_flatten, List.map_map]
      refine (List.sum_le_sum fun f _ => ?_).trans ((sum_filter (shown P ch) _).trans
        (add_le_add ((List.length_filter_le ..).trans sh) ep'))
      simpa [F] using gaps_len (F P ch f)) (by simpa using ep')
  refine ⟨.sz _ ?_, by simp only [anchorT, Tm.hid, Tm.hids, f.2, g.2]; rfl⟩
  have := f.1; have := g.1
  simp only [anchorT, Tm.parts, Tm.partss, List.length_cons, List.length_append, List.length_nil, can]; omega
end PrivacyGame.Recursive
