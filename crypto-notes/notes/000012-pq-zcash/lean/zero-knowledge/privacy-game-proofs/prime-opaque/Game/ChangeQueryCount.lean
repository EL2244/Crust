import Counted.PlayCosts
import Game.ChangePrivacy
/-! # The game: Q and Z from the size of A -/
namespace PrivacyGame.PrimeChange
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false
variable [Dial] {U : Nat} {P : Par} {s t : Bool} {w ε n x Pm Z : Nat} {D D' : List T} {e : TE U} {h : Hon U} {C : Pub (sig U)} {a : Aux}
  {q : Query (sig U)} {ad ad' : Fin U → Nat} {L : Led}
local notation "G" => sig U
local notation "TW" => Tw Pm Z
def SO (w : Nat) (p : Side G) : Prop := p.slots.length ≤ w ∧ (ids p.info).length ≤ w ∧ p.memo.length ≤ w ∧ p.info.length ≤ w
def Wi (w : Nat) : Ins G → Prop | .pay _ p .. => SO w p | .ask lo hi _ => hi - lo ≤ w | _ => True
/-- slots, own transparent inputs, epochs asked and members of a Build at most w; words of a block at most w² -/
def Wq (w : Nat) : Query G → Prop
  | .seen i _ => ∀ d, Wi w (i d) | .unseen _ i => Wi w i | .build _ x _ => (x false).length ≤ w
  | .block b => (vals b).length ≤ w * w | _ => True
def Wc (w : Nat) : Own → Prop | .ask c => c.2.length ≤ w | .step _ D => D.length ≤ w ∧ ∀ c ∈ D, c.2.length ≤ w
macro "tsz" : tactic => `(tactic| (simp [tm, hn, mint, coin, pk, nk, ak, avk, drv, Note.zero, Tm.parts, Tm.partss, NatCast.natCast, Nat.cast] <;> omega))
theorem TwOf.eachw {α β} {f : α → M β} {Θ : β → List T → Prop} (mo : ∀ b D D', D ⊆ D' → Θ b D → Θ b D') (c : α → Nat) :
    ∀ (l : List α) {D}, (∀ a ∈ l, TW D (f a) 0 (c a) Θ) → TW D (each f l) 0 (l.map c).sum fun r D => ∀ b ∈ r, Θ b D
  | [], _, _ => .pure fun _ _ => nofun
  | a :: l, _, h => (h a (.head _)).bind (p' := 0) fun _ _ s g => (TwOf.eachw mo c l fun b m => (h b (.tail _ m)).mono s).bind (p' := 0) (z' := 0)
      fun _ _ s' g' => .pure fun _ s'' => List.forall_mem_cons.2 ⟨mo _ _ _ (tr s' s'') g, fun b m => mo _ _ _ s'' (g' b m)⟩
theorem sum_fm {α β} {f : α → List β} {c : β → Nat} {k} : ∀ l : List α, (∀ a ∈ l, ((f a).map c).sum ≤ k) →
    ((l.flatMap f).map c).sum ≤ l.length * k
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have := sum_fm l fun b m => h b (.tail _ m); have := h a (.head _)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul]; omega
structure EI (nm : Prop) (w ε : Nat) (D : List T) (e : TE U) : Prop where
  c : e.c.length ≤ w
  rk : ∀ j ≤ w, In D (tm (e.rk j))
  fw : In D (tm e.fw)
  k : nm → In D e.tx ∧ ∀ k ≤ w, ∀ b, In D (tm (U := U) (.nt b e.t (k + 1) (e.out k) (e.χ b k))) ∧ In D (tm (rid e 0 0 (.X b)))
  id : e.ins.length + e.outs.length ≤ w ∧ ∀ k, (e.out k).1.parts.length ≤ 14
  nf : ∀ {y f}, y ∈ e.ins → f < ε → In D (tm (y.nf f))
  x : In D (tm e.rx)
def NI (D : List T) (y : NT U) : Prop := In D y.N.pk ∧ In D y.N.rcm ∧ In D y.id
theorem NI.mono {y : NT U} (o : NI D y) (g : D ⊆ D') : NI D' y := ⟨o.1.mono g, o.2.1.mono g, o.2.2.mono g⟩
structure HD (w ε : Nat) (D : List T) (ad : Fin U → Nat) (L : Led) (h : Hon U) : Prop where
  a : ∀ y ∈ h.pend, EI False w ε D y.2
  b : ∀ u e, h.plans.lookup u = some e → EI True w ε D e
  x : ∀ y ∈ h.notes, NI D y.2
  k : ∀ v, ∀ k ≤ ad v, In D (tm (.pk v k))
  c : ∀ v ∈ vals L.flatten, In D (.w v)
theorem EI.mono {nm} (e' : EI nm w ε D e) (g : D ⊆ D') : EI nm w ε D' e :=
  have e : ∀ {nm} {e : TE U}, EI nm w ε D e → EI nm w ε D' e := fun e => ⟨e.1, fun j l => (e.2 j l).mono g, e.3.mono g,
    fun x => ⟨(e.4 x).1.mono g, fun j l b => ((e.4 x).2 j l b).imp (·.mono g) (·.mono g)⟩, e.5, fun a b => (e.6 a b).mono g, e.7.mono g⟩
  e e'
theorem HD.mono (o : HD w ε D ad L h) (g : D ⊆ D') (l : ∀ v, ad' v ≤ ad v := by exact fun _ => le_rfl) : HD w ε D' ad' L h :=
  have e : ∀ {nm} {e : TE U}, EI nm w ε D e → EI nm w ε D' e := fun e => ⟨e.1, fun j l => (e.2 j l).mono g, e.3.mono g,
    fun x => ⟨(e.4 x).1.mono g, fun j l b => ((e.4 x).2 j l b).imp (·.mono g) (·.mono g)⟩, e.5, fun a b => (e.6 a b).mono g, e.7.mono g⟩
  ⟨fun y m => e (o.a y m), fun u y m => e (o.b u y m), fun y m => (o.x y m).mono g,
    fun v k c => (o.k v k (c.trans (l v))).mono g, fun v m => (o.c v m).mono g⟩
theorem q_nf (y : NT U) (g : In D y.N.rcm) (g' : In D y.id) {fs : List Nat} {m} (l : fs.length ≤ m) :
    Rq D ((fs.map y.nf).map tm) (4 + m * 2) :=
  List.map_map.symm ▸ .next (a := [mk Tm.h y.N.rcm (nk .h (sT y.a) y.k) y.id]) (g.rq.cons ((Rq.sz (c := 3) _ (by tsz)).cons
    (d := 0) g'.rq)).h fun _ _ g => .map _ l fun _ _ => ((g _ (.head _)).rq.cons .w).h
theorem q_ch (o : EI True w ε D e) (g : In D (tm (.pk e.a 0))) (y v) : Rq D [tm (U := U) (.ch e.t y (tm (.pk e.a 0), v) e.tx)] 6 :=
  ((Rq.sz (c := 4) _ le_rfl).cons (g.rq.cons (Rq.w.cons (o.k trivial).1.rq))).h
theorem q_row (i : ∀ y ∈ e.ins, NI D y) (o : ∀ y ∈ e.outs, y.1.parts.length ≤ 14) {l} (hl : l ⊆ e.rows ++ [xrow .h (zT e.t) e.a e.π e.xo]) (j) : let x := row l j
    Rq D [x.avk, x.ak, x.id, x.N.rcm, x.N.pk] 40 := by
  have π : e.π.parts.length ≤ 11 := by
    rw [TE.π, payer]; cases c : Option.or _ _
    · simp only [Option.elim]; split <;> tsz
    · obtain ⟨z, m, rfl⟩ := List.mem_map.1 ((Option.or_eq_some_iff.1 c).elim List.mem_of_find?_eq_some
        fun c => List.mem_of_head? (Option.ite_none_right_eq_some.1 c.2).2); tsz
  simp only [row, List.getD]; cases c : l[j]?
  · exact (Rq.ws [0, 0, 0, 0, 0] le_rfl).le (by decide)
  have m := hl (List.mem_of_getElem? c)
  simp only [TE.rows, rows, TE.I, List.mem_append, List.mem_map, List.mem_singleton] at m
  obtain ((⟨y, m, rfl⟩ | ⟨y, m, rfl⟩) | rfl) | rfl := m
  rotate_right; exact ((Rq.sz _ π).cons (Rq.w.cons (Rq.w.cons ((Rq.sz (c := 4) _ le_rfl).cons (.sz (c := 14) (tm (.pk e.a 0)) (by tsz)))))).le (by omega)
  · exact ((Rq.sz (c := 6) _ (by tsz)).cons ((Rq.sz (c := 10) _ (by tsz)).cons ((i y m).2.2.rq.cons ((i y m).2.1.rq.cons
      (i y m).1.rq)))).le (by omega)
  · exact ((Rq.sz _ π).cons (Rq.w.cons (Rq.w.cons ((Rq.sz (c := 4) _ (by tsz)).cons
      (.sz _ (o _ (List.fst_mem_of_mem_zipIdx m))))))).le (by omega)
  · exact ((Rq.sz _ π).cons (Rq.w.cons (Rq.w.cons ((Rq.sz (c := 2) _ le_rfl).cons (.sz (c := 14) _ (by tsz)))))).le (by omega)
theorem q_rk (i : ∀ y ∈ e.ins, NI D y) (o : ∀ y ∈ e.outs, y.1.parts.length ≤ 14) (d : ∀ x ∈ (ids e.info).map Tm.w, In D x) {l} (hl : l ⊆ e.rows ++ [xrow .h (zT e.t) e.a e.π e.xo]) (j) :
    Rq D [rkAt .h (zT e.t) e.info l j] 97 ∧ (∀ m, (row l j).N.ψ = .w m → Rq D [fwAt .h (zT e.t) e.info l j] 96) := by
  have au : ∀ D', D ⊆ D' → In D' (row l j).avk → In D' (row l j).id → Rq D' [au .h (zT e.t) e.info l j] 51 := fun _ s g g' =>
    (g.rq.cons ((Rq.sz (c := 3) _ (by tsz)).cons (d := 0) (by
      split; exacts [.of fun x m => (d x m).mono s, .nil])).h).h.le (by omega)
  refine ⟨(q_row i o hl j).next (d := 57) fun _ s g => ?_, fun m c => (q_row i o hl j).next (d := 56) fun _ s g => ?_⟩ <;> simp only [List.forall_mem_cons] at g
  · refine (((Rq.sz (c := 3) _ (by tsz)).cons (d := 1) ?_).h.cons (d := 51) ?_).h <;> split
    exacts [g.2.2.1.rq.le (by omega), g.2.2.2.1.rq.cons (g.2.2.2.2.1.rq.cons .w), g.2.1.rq.le (by omega), au _ s g.1 g.2.2.1]
  · exact ((Rq.w.cons ((g.2.2.2.2.1.rq.cons g.2.2.2.1.rq).h.cons (d := 1) (Rq.cons (c := 1) (c ▸ .w) g.2.2.1.rq))).h.cons (au _ s g.1 g.2.2.1)).h
section
variable (o : EI True w ε D e)
include o
theorem EI.act (q) : e.act q ≤ w := by
  simp only [TE.act, List.getD]; cases g : (perm e.c)[q]?; exact Nat.zero_le _
  exact (List.mem_range.1 ((perm_perm _).subset (List.mem_of_getElem? g))).le.trans o.c
theorem EI.tg {y f q b} (l : y + 1 < ε) : In D (tm (rid e y f (.tg q b))) := by
  simp only [rid]; cases g : e.ins[e.act q]?
  exacts [((o.k trivial).2 _ ((Nat.sub_le ..).trans (o.act q)) b).1, o.nf (List.mem_of_getElem? g) (by have := b.toNat_le; omega)]
end
theorem t_free {nm} (o : EI nm w ε D e) (c : ∀ v ∈ vals L.flatten, In D (.w v)) (l : P.be L.length + 2 ≤ ε) : TW D (freeT P t L e.ins) 0 0 Tt :=
  have z : 0 < ε := Nat.lt_of_lt_of_le (Nat.succ_pos _) l
  (Tw.all _ fun y m => (Tw.each0 _ fun f g => .mem (o.nf m (by simp at g; omega)) c).ret).seq fun _ _ s _ => Tw.all _ fun y m =>
    let g := List.mem_product.1 (show (y.1, y.2) ∈ _ from m)
    (Tw.eqT ((o.nf (List.fst_mem_of_mem_zipIdx g.1) z).mono s) ((o.nf (List.fst_mem_of_mem_zipIdx g.2) z).mono s)).ret
theorem t_enter (o : HD w ε D ad L h) {new} (g : ∀ y ∈ new, NI D y.2) :
    TW D (enter t h new) 0 0 fun h D => HD w ε D ad L h :=
  have o' : HD w ε D ad L { h with notes := h.notes ++ new } := ⟨o.a, o.b, List.forall_mem_append.2 ⟨o.x, g⟩, o.k, o.c⟩
  (Tw.all _ fun y m => let c := List.mem_product.1 (show (y.1, y.2) ∈ _ from m)
    (Tw.eqT (g _ c.1).2.1 (o'.x _ c.2).2.1).seq fun _ _ s _ => (Tw.eqT ((g _ c.1).2.2.mono s) ((o'.x _ c.2).2.2.mono s)).ret).seq fun _ _ s _ => .pure fun _ s' => o'.mono (tr s s')
def adn (K : Book G) (v : Fin U) : Nat := (adrs K v).length
def zx (w ε : Nat) := w + (((w + 1) * 97 + (96 + 97)) + (w * (4 + ε * 2) + 0))
theorem adn_add (K : Book G) (i t a t' a' v) : adn (K.add t a i) v = adn (K.add t' a' i) v ∧ adn K v ≤ adn (K.add t a i) v := by
  cases i <;> simp [adn, adrs, Book.add, List.filter_cons]; split <;> rfl
theorem t_exec (o : HD w ε D (adn (C.K s)) C.L h) (l : P.be C.L.length + 2 ≤ ε) {i} (g : Wi w i) :
    TW D (execT P s t C h i) 0 (zx w ε) fun h D => HD w ε D (adn ((C.K s).add 0 (.inr 0) i)) C.L h := by
  have same : ∀ {h D}, (∀ v, i ≠ .addr v) → HD w ε D (adn (C.K s)) C.L h → ∀ D', D ⊆ D' →
      HD w ε D' (adn ((C.K s).add 0 (.inr 0) i)) C.L h := fun c o _ s => o.mono s fun v => by
    cases i <;> first | exact absurd rfl (c _) | simp [adn, adrs, Book.add]
  cases i <;> simp only [execT] <;> try exact .pure (same nofun o)
  · rename_i v
    refine (Tw.pay (Rq.sz (c := 14) (tm (.pk v (adn (C.K s) v + 1))) (by tsz)) fun D1 s1 g => (Tw.all _ fun k m =>
      (Tw.eqT ((o.k v k (Nat.le_of_lt_succ (List.mem_range.1 m))).mono s1) (g _ (.head _))).ret).seq fun _ _ s2 _ =>
      .pure (z := 0) fun D3 s3 => let o' := o.mono (tr s1 (tr s2 s3)); ⟨o'.a, o'.b, o'.x, fun v' k c => ?_, o'.c⟩).le
      le_rfl (by unfold zx; omega)
    rw [adn, adrs_add] at c; split at c
    · subst v'; rcases Nat.le_succ_iff.1 (by simpa using c) with c | rfl
      exacts [o'.k _ _ c, (g _ (.head _)).mono (tr s2 s3)]
    · exact o'.k _ _ (by simpa [adn] using c)
  · rename_i u p r f
    split; swap; exact .pure (same nofun o)
    have sz : ∀ k, ((entry s C h p (P.em p.info r) (some f)).out k).1.parts.length ≤ 14 := fun k => by
      simp only [TE.out, entry, List.getD, List.getElem?_map]
      cases p.outs[k]?; simp [Tm.parts]
      simp only [Option.map_some, Option.getD_some, adrT]
      generalize Prod.fst (Prod.snd (Prod.snd _)) = z
      cases z; simp [Tm.parts]
      simp only [Sum.elim_inr]; cases List.lookup _ (C.K s).adr <;> tsz
    have ni : ∀ y ∈ (entry s C h p (P.em p.info r) (some f)).ins, NI D y := fun y m => let ⟨_, _, e⟩ := List.mem_filterMap.1 m; o.x _ (look_mem e)
    have ln : (entry s C h p (P.em p.info r) (some f)).ins.length + (entry s C h p (P.em p.info r) (some f)).outs.length ≤ w := by
      have := sl_len p; have := g.1; have := List.length_filterMap_le (h.notes.lookup ·) p.ins; simp [entry]; omega
    have li : (ids (entry s C h p (P.em p.info r) (some f)).info).length ≤ w := g.2.1
    have lc : (entry s C h p (P.em p.info r) (some f)).c.length ≤ w := Nat.zero_le _
    generalize entry s C h p (P.em p.info r) (some f) = e at *
    have so : ∀ y ∈ e.outs, y.1.parts.length ≤ 14 := fun y m => by
      obtain ⟨k, m⟩ := List.mem_iff_getElem?.1 m; simpa [TE.out, m] using sz k
    have rg : ∀ {j}, j ≤ w → j ∈ List.range (w + 1) := fun l => List.mem_range.2 (Nat.lt_succ_of_le l)
    refine Tw.pay (Rq.ws _ li) fun D1 s1 c1 => have q := q_rk (fun y m => (ni y m).mono s1) so c1 (List.subset_append_left ..)
      Tw.pay ((Rq.map (n := w + 1) (List.range (w + 1)) (by simp) fun j _ => (q j).1).app (((q (e.rows.length - 1)).2 (code e.em) (by simp [row, TE.rows, rows]; rfl)).cons
        (q_rk (fun y m => (ni y m).mono s1) so c1 (fun _ => id) e.rows.length).1)) fun D2 s2 c2 =>
      Tw.pay (Rq.flat (n := w) e.ins (by omega) fun y m => have g := (ni y m).mono (tr s1 s2)
          q_nf (m := ε) (fs := List.range ε) y g.2.1 g.2.2 (by simp)) fun D4 s4 c4 =>
      have s1 := tr s1 (tr s2 s4)
      have e' : EI False w ε D4 e := ⟨lc, fun j l => (c2 _ (List.mem_append_left _ (List.mem_map_of_mem (rg l)))).mono s4,
        (c2 _ (List.mem_append_right _ (.head _))).mono s4, nofun, ⟨ln, sz⟩,
        fun m c => c4 _ (List.mem_flatMap.2 ⟨_, m, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.2 c))⟩), (c2 _ (List.mem_append_right _ (.tail _ (.head _)))).mono s4⟩
      (t_free e' (o.mono s1).c l).seq fun _ _ s2 _ => .pure (z := 0) fun D3 s3 => same (h := { h with pend := h.pend ++ [(u, e)] }) nofun
        (let o := o.mono s1; ⟨List.forall_mem_append.2 ⟨o.a, List.forall_mem_singleton.2 e'⟩, o.b, o.x, o.k, o.c⟩) _ (tr s2 s3)
  · cases c : h.pend.lookup _; exact .pure (same nofun o)
    exact (t_free (o.a _ (look_mem c)) o.c l).seq fun _ _ s _ => .pure fun _ s' => same nofun o _ (tr s s')
def nmd (w : Nat) (e : TE U) : List T := e.tx :: tm (rid e 0 0 (.X false)) :: tm (rid e 0 0 (.X true)) :: (List.range (w + 1)).flatMap fun k =>
    [false, true].map fun b => tm (U := U) (.nt b e.t (k + 1) (e.out k) (e.χ b k))
theorem EI.named {nm} (o : EI nm w ε D e) (k : ∀ x ∈ nmd w e, In D x) : EI True w ε D e := ⟨o.1, o.2, o.3, fun _ => ⟨k _ (.head _), fun j c b =>
  ⟨k _ (.tail _ (.tail _ (.tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le c), List.mem_map_of_mem (a := b) (by cases b <;> simp)⟩)))),
    by cases b; exacts [k _ (.tail _ (.head _)), k _ (.tail _ (.tail _ (.head _)))]⟩⟩, o.5, o.6, o.7⟩
theorem q_named (o : EI False w ε D e) : Rq D (nmd w e) (44 * w + 87) :=
  have x := fun {D y} (g : In D y) b => ((Rq.sz (c := 4) (coin .h (zT e.t) 1 0) le_rfl).cons ((Rq.sz (c := 14) (tm (.pk e.a 0)) (by tsz)).cons
    ((Rq.w (n := e.w - e.fm)).cons g.rq))).h (t := b)
  (Rq.next (a := [e.tx]) (d := 0 + (4 + (14 + (1 + 0)) + 1 + (4 + (14 + (1 + 0)) + 1 + (w + 1) * 42))) .w fun _ s g => (g _ (.head _)).rq.cons <| (x (g _ (.head _)) _).cons <| (x (o.x.mono s) _).cons
    (Rq.flat (n := w + 1) (c := 42) _ (by simp) fun k _ => Rq.map (n := 2) (c := 21) _ le_rfl fun b _ =>
      ((Rq.sz (c := 4) _ (by tsz)).cons ((Rq.sz _ (o.id.2 k)).cons (Rq.w.cons (d := 1) (by
        cases b; exact (g _ (.head _)).rq.le (by omega)
        simp only [mint, TE.χ, TE.ψ, List.getD, List.getElem?_map]
        cases c : (List.range _)[e.ins.length + k]?; exact .w
        exact ((o.rk _ ((List.mem_range.1 (List.mem_of_getElem? c)).le.trans o.id.1)).mono s).rq.le (by omega))))).h)).le (by omega)
theorem t_name : ∀ (l : List (Nat × (Bool → Side G))) {h : Hon U} {D m}, HD w ε D ad L h → l.length ≤ m → (∀ y ∈ l, ∀ d, SO w (y.2 d)) →
    TW D (nameT s t l h) 0 (m * (44 * w + 87)) fun h D => HD w ε D ad L h
  | [], _, _, _, o, _, _ => .pure fun _ s => o.mono s
  | y :: l, h, D, m + 1, o, lm, g => by
    have ln : (sl (y.2 s)).length ≤ w := by rw [(sl_perm _).length_eq, List.length_range]; exact (g y (.head _) s).1
    simp only [nameT]
    rw [Nat.succ_mul, Nat.add_comm]
    exact (Tw.got _).seq fun e _ s1 c => (Tw.each0 _ fun j _ => .dec (((o.mono s1).a _ (look_mem c)).rk _
      (List.idxOf_le_length.trans (by omega)))).seq fun co _ s2 _ => let z := (o.mono (tr s1 s2)).a _ (look_mem c)
      have z : EI False w ε _ { e with c := (sl (y.2 s)).map (co.getD · 0), sg := none } := ⟨by simpa using ln, z.2, z.3, nofun, z.5, z.6, z.7⟩
      Tw.pay (q_named z) fun _ s3 k => let o := o.mono (tr s1 (tr s2 s3))
      t_name l ⟨o.a, fun u x b => (look_cases b).elim (o.b u x) fun b => (look_one b.2).2 ▸ (z.mono s3).named k, o.x, o.k, o.c⟩ (by simpa using lm) fun y m => g y (.tail _ m)
theorem t_rest {ℓ vs out xs ok} (o : HD w ε D ad L h) (v : vs.length ≤ w + 1) (y : ∀ y ∈ vs, y.e + 1 < ε) (e1 : 1 < ε)
    (p : ∀ y ∈ (add P C q).pays, ∀ d, SO w (y.2 d)) : TW D (restT P s t C q ℓ vs out xs ok h a) 0 ((w + 1) * 6)
      fun r D => HD w ε D ad L r.2.1 ∧ ∀ l, r.1 ≠ .joined l := by
  unfold restT
  refine (Tw.each (p := 0) (z := 6) (Θ := Tt) _ v fun z m =>
    (Tw.got _).seq fun x _ s1 _ => (Tw.got _).seq fun e _ s2 c => ?_).bind (p' := 0) (z' := 0) fun _ _ s1 _ => (Tw.need _).seq
    fun _ _ s2 _ => (Tw.each0 (Θ := Tt) _ fun u _ => (Tw.got _).seq fun x _ s3 b => (Tw.got _).seq fun e _ s4 c => ?_).seq
    fun os _ s3 _ => .pure fun _ s4 => ⟨let o := o.mono (tr s1 (tr s2 (tr s3 s4))); ⟨o.a, o.b, o.x, o.k, o.c⟩, nofun⟩
  · have g := (o.mono (tr s1 s2)).b _ _ c
    refine Tw.pay (z := 0) (l := [tm (rid e z.e z.f .chg)]) (q_ch g ((o.mono (tr s1 s2)).k _ _ (Nat.zero_le _)) _ _) fun _ s3 k => (Tw.each0 _ fun κ _ => .shw ?_).ret
    rcases κ with _ | _ | _ | _ | _ | _ | _; exacts [(g.rk _ (g.act _)).mono s3, (g.tg (y z m)).mono s3, k _ (.head _), g.fw.mono s3, g.x.mono s3,
      ((g.k trivial).2 0 (Nat.zero_le _) false).2.mono s3, ((g.k trivial).2 0 (Nat.zero_le _) true).2.mono s3]
  · have g := (o.mono (tr s1 (tr s2 (tr s3 s4)))).b _ _ c
    have le := fun q => (Nat.sub_le _ e.ins.length).trans (g.act q)
    exact (Tw.each0 _ fun _ _ => .shw (g.tg e1)).seq fun _ _ a1 _ => Tw.mono ((Tw.each0 _ fun _ _ => .shw (g.tg e1)).seq fun _ _ a1 _ =>
      Tw.mono ((Tw.each0 (Θ := Tt) _ (by exact List.forall_mem_cons.2 ⟨.shw g.fw, List.forall_mem_map.2 fun _ _ => .shw (g.rk _ (g.act _))⟩)).seq fun _ _ a1 _ => Tw.mono
      (Tw.each0 _ fun _ _ => .shw (in_h ((g.k trivial).2 _ (le _) false).1 _ (.head _))).ret a1) a1) a1
theorem t_reveal {ℓ vs out xs ok} (o : HD w ε D ad L h) (nw : (C.vers false q).length ≤ w + 1) (v : vs.length ≤ w + 1) (y : ∀ y ∈ vs, y.e + 1 < ε) (e1 : 1 < ε)
    (p : ∀ y ∈ (add P C q).pays, ∀ d, SO w (y.2 d)) : TW D (revealT P s t C q ℓ vs out xs ok h a) (3 * (w * w) + 10 * w + 20) (88 * (w * w) + 268 * w + 188)
      fun r D => HD w ε D ad L r.2.1 ∧ ∀ l, r.1 ≠ .joined l := by
  unfold revealT; split; swap; exact .pure fun _ s => ⟨o.mono s, nofun⟩
  refine Tw.le (p := 0 + ((w + 1) * (3 * w + 6 + 1) + 0)) (z := (w + 1) * (44 * w + 87) + ((w + 1) * 0 + ((w + 1) * (44 * w + 87) + (w + 1) * 6))) ?_
    (by ring_nf; omega) (by ring_nf; omega)
  refine (t_name _ o ((List.length_filterMap_le ..).trans ((List.length_filter_le ..).trans
    ((List.dedup_sublist _).length_le.trans (by simpa using nw)))) fun y m => p y (List.mem_append_right _ m)).bind fun h D _ o => (Tw.each (Θ := Tt) _
    (by simpa using nw) fun u _ => (Tw.got _).seq fun x _ s1 b => (Tw.got _).seq fun e _ s2 c => ?_).bind fun ms _ s1 l =>
    Tw.pay (Rq.flat (f := fun x => ((h.seal ms).plans.lookup x.1).toList.flatMap (nmd w)) ms (l.trans (by simpa using nw)) fun x _ => ?_) fun _ s2 k =>
    let o := o.mono (tr s1 s2); t_rest (a := { a with sg := a.sg ++ ms }) ⟨o.a, fun u e c => ?_, o.x, o.k, o.c⟩ v y e1 p
  · have g := (o.mono (tr s1 s2)).b _ _ c
    refine (Tw.each0 (Θ := Tt) _ (by exact List.forall_mem_cons.2 ⟨.shw g.fw, List.forall_mem_cons.2 ⟨.shw g.x,
      List.forall_mem_map.2 fun _ _ => .shw (g.rk _ (g.act _))⟩⟩)).seq fun _ _ _ l3 => (Tw.ask ?_).ret
    have : SO w (x false) := p _ (look_mem b) false
    simp [Sg.ser, SO] at *; omega
  · rw [seal_look]; cases c : h.plans.lookup x.1; exact Rq.nil.le (Nat.zero_le _)
    have g := (o.mono s1).b _ _ c
    simpa using q_named (e := TE.seal _ _) ⟨g.1, g.2, g.3, nofun, g.5, g.6, g.7⟩
  · obtain ⟨e, d, rfl⟩ := Option.map_eq_some_iff.1 (seal_look.symm.trans c)
    have g := o.b _ _ d
    cases f : ms.lookup u; simpa [TE.seal] using g
    exact EI.named (nm := False) ⟨g.1, g.2, g.3, nofun, g.5, g.6, g.7⟩ fun z m => k z (List.mem_flatMap.2 ⟨_, look_mem f, by simpa [c, f] using m⟩)
theorem idx_le' {K : Book G} {r v} (e : K.adr.lookup r = some v) : (adrs K v).idxOf r + 1 ≤ adn K v :=
  List.idxOf_lt_length_of_mem (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨look_mem e, by simp⟩, rfl⟩)
def zq (w ε n : Nat) := zx w ε + (88 * (w * w) + 268 * w + 188) + n * 14
theorem t_step {F} (o : HD w ε D (adn (C.K s)) C.L h) (b : PB (SO w) (fun _ => True) x C) (g : Wq w q)
    (c : QO (SO w) (fun _ => True) C.L.length q) (l : x + 1 ≤ n) (he : ε = P.be n + 3) : TW D (stepT P s t F C h a q) (3 * (w * w) + 10 * w + 20) (zq w ε n)
      fun r D => HD w ε D (adn ((C.after P.E q r.1).K s)) (C.after P.E q r.1).L r.2.1 ∧ ∀ l, r.1 = .joined l → l = lands P C a
        (match q with | .block b => b | _ => []) := by
  have lL : P.be C.L.length + 2 ≤ ε := by
    have : P.be C.L.length ≤ P.be n := Nat.div_le_div_right (by have := b.l; omega)
    omega
  obtain ⟨v1, v2, -⟩ := b.vers (E := P.E) c
  have e1 : 1 < ε := Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_pos _)) lL
  replace v1 : ∀ y ∈ (C.vers false q).map (form P), y.e + 1 < ε := List.forall_mem_map.2 fun y m => by
    have : P.ix y.r ≤ P.be n := Nat.div_le_div_right (by have := v1 y m; omega)
    simp only [form]; omega
  cases q <;> simp only [stepT]
  · rename_i i β
    have fin : ∀ {r h D}, HD w ε D (adn ((C.K s).add 0 (.inr 0) (i s))) C.L h →
        HD w ε D (adn ((C.after P.E (.seen i β) r).K s)) (C.after P.E (.seen i β) r).L h := fun {r _ _} o => by
      cases r <;> first | exact o.mono (fun _ => id) fun v => (adn_add _ _ _ _ 0 (.inr 0) v).2 | exact o.mono (fun _ => id) fun v => (adn_add _ _ C.t _ _ _ v).1.le
    refine ((t_exec o lL (g s)).bind (p' := 3 * (w * w) + 10 * w + 20) (z' := 88 * (w * w) + 268 * w + 188) fun h D _ o => ?_).le (by omega) (Nat.le_add_right ..)
    have rv := fun r => (t_reveal (P := P) (a := a) (Pm := Pm) (Z := Z) (s := s) (t := t) (ℓ := fun _ => r) (out := (·.head?.map .inl)) (xs := [])
      (ok := fun _ => true) o (by simpa [Pub.vers] using Option.length_toList_le.trans (by omega)) (by simpa [Pub.vers] using Option.length_toList_le.trans (by omega)) v1 e1 v2)
    have g := g s
    generalize hi : i s = j at g
    cases j <;> simp only [seenT]
    · exact ((Tw.shwz (Rq.sz (c := 14) _ (by tsz))).bind (p' := 0) (z' := 0)
        fun _ _ s2 _ => .pure fun _ s3 => ⟨fin (o.mono (tr s2 s3)), nofun⟩).le (by omega) (by omega)
    · exact .pure fun _ s => ⟨fin (o.mono s), nofun⟩
    · exact fun _ a _ _ b c => (rv _ _ a _ _ b c).imp fun _ _ e => ⟨e.1, e.2.1, fin e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
    · exact fun _ a _ _ b c => (rv _ _ a _ _ b c).imp fun _ _ e => ⟨e.1, e.2.1, fin e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
    · refine (Tw.got _).seq fun y _ s1 e => (Tw.pay (c := 2) (l := [y.N.rcm, y.id]) ?_ fun _ s2 k => Tw.pay (q_nf (m := w) y (k _ (.head _)) (k _ (.tail _ (.head _)))
        (by rw [List.length_range']; exact g)) fun _ s3 k => (Tw.each0 _ fun f m => .shw (k _ (List.mem_map_of_mem (List.mem_map_of_mem m)))).seq
        fun _ _ s4 _ => .pure (p := 0) (z := 0) fun _ s5 => ⟨fin (o.mono (tr s1 (tr s2 (tr s3 (tr s4 s5))))), nofun⟩).le (by omega) (by omega)
      rename_i z _; cases z
      exacts [let g := (o.x _ (look_mem e)).mono s1; (g.2.1.rq.cons g.2.2.rq).le (by omega), by cases e; exact Rq.w.cons .w, nomatch e]
  · split
    · subst s
      exact ((t_exec o lL g).bind (p' := 0) (z' := 0) fun h D _ o => .pure fun _ s => ⟨o.mono s fun v => by
        simp only [Pub.after, Pub.book, Function.update_self]; exact (adn_add ..).1.le, nofun⟩).le (by omega) (by unfold zq; omega)
    · exact .pure fun _ s' => ⟨o.mono s' fun v => by simp only [Pub.after, Pub.book, Function.update_of_ne (Ne.symm ‹_›)]; rfl, nofun⟩
  · exact .pure fun _ s => ⟨o.mono s, nofun⟩
  · have rv := fun ℓ vs out xs ok v y => (t_reveal (P := P) (a := a) (Pm := Pm) (Z := Z) (s := s) (t := t) (ℓ := ℓ) (vs := vs) (out := out) (xs := xs)
      (ok := ok) o (by exact (List.length_filterMap_le ..).trans (Nat.le_succ_of_le g)) v y e1 v2).le le_rfl (show _ ≤ zq w ε n by unfold zq; omega)
    split; swap; split; swap; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    · exact fun _ a _ _ b c => (rv _ _ _ _ _ (by rw [List.length_map]; exact (List.length_filterMap_le ..).trans (Nat.le_succ_of_le g))
        v1 _ a _ _ b c).imp fun r _ e => ⟨e.1, e.2.1, by cases r.1 <;> exact e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
    · exact fun _ a _ _ b c => (rv _ [] _ _ _ (by simp) nofun _ a _ _ b c).imp fun r _ e =>
        ⟨e.1, e.2.1, by cases r.1 <;> exact e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
  · rename_i v N
    refine ((Tw.ask (n := 4) (a := [_, _, _, _]) le_rfl).bind (p' := 3) (z' := 0) fun c _ s1 _ => ?_).le (by omega) (by omega)
    split; swap; exact .pure fun _ s => ⟨o.mono (tr s1 s), nofun⟩
    exact Tw.pub (p := 0) (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws [N.N.pk, N.N.rcm, c] le_rfl) fun _ s2 k =>
      let o := o.mono (tr s1 s2)
      (t_enter o (List.forall_mem_map.2 fun _ m => ⟨k _ (.head _), k _ (.tail _ (.head _)), k _ (.tail _ (.tail _ (.head _)))⟩)).seq
        fun _ _ _ o => .pure fun _ s => ⟨o.mono s, nofun⟩
  · rename_i B
    split; swap; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    refine (Tw.pub (p := 0) (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws (vals B) g) fun D s1 k => ((TwOf.eachw (Θ := fun (y : Hd × NT U) D => NI D y.2)
      (fun _ _ _ s g => g.mono s) (fun y : Hd × NT U => match y.1 with | .rest _ => 8 | _ => 0) _ fun y m => ?_).le le_rfl
      (z' := n * 8) ?_).bind (p' := 0) fun _ _ s2 nw => (t_enter (o.mono (tr s1 s2)) nw).seq
      fun _ _ s3 o => .pure (z := 0) fun _ s4 => ⟨let o := o.mono s4; ⟨o.a, o.b, o.x, o.k, fun v m => ?_⟩,
        fun _ e => (Ans.joined.inj e).symm⟩).le (by omega) (by unfold zq; omega)
    · have o := o.mono s1
      have dt : ∀ {D' z}, D ⊆ D' → In D' (hn .h .cm y.2.N) → Rq D' [hn .h .cm y.2.N] z →
          TW D' (dateT (C.L ++ [B]) y) 0 z fun y D => NI D y.2 := fun s2 c d => (Tw.each0 _ fun b m => .mem c fun v g => .mono
          ((List.mem_append.1 m).elim (fun m => o.c v (vals_mono (L := [b]) (by simpa using m) (by simpa using g)))
            fun m => k _ (List.mem_map_of_mem (by rwa [← List.mem_singleton.1 m]))) s2).seq fun r _ s3 lr => Tw.mono (Tw.pay (z := 0) d fun _ s4 g => .pure fun _ s5 =>
          NI.mono ⟨(in_h c _ (.tail _ (.head _))).mono s4, (in_h c _ (.head _)).mono s4, g _ (.head _)⟩ s5) s3
      simp only [madeT, List.mem_flatMap, List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff, Option.mem_toList] at m
      obtain ⟨_, -, p, c, e, c', rfl | ⟨z, m, v, d, rfl⟩⟩ := m <;> have e := o.b _ _ c'
      · exact dt (fun _ => id) ((e.k trivial).2 0 (Nat.zero_le _) false).2 (((e.k trivial).2 0 (Nat.zero_le _) false).2.rq.le (Nat.zero_le _))
      · have := List.snd_lt_of_mem_zipIdx (List.mem_filter.1 m).1; have := sl_len (p s)
        have : (p s).slots.length ≤ w := ((b.k s).2.1 _ (b.bk _ (look_mem c) s)).1
        exact dt (fun _ => id) ((e.k trivial).2 z.2 (by omega) false).1 ((e.k trivial).2 z.2 (by omega) false).1.rq
    · refine (sum_fm (k := 8) _ fun y _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · unfold madeT; cases C.pays.lookup y.1; simp
        cases h.plans.lookup y.1; simp
        simp only [Option.toList_some, List.flatMap_singleton, List.map_cons, List.sum_cons, date]
        rw [List.sum_eq_zero (List.forall_mem_map.2 fun z m => by
          obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl)]; exact le_rfl
      · have := b.len.1; have := List.length_filter_le (· ∉ C.landed) (C.pays.map (·.1))
        refine (List.length_filterMap_le ..).trans ?_; simp only [List.length_insertionSort, List.length_map] at *; omega
    · simp only [Pub.after, Pub.book, vals, List.flatten_append, List.flatMap_append, List.flatten_singleton, List.mem_append] at m
      exact m.elim (o.c v) fun m => (k _ (List.mem_map_of_mem m)).mono (tr s2 (tr s3 s4))
theorem t_game (he : ε = P.be n + 3) (A : Adv G) : ∀ {c j F C h a D x p z}, Within (Wc w) (Wq w) A c j → PB (SO w) (fun _ => True) x C →
    HD w ε D (adn (C.K s)) C.L h → x + j ≤ n → Sz D p z → p + c * ((w + 1) * (w + 2)) + j * (3 * (w * w) + 10 * w + 20) ≤ Pm →
    z + j * zq w ε n ≤ Z → Met (Pm + Z + 1) Z (gameT P s t A F C h a) D := by
  induction A with
  | out => intros; trivial
  | call c k ih =>
    rintro (_ | m) j F C h a D x p z ⟨l0, g, f⟩ b o l u lp lz; cases l0
    rw [Nat.succ_mul] at lp
    refine (show TW D (callT P C.L a.B c) ((w + 1) * (w + 2)) 0 Tt from ?_) D (fun _ => id) p z
      (by omega) (by omega) u _ fun r D' e => ih _ (f _) b (o.mono e.1) l e.2.1 (by simp only [Nat.add_sub_cancel]; omega) lz
    cases c <;> simp only [callT]
    exacts [(Tw.ask g).ret.le (by nlinarith) le_rfl, (Tw.asks g).ret.le (by nlinarith) le_rfl]
  | query q k ih =>
    rintro m (_ | j) F C h a D x p z ⟨l0, g, f⟩ b o l u lp lz; cases l0
    rw [Nat.succ_mul j] at lp lz
    simp only [gameT]; split
    swap; exact ih _ (f _) (x := x) (by cases q <;> exact ⟨b.1, b.2, b.3, b.4, b.5, b.6⟩) (by cases q <;> exact o)
      (by simp; omega) u (by simp; omega) (by simp; omega)
    have c : QO (SO w) (fun _ => True) C.L.length q := qo_of ‹_› (by
      cases q <;> first | trivial | exact fun d _ _ _ _ e => (e ▸ g d :) | exact fun _ _ _ _ e => (e ▸ g :))
    exact t_step o b g c (by omega) he D (fun _ => id) p z (by omega) (by omega) u _ fun r D' e => ih _ (f _)
      (b.after c fun l e' => e.2.2.2 l e' ▸ keys_sub _) e.2.2.1 (by simp; omega) e.2.1 (by simp; omega) (by simp; omega)
theorem passes_upto {N Q} {Z : Bool → Nat} (hE : 0 < P.E) (hd : P.d = 0) (hN : 0 < N) (A : Adv G)
    (h : ∀ s t, Upto N Q (Z s) (ideal (playT P s t A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M (scheme P) (X P) N l A ≤ 2 * Q * (Z false + Z true) / N :=
  close hN (playT P · · A) (play P.E P.M (scheme P) (X P) · · A) (fun _ _ _ => real_play hE hd A) (fun _ _ => one_weight hE A) h
/-- the counters of the play on terms, for A within c calls and n queries of width w -/
theorem met {N c} (A : Adv G) (f : Within (Wc w) (Wq w) A c n) (s t : Bool) :
    let Z := 14 * U + n * (88 * (w * w) + 370 * w + 478 + 2 * w * (P.be n + 3) + 14 * n); let Q := c * ((w + 1) * (w + 2)) + n * (3 * (w * w) + 10 * w + 20) + Z + 1
    Upto N Q Z (ideal (playT P s t A) .init) fun _ => none := by
  intro Z Q
  refine met_upto _ (Nat.succ_pos _) ?_
  obtain ⟨_, k, l⟩ := Rq.map (D := []) (n := U) (c := 14) (f := fun v => tm (.pk v 0)) (List.finRange U) (by simp) fun _ _ => .sz _ (by tsz)
  exact met_grow (t_game (n := n) (x := 0) (p := 0) (z := U * 14) rfl _ f ⟨le_rfl, nofun, .nil, nofun, fun _ => ⟨le_rfl, nofun, nofun⟩,
    .nil, nofun⟩ ⟨nofun, nofun, nofun, fun v j c => Nat.le_zero.1 c ▸ k _ (List.mem_map_of_mem (List.mem_finRange v)), nofun⟩
    (by omega) ⟨by simpa using l, List.countP_le_length.trans (by simpa using l)⟩ (by omega) (le_of_eq (by simp only [Z, zq, zx]; ring)))
open Classical in
/-- **Advantage at most 4QZ/N, for at most c calls and n queries of width w in every real run.** -/
theorem counted {N c} (hE : 0 < P.E) (hd : P.d = 0) (hN : 0 < N) (A : Adv G) (g : Makes P.E P.M (scheme P) (X P) (Wc w) (Wq w) A c n) :
    let Z := 14 * U + n * (88 * (w * w) + 370 * w + 478 + 2 * w * (P.be n + 3) + 14 * n); let Q := c * ((w + 1) * (w + 2)) + n * (3 * (w * w) + 10 * w + 20) + Z + 1
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage P.E P.M (scheme P) (X P) N l A ≤ 4 * Q * Z / N := by
  intro Z Q
  simp only [cut_adv g, show (4 * Q * Z / N : ℚ) = 2 * Q * (Z + Z) / N by ring]
  exact passes_upto (Z := fun _ => Z) hE hd hN _ (met _ (cut_fit A c n))
theorem figure (hE : P.E = 4096) (ho : P.off < 4096) (hd : P.d = 0) (A : Adv (sig (2 ^ 32))) (g : Makes P.E P.M (scheme P) (X P) (Wc (2 ^ 12)) (Wq (2 ^ 12)) A (2 ^ 64) (2 ^ 30)) :
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage P.E P.M (scheme P) (X P) (2 ^ 256) l A ≤ 1 / 2 ^ 101 :=
  (counted (by omega) hd (by decide) A g).imp fun _ h l m => (h l m).trans (by
    rw [show P.be (2 ^ 30) = 2 ^ 18 by rw [Par.be, hE]; omega]; norm_num)
#print axioms counted
#print axioms figure
end PrivacyGame.PrimeChange
