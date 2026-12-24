import InBandCounted.RecursivePlayTerms
/-! # Recursive design, in band: Q and Z from the size of A -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {s t : Bool} {w ε n x Pm Z : Nat} {D D' : List T}
  {e : Entry U T} {h : Hon U} {C : Pub (sig U)} {a : Aux} {q : Query (sig U)} {ad ad' : Fin U → Nat} {L : Chain} {en : List Ct}
local notation "G" => sig U
local notation "TW" => Tw Pm Z
local notation "ET" => envT (U := U) S rs
def SO (w : Nat) (p : Side G) : Prop := p.slots.length ≤ w ∧ p.memo.length ≤ w ∧ p.info.2.length ≤ w
def Wi (w : Nat) : Ins G → Prop | .pay _ p .. => SO w p | .ask lo hi _ => hi - lo ≤ w | _ => True
def BO (w : Nat) (b : List Form) : Prop := b.length ≤ w ∧ ∀ Y ∈ b, FO w Y
def Wq (w : Nat) : Query G → Prop
  | .seen i _ => ∀ d, Wi w (i d) | .unseen _ i => Wi w i | .hear _ y => y.1.length ≤ w ∧ ∀ c ∈ y.1, c.2.length ≤ w
  | .build _ x _ => (x false).length ≤ w ∧ ∀ Y ∈ (x false).filterMap (·.getLeft?), FO w Y | .block b => BO w b | _ => True
def Wc (w : Nat) : Own → Prop
  | .ask c => c.2.length ≤ w | .boxV _ _ D | .boxS _ _ D | .free _ _ D => D.length ≤ w ∧ ∀ c ∈ D, c.2.length ≤ w | _ => True
variable (P S rs w ε) in
structure HD (D : List T) (ad : Fin U → Nat) (L : Chain) (h : Hon U) (en : List Ct) : Prop where
  a : ∀ y ∈ h.pend, EI P S rs w ε D y.2 ∧ y.2.q.text.length ≤ w ∧ ∀ k ≤ w, In D (nmT P ET 2 y.1 k)
  b : ∀ y ∈ h.plans, PI P S rs w ε D y.2 ∧ ∀ k ≤ w, In D (nmT P ET 2 y.1 k)
  x : ∀ y ∈ h.notes, NI D y.2.N
  k : ∀ v, ∀ k ≤ ad v, In D (tm P ET (.pk v k)) ∧ ∀ i < 8, In D (nmT P ET 1 v i)
  an : ∀ ℓ, In D (anchorT P ((fullChain P L).take ℓ))
  c : ∀ Y ∈ L.flatten, ∀ y ∈ txT Y :: (Y.cms :: Y.shows).map .w, In D y
  p : ∀ v ∈ 0 :: en.map (·.c), In D (.w v)
local notation "HH" => HD P S rs w ε
theorem HD.mono (o : HH D ad L h en) (g : D ⊆ D') (l : ∀ v, ad' v ≤ ad v := by exact fun _ => le_rfl) : HH D' ad' L h en :=
  ⟨fun y m => ⟨(o.a y m).1.mono g, (o.a y m).2.1, fun k c => ((o.a y m).2.2 k c).mono g⟩,
    fun y m => ⟨⟨(o.b y m).1.1.mono g, fun z c => ((o.b y m).1.2 z c).mono g⟩, fun k c => ((o.b y m).2 k c).mono g⟩,
    fun y m => (o.x y m).mono g, fun v k c => (o.k v k (c.trans (l v))).imp (·.mono g) fun e i l => (e i l).mono g, fun ℓ => (o.an ℓ).mono g,
    fun Y m y c => (o.c Y m y c).mono g, fun v m => (o.p v m).mono g⟩
theorem HD.lv (o : HH D ad L h en) : ∀ v ∈ L.flatMap leaves, In D (.w v) := fun v m => by
  simp only [leaves, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at m
  obtain ⟨b, m1, Y, m2, ⟨p, m3, rfl⟩ | rfl⟩ := m <;> refine o.c Y (List.mem_flatten.2 ⟨b, m1, m2⟩) _ (.tail _ (List.mem_map_of_mem ?_))
  exacts [.tail _ (List.mem_flatMap.2 ⟨p, m3, .head _⟩), .head _]
theorem t_unspent (o : HH D ad L h en) (l : L.length / P.E < ε) {y : NT U} (g : ∀ f < ε, In D (tm P ET (y.nf f))) :
    TW D (unspentT P ET (fullChain P L) y) 0 0 Tt :=
  (Tw.each0 _ fun f m => .mem (g f (by rw [fullChain_len, ep_r] at m; exact (List.mem_range.1 m).trans_le l)) (List.forall_mem_cons.2
    ⟨o.p _ (.head _), fun v m => let ⟨Y, a, b⟩ := List.mem_flatMap.1 m
      o.c Y (fullChain_flat (P := P) L ▸ a) _ (.tail _ (List.mem_map_of_mem (.tail _ b)))⟩)).ret
theorem t_enter (o : HH D ad L h en) (l : L.length / P.E < ε) {new m} (ln : new.length ≤ m) (g : ∀ y ∈ new, NI D y.2.N) :
    TW D (enter P t ET (fullChain P L) h new) 0 (m * (15 + ε * 2)) fun h D => HH D ad L h en :=
  have o' : HH D ad L { h with notes := h.notes ++ new } en := ⟨o.a, o.b, List.forall_mem_append.2 ⟨o.x, g⟩, o.k, o.an, o.c, o.p⟩
  Tw.pay (z := 0) (Rq.flat (f := fun y => (List.range ε).map fun f => tm P ET (y.2.nf f)) new ln fun y c => q_nf y.2 (g y c) (by simp))
    fun _ s0 k => (Tw.all _ fun y c => t_unspent (o.mono s0) l fun f b => k _ (List.mem_flatMap.2
      ⟨y, c, List.mem_map_of_mem (List.mem_range.2 b)⟩)).seq fun _ _ s1 _ => Tw.mono ((Tw.all _ fun y m =>
      let c := List.mem_product.1 (show (y.1, y.2) ∈ _ from m)
      (Tw.eqT (g _ c.1).2.2 (o'.x _ c.2).2.2).seq fun _ _ a1 _ => Tw.mono (Tw.eqT (g _ c.1).2.1 (o'.x _ c.2).2.1).ret a1).seq
      fun _ _ s _ => .pure fun _ s' => o'.mono (tr s s')) (tr s0 s1)
theorem HD.cell (o : HH D ad L h en) {y} (m : y ∈ h.cells) : In D (nmT P ET 2 y.1 y.2) := by
  simp only [Hon.cells, List.mem_flatMap, List.mem_map, List.mem_range] at m
  obtain ⟨z, c, k, l, rfl⟩ := m; exact (o.a z c).2.2 k (l.le.trans (o.a z c).2.1)
theorem t_apart (o : HH D ad L h en) : TW D (apartT P t ET en h.cells) 0 0 Tt :=
  (Tw.all _ fun y m => let c := List.mem_product.1 (show (y.1, y.2) ∈ _ from m); (Tw.eqT (o.cell c.1) (o.cell c.2)).ret).seq
    fun _ _ s _ => Tw.mono (Tw.all _ fun _ m => (Tw.mem (o.cell m) o.p).ret) s
def adn (K : Book G) (v : Fin U) : Nat := (adrs K v).length
def zx (w ε : Nat) := 24 * w + 43 + w * (15 + ε * 2)
theorem adn_add (K : Book G) (i t a t' a' v) : adn (K.add t a i) v = adn (K.add t' a' i) v ∧ adn K v ≤ adn (K.add t a i) v := by
  cases i <;> simp [adn, adrs, Book.add, List.filter_cons]; split <;> rfl
theorem t_exec (o : HH D (adn (C.K s)) C.L h en) (l : C.L.length / P.E < ε) {i} (g : Wi w i) :
    TW D (execT P R s t ET en C h i) 0 (zx w ε) fun h D => HH D (adn ((C.K s).add 0 (.inr 0) i)) C.L h en := by
  have same : ∀ {h D}, (∀ v, i ≠ .addr v) → HH D (adn (C.K s)) C.L h en → ∀ D', D ⊆ D' →
      HH D' (adn ((C.K s).add 0 (.inr 0) i)) C.L h en := fun c o _ s => o.mono s fun v => by
    cases i <;> first | exact absurd rfl (c _) | simp [adn, adrs, Book.add]
  cases i <;> simp only [execT] <;> try exact .pure (same nofun o)
  · rename_i v
    refine (Tw.pay (q_pk (P := P) (S := S) (rs := rs) v (adn (C.K s) v + 1)) fun D1 s1 g => (Tw.all _ fun k m =>
      (Tw.eqT ((o.k v k (Nat.le_of_lt_succ (List.mem_range.1 m))).1.mono s1) (g _ (.head _))).ret).seq fun _ _ s2 _ =>
      .pure (z := 0) fun D3 s3 => let o' := o.mono (tr s1 (tr s2 s3)); ⟨o'.a, o'.b, o'.x, fun v' k c => ?_, o'.an, o'.c, o'.p⟩).le
      le_rfl (by unfold zx; omega)
    rw [adn, adrs_add] at c; split at c
    · subst v'; rcases Nat.le_succ_iff.1 (by simpa using c) with c | rfl
      exacts [o'.k _ _ c, ⟨(g _ (.head _)).mono (tr s2 s3), (o'.k _ 0 (Nat.zero_le _)).2⟩]
    · exact o'.k _ _ (by simpa [adn] using c)
  · rename_i u p r f
    split; swap; exact .pure (same nofun o)
    generalize he : entry P R s ET C h p = e
    have ni : ∀ y ∈ e.q.ins, NI D y.2 := fun y m => by
      obtain ⟨_, -, e0⟩ := List.mem_filterMap.1 (he ▸ m : y ∈ (entry P R s ET C h p).q.ins)
      obtain ⟨z, e1, rfl⟩ := Option.map_eq_some_iff.1 e0; exact o.x _ (look_mem e1)
    have ln : e.q.ins.length + e.q.outs.length ≤ w := by
      have : e.q.ins.length ≤ p.ins.length := he ▸ List.length_filterMap_le ..
      have : e.q.outs.length = p.outs.length := he ▸ List.length_map _
      have := sl_len p; have := g.1; omega
    have tx : e.q.text.length ≤ w := he ▸ texts_len.le.trans g.2.1
    refine (Tw.pay (z := 0) (((show Rq D (((ET).K e.a).hk :: e.z :: e.q.args) (21 * w + 40) from ?_).app (Rq.flat (n := w) (f := fun y =>
      (List.range ε).map fun f => tm P ET (NT.nf ⟨e.a, y.1, y.2⟩ f)) e.q.ins (by omega) fun y c => q_nf (m := ε) ⟨e.a, y.1, y.2⟩ (ni y c) (by simp))).app
      (Rq.map (n := w + 1) (c := 3) (f := nmT P ET 2 u) (List.range (w + 1)) (by simp) fun _ _ => .sz _ (by psz))) fun D1 s1 c =>
      have ei : EI P S rs w ε D1 e := ⟨ln, fun y m => c y (List.mem_append_left _ (List.mem_append_left _ m)), fun y m f l => c _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, List.mem_map_of_mem (List.mem_range.2 l)⟩)))⟩
      have o' : HH D1 (adn (C.K s)) C.L { h with pend := h.pend ++ [(u, e)] } en := let o := o.mono s1
        ⟨List.forall_mem_append.2 ⟨o.a, List.forall_mem_singleton.2 ⟨ei, tx, fun k l => c _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le l))))⟩⟩, o.b, o.x, o.k, o.an, o.c, o.p⟩
      (Tw.all _ fun y m => t_unspent o' l (ei.f y m)).seq fun _ _ s2 _ => (t_apart (o'.mono s2)).seq fun _ _ s3 _ =>
        .pure fun D3 s4 => same nofun o' _ (tr s2 (tr s3 s4))).le le_rfl (by unfold zx; omega)
    refine ((Rq.sz (c := 8) _ (by psz)).cons ((Rq.sz (c := 1) _ (he ▸ le_rfl)).cons (((((Rq.w.cons (Rq.flat (n := w) (c := 2) _ (by omega)
      fun y m => Rq.w.cons ((ni y m).1.rq.cons (Rq.w.cons ((ni y m).2.1.rq.cons (ni y m).2.2.rq))))).app (Rq.w.cons
      (Rq.flat (n := w) (c := 17) _ (by omega) fun y m => Rq.cons (c := 16) ?_ .w))).app ((show Rq D [e.q.pks] 16 from he ▸ q_pk (P := P) _ 0).cons
      (Rq.ws (n := 6) [_, _, _, _, _, _] le_rfl))).app (Rq.ws (_ :: e.q.ext) (Nat.succ_le_succ (he ▸ g.2.2 : _ ≤ w)))).app
      (Rq.ws (_ :: e.q.text) (Nat.succ_le_succ tx))))).le (by omega)
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (he ▸ m : y ∈ (entry P R s ET C h p).q.outs)
    simp only [adrT]; cases z.2.2.1; exact Rq.w.le (by omega)
    simp only [Sum.elim_inr]; cases List.lookup _ (C.K s).adr; exacts [Rq.w.le (by omega), q_pk (P := P) ..]
  · cases c : h.pend.lookup _; exact .pure (same nofun o)
    exact (Tw.need _).seq fun _ _ s0 _ => Tw.mono ((Tw.all _ fun y m => t_unspent o l ((o.a _ (look_mem c)).1.f y m)).seq
      fun _ _ s _ => .pure fun _ s' => same nofun o _ (tr s s')) s0
theorem t_name : ∀ (l : List (Nat × (Bool → Side G))) {h : Hon U} {D m}, HH D ad L h en → l.length ≤ m → (∀ y ∈ l, SO w (y.2 false)) →
    TW D (nameT s t ET l h) 0 (m * cplan P w) fun h D => HH D ad L h en
  | [], _, _, _, o, _, _ => .pure fun _ s => o.mono s
  | y :: l, h, D, m + 1, o, ln, g => by
    have := (g y (.head _)).1
    simp only [nameT]
    refine Tw.le (p := 0 + (w * 0 + 0)) (z := 2 + (w * 2 + ((cw P w + 1) * (34 * P.C + 25) + 16 * w + 9 + m * cplan P w))) ?_ (by omega)
      (by rw [Nat.succ_mul m]; unfold cplan; omega)
    refine (Tw.got _).seq fun (e : Entry U T) _ s1 c => (Tw.shwz (((o.mono s1).a _ (look_mem c)).1.co 7 0)).bind fun mk _ s2 _ =>
      Tw.bind (Tw.each (n := w) _ (by simpa) fun j _ => Tw.shwz (((o.mono (tr s1 s2)).a _ (look_mem c)).1.co 0 _)) fun co D3 s3 _ => ?_
    have o := o.mono (tr s1 (tr s2 s3)); have z := (o.a _ (look_mem c)).1
    generalize decT _ _ = d
    replace z : EI P S rs w ε D3 { e with dec := d } := ⟨z.n, z.b, z.f⟩
    exact Tw.pay z.named fun _ s4 k => let o := o.mono s4; t_name l (m := m) (h := { h with plans := h.plans ++ [(y.1, { e with dec := d })] })
      ⟨o.a, List.forall_mem_append.2 ⟨o.b, List.forall_mem_singleton.2 ⟨⟨z.mono s4, k⟩, (o.a _ (look_mem c)).2.2⟩⟩, o.x, o.k, o.an, o.c, o.p⟩
      (by simpa using ln) fun y m => g y (.tail _ m)
theorem t_cells {u p} (g : ∀ k ≤ w, In D (nmT P ET 2 u k)) (so : ∀ d, SO w (p d)) : TW D (cellsT P s ET u p e) 0 0 fun r _ => r.length ≤ w :=
  Tw.each (n := w) _ (by simpa using (so false).2.1) fun j _ => .shw (g _ (by
    rw [List.getD]; cases c : (ord _ _ _)[j]?; exact Nat.zero_le _
    rcases List.mem_append.1 (List.mem_of_getElem? c) with m | m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      exact List.idxOf_le_length.trans (by have := sl_len (p s); have := (so s).1; simp; omega)
    · exact (List.mem_range.1 (List.mem_filter.1 m).1).le.trans (so false).2.1))
theorem t_open {H : Hist G} {u} (o : HH D ad L h en) (e1 : 1 < ε) (p : ∀ y ∈ H.pays, ∀ d, SO w (y.2 d)) : TW D (openT P s t ET H h u) 0 0 Tt :=
  (Tw.got _).seq fun x _ s3 b => (Tw.got _).seq fun e _ s4 c => let g := (o.mono (tr s3 s4)).b _ (look_mem c)
    (Tw.each0 _ fun _ _ => .shw (g.1.tg e1)).seq fun _ _ a1 _ => Tw.mono ((Tw.each0 _ fun _ _ => .shw (g.1.tg e1)).seq fun _ _ a1 _ =>
    Tw.mono ((Tw.each0 _ fun _ _ => .shw (g.1.rc _)).seq fun _ _ a1 _ => Tw.mono (t_cells g.2 (p _ (look_mem b))).ret a1) a1) a1
def tq (P : Params) (w : Nat) := 2 * w + cw P w + 7
theorem t_reveal {ℓ vs out ok} (o : HH D ad C.L h a.enc) (v : vs.length ≤ w + 1) (nw : (C.vers false q).length ≤ w + 1)
    (y : ∀ y ∈ vs, y.e + 1 < ε) (e1 : 1 < ε) (p : ∀ y ∈ (C.add P.E q).pays, ∀ d, SO w (y.2 d)) :
    TW D (revealT P R s t ET C q ℓ vs out ok h a) ((w + 1) * tq P w) ((w + 1) * cplan P w + (w + 1) * 2)
      fun r D => HH D ad C.L r.2.1 r.2.2.enc ∧ ∀ l, r.1 ≠ .joined l := by
  unfold revealT; split; swap; exact .pure fun _ s => ⟨o.mono s, nofun⟩
  refine Tw.le (p := 0 + ((w + 1) * tq P w + 0)) (z := (w + 1) * cplan P w + ((w + 1) * 2 + 0)) ?_ (by omega) le_rfl
  refine (t_name _ o ((List.length_filterMap_le ..).trans ((List.length_filter_le ..).trans
    ((List.dedup_sublist _).length_le.trans (by simpa using nw)))) fun y m => p y (List.mem_append_right _ m) _).bind fun h D _ o =>
    (Tw.each (Θ := Tt) _ v fun z m => (Tw.got _).seq fun x _ s1 b => (Tw.got _).seq fun e _ s2 c => ?_).bind fun _ _ s1 _ => (Tw.need _).seq
    fun _ _ s2 _ => (Tw.each0 _ fun u _ => t_open (o.mono (tr s1 s2)) e1 p).seq
    fun os _ s3 _ => .pure fun _ s4 => ⟨o.mono (tr s1 (tr s2 (tr s3 s4))), nofun⟩
  have so : ∀ d, SO w (x d) := p _ (look_mem b)
  have cl : ((x false).slots.length + P.C - 1) / P.C ≤ cw P w := Nat.div_le_div_right (by have := (so false).1; omega)
  refine Tw.pay (z := 0) (((o.mono (tr s1 s2)).b _ (look_mem c)).1.cms z.e z.f) fun _ s3 k => ?_
  have o := o.mono (tr s1 (tr s2 s3)); have g := o.b _ (look_mem c)
  refine (Tw.each0 _ fun κ mκ => .shw ?_).seq fun _ _ a1 _ => Tw.mono ((t_cells g.2 so).seq fun cs _ a1 lc => Tw.mono
    ((Tw.shw (o.an _)).seq fun _ _ _ _ => (Tw.shwp (n := 2 * w + cw P w + 6) ?_).ret) a1) a1
  · simp only [keysOf, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at mκ
    rcases mκ with ((⟨_, l, rfl⟩ | ⟨_, l, rfl⟩) | ⟨_, l, rfl⟩) | rfl
    exacts [g.1.A (l.le.trans cl), g.1.tg (y z m), g.1.tg (y z m), k _ (.head _)]
  · have := (so false).2.2; simp [formOf, Eff.args, nats, srt]; omega
def zq (P : Params) (w ε : Nat) := zx w ε + ((w + 1) * cplan P w + (w + 1) * 2) + 22 + ε * 2
def pq (P : Params) (n w : Nat) := can P n w + w * (3 * w + 2) + 2 * ((w + 1) * tq P w) + w * (w + 1) + 12
def jl : Ans G → Nat | .joined l => l.length | _ => 0
theorem t_step {rq p z} (o : HH D (adn (C.K s)) C.L h a.enc) (b : PB (SO w) (BO w) x C) (g : Wq w q)
    (c : QO (SO w) (BO w) C.L.length q) (l : x + 1 ≤ n) (he : ε = n / P.E + 2) (lp : p + pq P n w ≤ Pm)
    (lz : ∀ B, z + zq P w ε + (lands C a B).length * ((w + 1) * (18 + ε * 2)) ≤ Z) : Rn Pm Z D p z (stepT P R s t ET rq C h a q)
      fun r D => Sz D (p + pq P n w) (z + zq P w ε + jl r.1 * ((w + 1) * (18 + ε * 2))) ∧
        HH D (adn ((C.after P.E q r.1).K s)) (C.after P.E q r.1).L r.2.1 r.2.2.enc ∧ ∀ l, r.1 = .joined l → ∃ B, q = .block B ∧ l = lands C a B := by
  have dv : ∀ {r}, r ≤ n → r / P.E + 1 < ε := fun c => he ▸ Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.div_le_div_right c))
  have lL : C.L.length / P.E < ε := Nat.lt_of_succ_lt (dv (b.l.trans (by omega)))
  have e1 : 1 < ε := by simpa using dv (Nat.zero_le _)
  obtain ⟨v1, v2, -⟩ := b.vers (E := P.E) c
  replace v1 : ∀ y ∈ (C.vers false q).map (·.form P.E), y.e + 1 < ε := List.forall_mem_map.2 fun y m => dv ((v1 y m).trans l)
  have so : ∀ y ∈ C.pays, ∀ d, SO w (y.2 d) := fun y m d => (b.k d).2.1 _ (b.bk y m d)
  by_cases nb : ∃ B, q = .block B
  · obtain ⟨B, rfl⟩ := nb
    have lz := lz B
    have an := q_an (D := D) (P := P) (w := w) (n := n) (ch := fullChain P (C.L ++ [B])) (by have := b.l; simp [fullChain_len]; omega) (by
      rw [fullChain_flat, List.flatten_eq_flatMap]
      exact fm_len _ (by have := b.l; simp; omega) (List.forall_mem_append.2 ⟨fun y m => (b.b y m).1, List.forall_mem_singleton.2 g.1⟩))
      (by rw [fullChain_flat]; exact List.forall_mem_flatten.2 (List.forall_mem_append.2 ⟨fun y m => (b.b y m).2, List.forall_mem_singleton.2 g.2⟩))
    simp only [stepT]
    refine Tw.run (Φ := fun _ D => HH D (adn (C.K s)) (C.L ++ [B]) h a.enc) (z' := 0) (Tw.pub (p := 0) (List.forall_mem_cons.2 ⟨an.2,
      List.forall_mem_flatMap.2 fun Y _ => by exact List.forall_mem_cons.2 ⟨hids_w _, List.forall_mem_map.2 fun _ _ => rfl⟩⟩) (an.1.cons (Rq.flat (c := 3 * w + 2)
      (f := fun Y : Form => txT Y :: (Y.cms :: Y.shows).map .w) B g.1 fun Y m => ((Rq.ws _ (g.2 Y m).2).h.cons (Rq.ws (n := w * 2 + 1) (Y.cms :: Y.shows)
        (Nat.succ_le_succ (fm_len _ (g.2 Y m).1 fun _ _ => le_rfl)))).le (by omega))) fun D1 s1 k => ?_) (by unfold pq at lp; omega) (by omega)
      fun v D1 s1 o' => ?_
    · have o' : HH D1 (adn (C.K s)) (C.L ++ [B]) h a.enc := let o := o.mono s1; ⟨o.a, o.b, o.x, o.k, fun ℓ => by
        by_cases c : ℓ ≤ (fullChain P C.L).length
        · rw [fullChain, ← List.append_assoc, List.take_append_of_le_length (by exact c)]; exact o.an ℓ
        · rw [List.take_of_length_le (by simp only [fullChain_len, List.length_append, List.length_singleton] at c ⊢; omega)]; exact k _ (.head _),
        by rw [List.flatten_append, List.flatten_singleton]
           exact List.forall_mem_append.2 ⟨o.c, fun Y m y c => k _ (.tail _ (List.mem_flatMap.2 ⟨Y, m, c⟩))⟩, o.p⟩
      exact (Tw.each0 _ fun y m => (Tw.shw (o'.an _)).seq fun _ _ a1 _ => Tw.mono (Tw.shw (o'.c _ (fullChain_flat (P := P) _ ▸ forms_snd _ ▸
        List.mem_map_of_mem m) _ (.head _))).ret a1).seq fun _ _ s2 _ => .pure fun _ s3 => o'.mono (tr s2 s3)
    split; swap; exact .pure fun u => ⟨u.le (by unfold pq; omega) (by omega), o.mono s1, nofun⟩
    generalize hn : List.flatMap _ (lands C a B) = new
    have ln : new.length ≤ (lands C a B).length * (w + 1) := hn ▸ fm_len _ le_rfl fun y _ => by
      cases c : C.pays.lookup y.1; simp
      simp only [madeT, Option.toList_some, List.flatMap_singleton]; cases h.plans.lookup y.1; simp
      rename_i p _; have := sl_len (p s); have : (p s).slots.length ≤ w := (so _ (look_mem c) s).1
      simp only [Option.toList_some, List.flatMap_singleton]
      exact Nat.succ_le_succ ((List.length_filterMap_le ..).trans ((List.length_filter_le ..).trans (by simp; omega)))
    have nw : ∀ y ∈ new, NI D1 y.2.N := fun y m => by
      simp only [← hn, madeT, List.mem_flatMap, List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff, Option.mem_toList] at m
      obtain ⟨z, mz, p, c, e, c', rfl | ⟨_, -, v, d, rfl⟩⟩ := m
      exacts [(o'.b _ (look_mem c')).1.chg _, (o'.b _ (look_mem c')).1.out _]
    have eq : (lands C a B).length * (w + 1) * 3 + ((lands C a B).length * (w + 1) * (15 + ε * 2) + 0) =
      (lands C a B).length * ((w + 1) * (18 + ε * 2)) := by ring
    refine Rn.imp (Tw.pay (Φ := fun (r : Ans G × Hon U × Aux) D => r.1 = .joined (lands C a B) ∧ HH D (adn (C.K s)) (C.L ++ [B]) r.2.1 r.2.2.enc)
      (p := 0) (z := (lands C a B).length * (w + 1) * (15 + ε * 2) + 0) (Rq.map (f := fun y => cmT y.2.N) new ln fun y m => (nw y m).cm)
      (fun _ s2 k => ?_) D1 (fun _ => id) _ _ (by unfold pq at lp; omega) (by omega)) fun r _ e => ?_
    · exact (Tw.all _ fun y m => (Tw.mem (k _ (List.mem_map_of_mem m)) (o.mono (tr s1 s2)).lv).ret).seq fun _ _ s3 _ => Tw.mono
        (Tw.bind (t_enter o' (Nat.lt_of_succ_lt (dv (by have := b.l; simp; omega))) ln nw) (p' := 0) (z' := 0)
          fun _ _ _ o => .pure fun _ s => ⟨rfl, o.mono s⟩) (tr s2 s3)
    · obtain ⟨-, u, e, o⟩ := e
      rw [e]; exact ⟨u.le (by unfold pq; omega) (by simp only [jl]; omega), o, fun _ c => ⟨B, rfl, (Ans.joined.inj c).symm⟩⟩
  refine Rn.imp (Tw.le (p := pq P n w) (z := zq P w ε) (Φ := fun r D => HH D (adn ((C.after P.E q r.1).K s)) (C.after P.E q r.1).L
    r.2.1 r.2.2.enc ∧ ∀ l, r.1 ≠ .joined l) ?_ le_rfl le_rfl D (fun _ => id) p z lp (by have := lz []; omega)) fun r _ e =>
    ⟨e.2.1.le le_rfl (by omega), e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
  rcases q with ⟨i, β⟩ | ⟨d, i⟩ | ⟨_, y⟩ | ⟨k, xs, β⟩ | ⟨v, y⟩ | B <;> simp only [stepT]
  · have fin : ∀ {r h D pt}, HH D (adn ((C.K s).add 0 (.inr 0) (i s))) C.L h pt →
        HH D (adn ((C.after P.E (.seen i β) r).K s)) (C.after P.E (.seen i β) r).L h pt := fun {r _ _ _} o => by
      cases r <;> first | exact o.mono (fun _ => id) fun v => (adn_add _ _ _ _ 0 (.inr 0) v).2 | exact o.mono (fun _ => id) fun v => (adn_add _ _ C.t _ _ _ v).1.le
    refine ((t_exec o lL (g s)).bind (p' := (w + 1) * tq P w) (z' := (w + 1) * cplan P w + (w + 1) * 2 + 22) fun h D _ o => ?_).le
      (by unfold pq; omega) (by unfold zq; omega)
    have vn : (C.vers false (.seen i β)).length ≤ w + 1 := Option.length_toList_le.trans (by omega)
    have rv := fun ℓ out ok => (t_reveal (Pm := Pm) (Z := Z) (R := R) (s := s) (t := t) (ℓ := ℓ) (out := out) (ok := ok) o (by simpa using vn)
      vn v1 e1 v2).le le_rfl (Nat.le_add_right _ 22)
    have g := g s
    generalize hi : i s = j at g
    cases j <;> simp only [seenT]
    · exact ((Tw.shwz (Rq.sz (c := 3) _ (by psz))).bind fun _ _ s0 _ => (Tw.shwz (Rq.sz (c := 3) _ (by psz))).bind fun _ _ s1 _ =>
        (Tw.shwz (q_pk ..)).bind (p' := 0) (z' := 0) fun _ _ s2 _ => (Tw.need _).seq fun _ _ s3 _ =>
        .pure fun _ s4 => ⟨fin (o.mono (tr s0 (tr s1 (tr s2 (tr s3 s4))))), nofun⟩).le (by omega) (by omega)
    · exact .pure fun _ s => ⟨fin (o.mono s), nofun⟩
    · exact fun _ a _ _ b c => (rv _ _ _ _ a _ _ b c).imp fun _ _ e => ⟨e.1, e.2.1, fin e.2.2.1, e.2.2.2⟩
    · exact fun _ a _ _ b c => (rv _ _ _ _ a _ _ b c).imp fun _ _ e => ⟨e.1, e.2.1, fin e.2.2.1, e.2.2.2⟩
    · refine (Tw.got _).seq fun y _ s1 e => (Tw.pay (c := 3) (l := [y.N.pk, y.N.ψ, y.N.rcm]) ?_ fun _ s2 k => Tw.pay (q_nf (m := w) y
        ⟨k _ (by simp), k _ (by simp), k _ (by simp)⟩ (by rw [List.length_range']; exact g)) fun _ s3 k =>
        (Tw.each0 _ fun f m => .shw (k _ (List.mem_map_of_mem m))).seq
        fun _ _ s4 _ => .pure (z := 0) fun _ s5 => ⟨fin (o.mono (tr s1 (tr s2 (tr s3 (tr s4 s5))))), nofun⟩).le le_rfl (by omega)
      rename_i z _; cases z
      exacts [let k := (o.x _ (look_mem e)).mono s1; (k.1.rq.cons (k.2.1.rq.cons k.2.2.rq)).le (by omega),
        by cases e; exact Rq.w.cons (Rq.w.cons .w), nomatch e]
  · split
    · subst s
      exact ((t_exec o lL g).bind (p' := 0) (z' := 0) fun h D _ o => .pure fun _ s => ⟨o.mono s fun v => by
        simp only [Pub.after, Pub.book, Function.update_self]; exact (adn_add ..).1.le, nofun⟩).le (by omega) (by unfold zq; omega)
    · exact .pure fun _ s' => ⟨o.mono s' fun v => by simp only [Pub.after, Pub.book, Function.update_of_ne (Ne.symm ‹_›)]; rfl, nofun⟩
  · exact ((Tw.asks g).bind (p' := 0) (z' := 0) fun _ _ s1 _ => .pure fun _ s => ⟨o.mono (tr s1 s), nofun⟩).le (by unfold pq; omega) (by omega)
  · have vn : (C.vers false (.build k xs β)).length ≤ w + 1 := (List.length_filterMap_le ..).trans (Nat.le_succ_of_le g.1)
    have rv : ∀ ℓ vs out ok B D', D ⊆ D' → vs.length ≤ w + 1 → (∀ y ∈ vs, y.e + 1 < ε) → TW D' (revealT P R s t ET C (.build k xs β) ℓ vs out ok h
        { a with B := B }) ((w + 1) * tq P w) (zq P w ε) fun r D => HH D (adn ((C.after P.E (.build k xs β) r.1).K s))
        (C.after P.E (.build k xs β) r.1).L r.2.1 r.2.2.enc ∧ ∀ l, r.1 ≠ .joined l := fun _ _ _ _ B _ s0 v y _ a' _ _ b c =>
      ((t_reveal (a := { a with B := B }) (o.mono s0) v vn y e1 v2).le le_rfl (by unfold zq; omega) _ a' _ _ b c).imp fun r _ e =>
        ⟨e.1, e.2.1, by cases r.1 <;> exact e.2.2.1, e.2.2.2⟩
    split; exact (rv _ [] _ _ a.B _ (fun _ => id) (by simp) nofun).le (by unfold pq; omega) le_rfl
    refine (Tw.pub (List.forall_mem_map.2 fun _ _ => by exact hids_w _) (Rq.map (f := txT) _ ((List.length_filterMap_le ..).trans g.1) fun Y m =>
      (Rq.ws _ (g.2 Y m).2).h) fun _ s1 k => (Tw.each0 _ fun Y m => (Tw.shw ((o.mono s1).an _)).seq fun _ _ a1 _ => Tw.mono (Tw.shw ?_).ret a1).seq
      fun _ _ s2 _ => (Tw.shw ((o.mono (tr s1 s2)).an _)).seq fun _ _ s3 _ => (Tw.each (n := w + 1) (p := tq P w) (z := 0) (Θ := Tt) _
      ((List.length_filter_le ..).trans (by simpa using vn)) fun y _ => (Tw.got _).seq fun x _ a1 b => (Tw.got _).seq fun e _ a2 c => ?_).bind
      (p' := (w + 1) * tq P w) (z' := zq P w ε) fun _ _ s4 _ => (Tw.each0 (Θ := Tt) _ fun y _ => (Tw.got _).seq fun x _ a1 b =>
      (Tw.got _).seq fun e _ a2 c _ a' _ _ b1 b2 => (Tw.each0 _ (fun _ _ => .shw (((o.mono (tr s1 (tr s2 (tr s3 (tr s4 (tr a1 a2)))))).b _
        (look_mem c)).1.tg e1)) _ a' _ _ b1 b2).imp fun _ _ e => ⟨e.1, e.2.1, trivial⟩).seq fun _ _ s5 _ => ?_).le (by unfold pq; omega) (by omega)
    · rcases List.mem_append.1 m with m | m; exact k _ (List.mem_map_of_mem m)
      split at m; exacts [(o.mono s1).c _ m _ (.head _), nomatch m]
    · have g := (o.mono (tr s1 (tr s2 (tr s3 (tr a1 a2))))).b _ (look_mem c); have so : ∀ d, SO w (x d) := so _ (look_mem b)
      have cl : ((x false).slots.length + P.C - 1) / P.C ≤ cw P w := Nat.div_le_div_right (by have := (so false).1; omega)
      exact (Tw.each0 _ fun j m => .shw (g.1.A ((List.mem_range.1 m).le.trans cl))).seq fun l _ a1 ll => Tw.mono ((t_cells g.2 so).seq
        fun cs _ _ lc => (Tw.shwp (n := 2 * w + cw P w + 6) (by
          have := (so false).2.2; simp [formOf, Eff.args, nats, srt] at ll ⊢; omega)).ret) a1
    · split; exacts [rv _ _ _ _ _ _ (tr s1 (tr s2 (tr s3 (tr s4 s5)))) (by simpa using vn) v1,
        .pure fun _ s => ⟨o.mono (tr s1 (tr s2 (tr s3 (tr s4 (tr s5 s))))), nofun⟩]
  · refine (Tw.each0 _ fun u _ => t_open o e1 so).seq fun os _ s1 _ => Tw.mono ?_ s1
    split; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    cases (known a.enc os.flatten).find? _ <;> simp only [Option.elim]
    · refine (Tw.pub (p := 0) (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws [y.2, pkOf v] le_rfl) fun _ s2 k => (Tw.all _ fun z m =>
        (Tw.eqT ((o.mono s2).cell m) (k _ (.head _))).seq fun _ _ a1 _ => Tw.mono ?_ a1).seq fun _ _ s3 _ =>
        .pure fun _ s => ⟨o.mono (tr s2 (tr s3 s)), nofun⟩).le (by unfold pq; simp) le_rfl
      split; swap; exact .pure fun _ _ => trivial
      cases c : h.plans.lookup z.1; exact .pure fun _ _ => trivial
      rename_i e; have o := o.mono s2; have g := (o.b _ (look_mem c)).1; have ni := g.out z.2
      simp only [Option.elim_some, Entry.out] at ni ⊢
      cases d : e.q.outs[z.2]?; exact .pure fun _ _ => trivial
      rw [d] at ni
      exact (Tw.eqT ni.1 (k _ (.tail _ (.head _)))).seq fun _ _ a1 _ => Tw.mono ((Tw.mem (g.o d) o.lv).seq fun _ _ a1 _ => Tw.mono
        (Tw.each0 _ fun z m => (Tw.eqT (o.x z m).1 ni.1).seq fun _ _ a1 _ => Tw.mono ((Tw.eqT (o.x z m).2.2 ni.2.2).seq fun _ _ a1 _ =>
          Tw.mono (Tw.eqT (o.x z m).2.1 ni.2.1).ret a1) a1).ret a1) a1
    split; swap; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    rename_i z _
    refine ((Tw.ask (n := 2) le_rfl).bind fun _ _ s2 _ => (Tw.ask (n := 3) le_rfl).bind (p' := 3) (z' := 1 * (15 + ε * 2)) fun c _ s3 _ =>
      ?_).le (by unfold pq; omega) (by unfold zq; omega)
    split; swap; exact .pure fun _ s => ⟨o.mono (tr s2 (tr s3 s)), nofun⟩
    exact Tw.pub (p := 0) (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws [z.N.pk, z.N.ψ, z.N.rcm] le_rfl) fun _ s4 k =>
      (t_enter (o.mono (tr s2 (tr s3 s4))) lL (by simpa using Option.length_toList_le) (List.forall_mem_map.2 fun _ m =>
        ⟨k _ (.head _), k _ (.tail _ (.head _)), k _ (.tail _ (.tail _ (.head _)))⟩)).bind (p' := 0) (z' := 0)
      fun _ _ _ o => .pure fun _ s => ⟨o.mono s, nofun⟩
  · exact absurd ⟨_, rfl⟩ nb
theorem t_enc (o : HH D ad L h en) (z) : TW D (apartT P t ET (en ++ [z]) h.cells) 1 0 fun _ D => HH D ad L h (en ++ [z]) :=
  Tw.pub (p := 0) (l := [.w z.c]) (List.forall_mem_singleton.2 rfl) .w fun D2 s2 k =>
    have o' : HH D2 ad L h (en ++ [z]) := let o := o.mono s2; ⟨o.a, o.b, o.x, o.k, o.an, o.c, by
      rw [List.map_append, ← List.cons_append]; exact List.forall_mem_append.2 ⟨o.p, List.forall_mem_singleton.2 (k _ (.head _))⟩⟩
    fun _ s3 _ _ a b => (t_apart o' _ s3 _ _ a b).imp fun _ _ e => ⟨e.1, e.2.1, o'.mono (tr s3 e.1)⟩
theorem t_dec (o : HH D ad L h en) (e1 : 1 < ε) (p : ∀ y ∈ C.pays, ∀ d, SO w (y.2 d)) (d c) : TW D (opnT P s t ET C h a d c) 5 0 Tt := by
  refine (Tw.each0 _ fun u _ => t_open o e1 p).seq fun os _ s1 _ => (Tw.ask (n := 2) (a := [d, 5]) le_rfl).bind (p' := 2) (z' := 0)
    fun v _ s2 _ => Tw.pub (p := 0) (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws [c, v] le_rfl) fun _ s3 k => ?_
  cases (known a.enc os.flatten).find? _; swap; exact .pure fun _ _ => trivial
  replace o := o.mono (tr s1 (tr s2 s3))
  refine Tw.ret (Tw.all _ fun y m => (Tw.eqT (o.cell m) (k _ (.head _))).seq fun _ _ a1 _ => Tw.mono ?_ a1)
  split; swap; exact .pure fun _ _ => trivial
  cases C.pays.lookup y.1; exact .pure fun _ _ => trivial
  rename_i x; simp only [Option.elim_some]
  cases (x s).outs[y.2]?; exact .pure fun _ _ => trivial
  simp only [Option.elim_some]; split; exact .pure fun _ _ => trivial
  cases (C.K s).adr.lookup _; exact .pure fun _ _ => trivial
  exact (Tw.each0 _ fun i m => .eqT ((o.k _ 0 (Nat.zero_le _)).2 i (List.mem_range.1 m)) (k _ (.tail _ (.head _)))).ret
theorem t_game (he : ε = n / P.E + 2) (A : Adv G) : ∀ {c j rq ps C h a D x p z}, Within (Wc w) (Wq w) A c j → PB (SO w) (BO w) x C →
    HH D (adn (C.K s)) C.L h a.enc → x + j ≤ n → Sz D p z → p + c * (w * (w + 1) + 9) + j * pq P n w ≤ Pm →
    z + j * ((w + 1) * cplan P w + zq P w ε) + n * ((w + 1) * (18 + ε * 2)) ≤ Z + C.landed.length * ((w + 1) * (18 + ε * 2)) →
    Met (Pm + Z + 1) Z (gameT P S R s t ET A rq ps C h a) D := by
  induction A with
  | out => intros; trivial
  | call c k ih =>
    rintro (_ | m) j rq ps C h a D x p z ⟨l0, g, f⟩ b o l u lp lz; cases l0
    rw [Nat.succ_mul] at lp
    have := Nat.mul_le_mul_right ((w + 1) * (18 + ε * 2)) (b.len.2.trans (show x ≤ n by omega))
    by_cases ne' : ∀ d x, c ≠ .dec d x
    swap
    · simp only [not_forall, not_not] at ne'
      obtain ⟨d, y, rfl⟩ := ne'
      rw [gameT]
      exact t_dec o (he ▸ Nat.le_add_left ..) (fun y m d => (b.k d).2.1 _ (b.bk y m d)) _ _ D (fun _ => id) p z (by omega) (by omega) u _
        fun _ _ e => ih _ (f _) b (o.mono e.1) l e.2.1 (by simp only [Nat.add_sub_cancel]; omega) lz
    by_cases ne : ∀ e r N x, c ≠ .enc e r N x
    · rw [gameT]; rotate_left; exact ne; exact ne'
      refine (show TW D (callT P S C.L a.B c) (w * (w + 1) + 9) 0 Tt from ?_) D (fun _ => id) p z (by omega) (by omega) u _
        fun r D' e => ih _ (f _) b (o.mono e.1) l e.2.1 (by simp only [Nat.add_sub_cancel]; omega) lz
      cases c <;> simp only [callT, askAll]
      exacts [(Tw.ask g).ret.le (by nlinarith) le_rfl, (Tw.asks g).ret.ret.le (by omega) le_rfl, (Tw.asks g).ret.ret.le (by omega) le_rfl,
        (Tw.shw (o.an _)).seq fun _ _ s1 _ => (Tw.shw ((o.mono s1).an _)).ret.le (by omega) le_rfl,
        (Tw.asks g).ret.le (by omega) le_rfl, .pure fun _ _ => trivial, .pure fun _ _ => trivial]
    simp only [not_forall, not_not] at ne
    obtain ⟨e, r, N, y, rfl⟩ := ne
    rw [gameT]
    refine Tw.ask (n := 7) (by exact le_rfl) D (fun _ => id) p z (by omega) (by omega) u _ fun c D1 e1 => ?_
    exact t_enc (o.mono e1.1) _ D1 (fun _ => id) _ _ (by omega) (by omega) e1.2.1 _ fun _ D' e =>
      ih _ (f _) b e.2.2 l e.2.1 (by simp only [Nat.add_sub_cancel]; omega) lz
  | query q k ih =>
    rintro m (_ | j) rq ps C h a D x p z ⟨l0, g, f⟩ b o l u lp lz; cases l0
    rw [Nat.succ_mul j] at lp lz
    simp only [gameT]; split
    swap; exact ih _ (f _) (x := x) (by cases q <;> exact ⟨b.1, b.2, b.3, b.4, b.5, b.6⟩) (by cases q <;> exact o)
      (by simp; omega) u (by simp; omega) (by cases q <;> exact le_trans (by simp only [Nat.add_sub_cancel]; omega) lz)
    have c : QO (SO w) (BO w) C.L.length q := qo_of (C := C.real ps) ‹_› (by
      cases q <;> first | trivial | exact fun d _ _ _ _ e => (e ▸ g d :) | exact fun _ _ _ _ e => (e ▸ g :))
    have er : (early P R C q).length ≤ w + 1 ∧ PB (SO w) (BO w) x (C.real (C.pays ++ early P R C q)) := by
      have z : PB (SO w) (BO w) x (C.real (C.pays ++ [])) := by rw [List.append_nil]; exact b
      cases q <;> try exact ⟨Nat.zero_le _, z⟩
      simp only [early]; split; swap; exact ⟨Nat.zero_le _, z⟩
      have := b.pre c (.refl _) (F := (C.forms, C.asks)) (K := C.K) (t := C.t) fun _ => ⟨rfl, rfl⟩
      exact ⟨(List.length_filterMap_le ..).trans ((List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans (by
        rw [List.length_map]; exact (List.length_filterMap_le ..).trans (Nat.le_succ_of_le g.1)))), b.l, b.b, this.nd, this.bk, b.k, this.ld⟩
    generalize early P R C q = l' at er
    have ld : ∀ B, C.landed.length + (lands (C.real (C.pays ++ l')) a B).length ≤ n := fun B => by
      have := (er.2.after (E := P.E) (q := .block []) ⟨Nat.zero_le _, nofun⟩ (a := .joined (lands (C.real (C.pays ++ l')) a B))
        fun _ e => Ans.joined.inj e ▸ keys_sub _).len.2
      simp only [Pub.after, Pub.book, List.length_append, List.length_map] at this; exact this.trans (by omega)
    have ld' := fun B => Nat.add_mul .. ▸ Nat.mul_le_mul_right ((w + 1) * (18 + ε * 2)) (ld B)
    refine t_name l' o er.1 (fun y m => (er.2.k false).2.1 _ (er.2.bk y (List.mem_append_right _ m) false)) D (fun _ => id) p z
      (by omega) (by have := ld' []; omega) u _ fun h' D1 e => t_step (C := C.real (C.pays ++ l')) e.2.2 er.2 g c (by omega) he (by omega)
      (fun B => by have := ld' B; omega) e.2.1 _ fun r D' e => ih _ (f _) (er.2.after c fun l e' => let ⟨_, _, d⟩ := e.2.2 l e'; d ▸ keys_sub _)
      e.2.1 (by simp; omega) e.1 (by simp; omega) ?_
    have : ((C.real (C.pays ++ l')).after P.E q r.1).landed.length = C.landed.length + jl r.1 := by
      have := e.2.2; generalize r.1 = y at this
      cases y <;> try (cases q <;> rfl)
      obtain ⟨_, rfl, -⟩ := this _ rfl; exact List.length_append.trans (congrArg _ (List.length_map _))
    rw [this, Nat.add_mul C.landed.length]; simp only [Nat.add_sub_cancel]; omega
/-- widths are those of the padded plan -/
def WqW (P : Params) (w : Nat) : Query G → Prop
  | .seen i _ => ∀ d, Wi w (padI P (i d)) | .unseen _ i => Wi w (padI P i) | q => Wq w q
theorem pad_within (A : Adv G) : ∀ {c n C}, Within (Wc w) (WqW P w) A c n → Within (Wc w) (Wq w) (padA P A C) c n := by
  induction A with
  | out => intros; trivial
  | call c k ih => exact fun g => ⟨g.1, g.2.1, fun r => ih r (g.2.2 r)⟩
  | query q k ih =>
    intro c n C g; rw [padA]; split
    exacts [⟨g.1, by cases q <;> exact g.2.1, fun _ => ih _ (g.2.2 _)⟩, ⟨g.1, Nat.zero_le _, fun _ => ih _ (g.2.2 _)⟩]
/-- the counters of the play on terms, for A within c calls and n queries of width w -/
theorem met {N c} (A : Adv G) (f : Within (Wc w) (Wq w) A c n) (s t : Bool) :
    let Z := 43 * U + n * ((w + 1) * (2 * cplan P w + 4 * (n / P.E + 2) + 85))
    let Q := (P.L + 2) * can P 0 w + 1 + c * (w * (w + 1) + 9) + n * pq P n w + Z + 1
    Upto N Q Z (ideal (playT P S R s t A) .init) fun _ => none := by
  intro Z Q
  refine met_upto _ (Nat.succ_pos _) ?_
  have an := fun D ℓ => q_an (D := D) (P := P) (w := w) (n := 0) (ch := (fullChain P []).take ℓ) (by simp [fullChain]) (by simp [fullChain]) (by simp [fullChain])
  refine ((Tw.each (n := U) (f := fun a => dec (sigKey .h (.atom (2 * a)))) (List.range U) (by simp) fun _ _ =>
    Tw.shwz (Rq.sz (c := 3) _ (by psz))).bind (f := pure) (Ψ := fun rs D => HD P S rs w (n / P.E + 2) D (fun _ : Fin U => 0) [] ⟨[], [], []⟩ [])
    fun rs _ _ _ => Tw.pay (z := 0) (Rq.flat (n := U) (c := 40) (f := fun v => tm P (envT S rs) (.pk v 0) :: (List.range 8).map
      (nmT P (envT (U := U) S rs) 1 v)) (List.finRange U) (by simp) fun _ _ => (q_pk ..).cons (.map (n := 8) (c := 3) _ le_rfl fun _ _ => .sz _ (by psz)))
    fun _ _ k => Tw.pub (p := 0) (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun ℓ _ => (an [] ℓ).2, List.forall_mem_singleton.2 rfl⟩)
      ((Rq.map (n := P.L + 2) (List.range (P.L + 2)) (by simp) fun ℓ _ => (an _ ℓ).1).app (Rq.w (n := 0))) fun _ s1 k' => .pure fun _ s2 =>
      ⟨nofun, nofun, nofun, fun v j c => Nat.le_zero.1 c ▸ ⟨(k _ (List.mem_flatMap.2 ⟨v, List.mem_finRange v, .head _⟩)).mono (tr s1 s2), fun i l =>
        (k _ (List.mem_flatMap.2 ⟨v, List.mem_finRange v, .tail _ (List.mem_map_of_mem (List.mem_range.2 l))⟩)).mono (tr s1 s2)⟩, fun ℓ => by
        rw [List.take_eq_take_min]
        exact (k' _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (by rw [fullChain_len]; simp))))).mono s2, nofun,
        List.forall_mem_singleton.2 ((k' _ (List.mem_append_right _ (.head _))).mono s2)⟩) [] (fun _ => id) 0 0 (by omega) (by omega)
    ⟨le_rfl, le_rfl⟩ (fun rs => gameT P S R s t (envT S rs) _ (fun _ => none) [] .init ⟨[], [], []⟩ ⟨[], [], ⟨[], []⟩, []⟩) fun rs D e =>
    t_game (n := n) (x := 0) rfl _ f ⟨le_rfl, nofun, .nil, nofun, fun _ => ⟨le_rfl, nofun, nofun⟩, .nil, nofun⟩
      e.2.2 (by omega) e.2.1 (by omega) (Nat.le_add_right_of_le ?_)
  rw [Nat.add_assoc, ← Nat.mul_add]
  exact add_le_add (by omega) (Nat.mul_le_mul_left _ (by
    simp only [zq, zx]; generalize _ / _ + 2 = ε; generalize cplan P w = k; ring_nf; omega))
open Classical in
/-- **Advantage at most 4QZ/N, for at most c calls and n queries of width w in every real run.** -/
theorem counted {N c} (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv G)
    (h1 : R.last = fun _ => none) (h2 : R.grid = none) (g : Makes P.E P.M (padded P S R) (XW P) (Wc w) (WqW P w) A c n) :
    let Z := 43 * U + n * ((w + 1) * (2 * cplan P w + 4 * (n / P.E + 2) + 85))
    let Q := (P.L + 2) * can P 0 w + 1 + c * (w * (w + 1) + 9) + n * pq P n w + Z + 1
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage P.E P.M (padded P S R) (XW P) N l A ≤ 4 * Q * Z / N := by
  intro Z Q
  have : ∀ A ω b, play P.E P.M (padded (U := U) P S R) (XW P) ω b A = play P.E P.M (scheme P S R) (X P R) ω b (padA P A .init) :=
    fun A ω b => pad_game h1 h2 A ⟨.nil, nofun, nofun⟩ nofun
  simp only [cut_adv g, show (4 * Q * Z / N : ℚ) = 2 * Q * (Z + Z) / N by ring]
  simp only [advantage, this]
  exact passes_upto (Z := fun _ => Z) hP hS hL hN _ (met _ (pad_within _ (cut_fit A c n)))
#print axioms counted
end PrivacyGame.Recursive
