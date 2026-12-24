import InBand.RecursivePasses
/-! # Padding: voids are open slots whose openings are dropped -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} (P : Params)
local notation "G" => sig U
def gap (p : Side G) : Nat := P.C * groups P p.slots.length p.memo.length - p.slots.length
def pad (p : Side G) : Side G := { p with
  slots := p.slots ++ .replicate (gap P p) (.opn 0 0), memo := .replicate (groups P p.slots.length p.memo.length) 1
  txt := fun j => if j < p.slots.length then p.txt j else 0 }
def padI : Ins G → Ins G | .pay u p r f => .pay u (pad P p) r f | i => i
def padK (K : Book G) : Book G := { K with pays := K.pays.map fun x => (x.1, pad P x.2) }
def padH (H : Hist G) : Hist G := { H with pays := H.pays.map fun x => (x.1, fun d => pad P (x.2 d)) }
def padC (C : Pub G) : Pub G := { C with toHist := padH P C.toHist, K := fun d => padK P (C.K d) }
def padB (H : Hist G) (β : Bij) : Bij := fun u j => if ∀ p ∈ H.pays.lookup u, j < (p false).slots.length then β u j else j
def padQ (H : Hist G) : Query G → Query G
  | .seen i β => .seen (fun d => padI P (i d)) (padB H β) | .unseen d i => .unseen d (padI P i)
  | .build k x β => .build k x (padB H β) | q => q
def unpad : Ans G → Ans G | .sent r x os b => .sent r x (os.filter (·.2.1.1 ≠ 0)) b | a => a
def padA : Adv G → Pub G → Adv G
  | .out b, _ => .out b | .call c k, C => .call c fun r => padA (k r) C
  | .query q k, C => if C.allows P.E P.M (XW P) q
    then .query (padQ P (C.add P.E q) q) fun a => padA (k (unpad a)) (C.after P.E q (unpad a))
    else .query (.unseen false (.ask 0 0 (.out 0 0))) fun _ => padA (k .refused) (C.after P.E q .refused)
variable {P} {S : PrunedLedger.Scheme Nat} {R : Pubr} {p : Side (sig U)} {K : Book (sig U)} {C : Pub (sig U)} {H : Hist (sig U)}
  {q : Query (sig U)} {i : Ins (sig U)} {ω : Hide.K Tag Nat → Nat} {b : Bool} {σ : Priv (sig U)}
theorem pad_ins : (pad P p).ins = p.ins := by simp [pad, Side.ins, Slot.in?]
theorem pad_outs : (pad P p).outs = p.outs ++ (List.range' p.slots.length (gap P p)).map (·, false, .inl 0, 0) := by
  simp only [pad, Side.outs, List.zipIdx_append, List.filterMap_append, Nat.zero_add]; congr 1
  generalize gap P p = g; generalize p.slots.length = n
  induction g generalizing n with
  | zero => rfl
  | succ g ih => exact congrArg (_ :: ·) (ih _)
theorem pad_rest {f} : (pad P p).rest (padK P K) f = p.rest K f := by
  simp only [Side.rest, pad_ins, pad_outs]; simp [Function.comp_def, pad, padK]
theorem pad_len : (pad P p).slots.length = p.slots.length + gap P p := by simp [pad]
theorem pad_lt {j} (l : j < p.slots.length) : (pad P p).opn j = p.opn j ∧ (pad P p).txt j = p.txt j := by
  simp only [pad, Side.opn, List.getElem?_append_left l, if_pos l, and_self]
theorem pad_ge {j u} (l : p.slots.length ≤ j) : (pad P p).opn j = (if j < p.slots.length + gap P p then some (0, 0) else none) ∧
    (pad P p).txt j = 0 ∧ p.name u j = .out u j := by
  simp only [pad, Side.opn, Side.name, List.getElem?_append_right l, List.getElem?_replicate, if_neg (Nat.not_lt.2 l),
    List.getElem?_eq_none l, and_true, Nat.sub_lt_iff_lt_add' l]
  split_ifs <;> rfl
theorem pad_name {u j} : (pad P p).name u j = p.name u j := by
  simp only [pad, Side.name, List.getElem?_append, List.getElem?_replicate]
  split_ifs with l; rfl
  all_goals rw [List.getElem?_eq_none (Nat.not_lt.1 l)]
theorem out_lt {o} (m : o ∈ p.outs) : o.1 < p.slots.length := (List.getElem?_eq_some_iff.1 (mem_outs.1 m).choose_spec.1).1
theorem pad_lk {u} : (padK P K).pays.lookup u = (K.pays.lookup u).map (pad P) := look_map ..
theorem pad_lh {u} : (padH P H).pays.lookup u = (H.pays.lookup u).map fun p d => pad P (p d) :=
  look_map (fun (p : Pay G) d => pad P (p d)) ..
theorem pad_add {t a} : (padK P K).add t a (padI P i) = padK P (K.add t a i) := by cases i <;> simp [padK, padI, Book.add, Ins.ver]
theorem pad_who : (padK P K).who (padI P i) = K.who i := by
  rcases i with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;> try rfl
  · simp only [padI, Book.who, pad_ins]; rfl
  · simp only [padI, Book.who, pad_lk]; cases K.pays.lookup _; rfl
    simp only [Option.map_some, Option.toList_some, List.flatMap_singleton, pad_ins]; rfl
theorem pad_ver {t} : (padI P i).ver t = i.ver t ∧ (padI P i).common = i.common := by cases i <;> exact ⟨rfl, rfl⟩
theorem pad_vers {d} : (padC P C).vers d (padQ P H q) = C.vers d q := by
  cases q <;> first | rfl | exact congrArg Option.toList pad_ver.1
theorem pad_pre {d} : (padC P C).pre d (padQ P H q) = padK P (C.pre d q) := by cases q <;> first | rfl | exact pad_add
theorem pad_hist : (padC P C).add P.E (padQ P H q) = padH P (C.add P.E q) := by
  simp only [Pub.add, Pub.news, pad_vers, pad_pre, pad_lk, padH, List.map_append, List.map_filterMap]
  congr 2
  · rw [show (padC P C).pays.map (·.1) = C.pays.map (·.1) from List.map_map]
    refine List.filterMap_congr fun u _ => ?_
    cases (C.pre false q).pays.lookup u; rfl
    cases (C.pre true q).pays.lookup u; rfl
    exact congrArg (fun f => some (u, f)) (funext fun d => by cases d <;> rfl)
  · rcases q with _ | _ | _ | ⟨_ | _ | _, _⟩ | _ | _ <;> rfl
  · cases q <;> try rfl
    rename_i i _; simp only [padQ]; cases i false <;> cases i true <;> rfl
theorem pad_made {u f t} : (pad P p).made (padK P K) u f t = p.made K u f t := by
  simp only [Side.made, pad_rest, pad_outs, List.filter_append, List.filter_map]; simp [pad, padK, Function.comp_def]
theorem pad_after {a} : (padC P C).after P.E (padQ P H q) a = padC P (C.after P.E q (unpad a)) := by
  cases q <;> cases a <;> try rfl
  · exact congrArg (fun K => ({ padC P C with K := K, t := C.t + 1 } : Pub G)) (funext fun d => pad_add)
  · simp only [Pub.after, Pub.book, padQ, unpad]; erw [pad_hist (q := .seen ..)]
    exact congrArg (fun K => ({ padC P C with toHist := _, K := K, t := C.t + 1 } : Pub G)) (funext fun d => by
      erw [pad_pre (q := .seen ..), pad_who]; rfl)
  · exact congrArg (fun K => ({ padC P C with K := K, t := C.t + 1 } : Pub G)) (funext fun d => by
      simp only [Pub.after, Pub.book, padQ, unpad, Function.update_apply]; split; exacts [pad_add, rfl])
  · simp only [Pub.after, Pub.book, padQ, unpad]; erw [pad_hist (q := .build ..)]; rfl
  · refine congrArg (fun K => ({ padC P C with K := K, t := C.t + 1, L := _, landed := _ } : Pub G)) (funext fun d => ?_)
    simp only [Pub.after, Pub.book, padQ, unpad, padK, padC, pad_lh]
    congr 2 <;> refine List.flatMap_congr fun x _ => ?_ <;> cases C.pays.lookup x.1 <;> try rfl
    exacts [congrArg (· ++ []) pad_made, congrArg (· ++ []) pad_ins]
theorem pad_ok {tip} (o : K.ok P.M tip i) : (padK P K).ok P.M tip (padI P i) := by
  have w : ∀ {p r f}, W1 K p tip r ∧ W2 P.M K p f → W1 (padK P K) (pad P p) tip r ∧ W2 P.M (padK P K) (pad P p) f := fun o => by
    simp only [W1, W2, pad_ins, pad_rest, pad_outs, List.forall_mem_append]; exact ⟨o.1, ⟨o.2.1, by simp⟩, o.2.2⟩
  rcases i with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;> try exact o
  · have o := of_decide_eq_true o
    exact decide_eq_true ⟨by simpa [pad_lk] using o.1, pad_outs ▸ List.forall_mem_append.2 ⟨o.2.1, by simp⟩, w o.2.2⟩
  · obtain ⟨p, a, o⟩ := of_decide_eq_true o
    exact decide_eq_true ⟨_, pad_lk.trans (congrArg _ a), w o⟩
theorem pad_J {β} (j : J H β) (nd : (H.pays.map (·.1)).Nodup) (cm : ∀ x ∈ H.pays, (x.2 false).common = (x.2 true).common)
    (ak : ∀ a ∈ H.asks, ∀ d, (a.x d).isOut = false) : J (padH P H) (padB H β) := by
  have bt : ∀ {u p}, H.pays.lookup u = some p → (p true).slots.length = (p false).slots.length ∧ gap P (p true) = gap P (p false) ∧
      ∀ k, if k < (p false).slots.length then padB H β u k = β u k ∧ β u k < (p true).slots.length else padB H β u k = k := fun e => by
    have := cm _ (look_mem e); simp only [Side.common, Prod.mk.injEq] at this
    refine ⟨this.1.symm, by simp only [gap, this], fun k => ?_⟩
    simp only [padB, e, Option.mem_def, Option.some.injEq, forall_eq']; split
    exacts [⟨rfl, List.mem_range.1 ((j.1 _ (look_mem e)).subset (List.mem_map_of_mem (List.mem_range.2 ‹_›)))⟩, rfl]
  have sh : ∀ a ∈ (padH P H).showings (padB H β), (a ∈ H.showings β ∧ ∀ d u k, a.x d = .out u k →
      ∀ p ∈ H.pays.lookup u, k < (p false).slots.length) ∨ ∃ u k, (∀ d, a.x d = .out u k) ∧
      ∃ p ∈ H.pays.lookup u, (p false).slots.length ≤ k := fun a m0 => by
    rcases mem_showings.1 m0 with m | ⟨y, m, _, e0, k, l, rfl⟩
    · exact .inl ⟨mem_showings.2 (.inl m), fun d u k e => by have := ak a m d; rw [e] at this; cases this⟩
    obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 (pad_lh.symm.trans e0)
    obtain ⟨b1, -, b2⟩ := bt e; have b2 := b2 k
    simp only [pad_name]; split at b2
    · refine .inl ⟨mem_showings.2 (.inr ⟨y, m, p, e, k, ‹_›, by rw [b2.1]⟩), fun d u k' g p' e' => ?_⟩
      obtain ⟨rfl, rfl⟩ := Thing.out.inj ((name_out.1 (congrArg Thing.isOut g)).symm.trans g)
      cases e.symm.trans e'; cases d; exacts [‹k < _›, by rw [if_pos rfl, b2.1, ← b1]; exact b2.2]
    · exact .inr ⟨y.u, k, fun d => by
        rw [b2, ite_self]; exact (pad_ge (P := P) (by cases d <;> omega)).2.2, p, e, by omega⟩
  refine ⟨List.forall_mem_map.2 fun x m => ?_, List.forall_mem_map.2 fun x m k l => ?_, fun a m c m' o => ?_,
    fun y m z m' e1 e2 _ e0 k l => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := bt (look_nd nd m)
    simp only [pad_len, List.range_add, List.map_append, b2, List.map_map]
    refine ((List.Perm.of_eq (List.map_congr_left fun k l => ?_)).trans (j.1 x m)).append (.of_eq (List.map_congr_left fun k _ => ?_))
    · exact (if_pos (List.mem_range.1 l) ▸ b3 k).1
    · have := b3 ((x.2 false).slots.length + k); rw [if_neg (by omega)] at this; rw [b1]; exact this
  · obtain ⟨b1, b2, b3⟩ := bt (look_nd nd m); have b3 := b3 k
    split at b3
    · simp only [b3.1, pad_lt ‹_›, pad_lt b3.2]; exact j.2.1 x m k ‹_›
    · simp only [b3, pad_ge (u := 0) (show (x.2 false).slots.length ≤ k by omega),
        pad_ge (u := 0) (show (x.2 true).slots.length ≤ k by omega), b1, b2, implies_true, and_self]
  · rcases sh a m with g | ⟨u, k, g, p, e, l⟩ <;> rcases sh c m' with g' | ⟨u', k', g', p', e', l'⟩
    · exact j.2.2.1 a g.1 c g'.1 o
    · exact iff_of_false (fun f => (g.2 _ _ _ (f.trans (g' _)) _ e').not_ge l') fun f => (g.2 _ _ _ (f.trans (g' _)) _ e').not_ge l'
    · exact iff_of_false (fun f => (g'.2 _ _ _ (f.symm.trans (g _)) _ e).not_ge l) fun f => (g'.2 _ _ _ (f.symm.trans (g _)) _ e).not_ge l
    · simp only [g, g']
  · obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 (pad_lh.symm.trans e0)
    obtain ⟨b1, -, b2⟩ := bt e; have b2 := b2 k
    simp only [pad_name]; split at b2
    · rw [b2.1]; exact j.2.2.2 y m z m' e1 e2 p e k ‹_›
    · rw [b2]; exact iff_of_true (pad_ge (P := P) (by omega)).2.2 (pad_ge (P := P) (by omega)).2.2
structure Pd (H : Hist G) : Prop where
  nd : (H.pays.map (·.1)).Nodup
  cm : ∀ x ∈ H.pays, (x.2 false).common = (x.2 true).common
  ak : ∀ a ∈ H.asks, ∀ d, (a.x d).isOut = false
theorem Pd.add (g : Pd C.toHist) {X} (al : C.allows P.E P.M X q) : Pd (C.add P.E q) := by
  simp only [Pub.allows, Pub.P, Bool.and_eq_true, decide_eq_true_eq] at al
  refine ⟨add_nd g.nd q, List.forall_mem_append.2 ⟨g.cm, fun x m => ?_⟩, List.forall_mem_append.2 ⟨g.ak, fun a m => ?_⟩⟩
  · obtain ⟨y, a, e⟩ := List.mem_map.1 (mem_news m).1
    obtain ⟨p, f, c⟩ := al.1.2.1 y a; cases (news_look m).symm.trans (e ▸ f); exact c
  · cases q <;> try cases m
    have o := (of_decide_eq_true al.2).1
    simp only at m; split at m; swap; cases m
    rename_i x _ _ x' e e'; cases List.mem_singleton.1 m
    have a := of_decide_eq_true (e ▸ o false); have a' := of_decide_eq_true (e' ▸ o true)
    rintro (_ | _)
    · cases x <;> first | rfl | exact absurd rfl a.2
    · cases x' <;> first | rfl | exact absurd rfl a'.2
theorem pad_allows (h1 : R.last = fun _ => none) (h2 : R.grid = none) (g : Pd C.toHist) (al : C.allows P.E P.M (XW P) q) :
    (padC P C).allows P.E P.M (X P R) (padQ P (C.add P.E q) q) := by
  have g' := g.add al
  have tm : ∀ (K : Book G) i, inTime P R K i = true := fun K i => by cases i <;> simp [inTime, h1]
  have xs : ∀ {K : Book G} {i}, (∀ x ∈ sideOf K i, ∀ j ∈ [0, 1, 2], onPay P K x.1 x.2 j) →
      ∀ x ∈ sideOf (padK P K) (padI P i), ∀ j ∈ [0, 1, 2], onPay P (padK P K) x.1 x.2 j := fun {K i} h x m j l => by
    obtain ⟨y, a, rfl⟩ : ∃ y ∈ sideOf K i, x = (pad P y.1, y.2) := by
      cases i <;> try cases m
      · exact ⟨_, rfl, rfl⟩
      · simp only [padI, sideOf, pad_lk, Option.mem_def, Option.map_eq_some_iff] at m ⊢
        obtain ⟨_, ⟨p, a, rfl⟩, rfl⟩ := m; exact ⟨_, ⟨p, a, rfl⟩, rfl⟩
    have := h y a j l
    match j with | 0 | 1 | 2 => simp only [onPay, pad_ins]; exact this
  have rm : ∀ {i : Ins G}, i.room → roomy (padI P i) := fun {i} h => by
    cases i <;> try rfl
    refine decide_eq_true fun o m => ?_
    rw [pad_outs, List.zipIdx_append] at m
    refine (List.mem_append.1 m).imp (fun m => ?_) fun m => ?_
    · have := List.snd_lt_of_mem_zipIdx m; have := (of_decide_eq_true h).2; simp [pad, groups]; omega
    · obtain ⟨_, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx m); rw [← e]; exact ⟨rfl, by rintro _ ⟨⟩; rfl⟩
  simp only [Pub.allows, Pub.P, XW, X, Bool.and_eq_true, decide_eq_true_eq, pad_vers, pad_hist, pad_lh] at al ⊢
  obtain ⟨⟨⟨⟨ib, -⟩, x, sh⟩, p1, p2⟩, o⟩ := al
  refine ⟨⟨?_, fun y m => let ⟨p, a, c⟩ := p1 y m; ⟨_, congrArg _ a, by
    simp only [Side.common, Prod.mk.injEq] at c; simp only [Side.common, pad_len, gap, c]; simp only [pad, c]⟩, ?_⟩, ?_⟩ <;> cases q <;>
    simp only [padQ, Xs, Xh, Xr, shared, inBand, tm, h2, (pad_ver (t := 0)).2, decide_eq_true_eq, and_self, implies_true, true_and,
      Option.isSome_none, Bool.false_eq_true, false_implies] at * <;> try assumption
  · exact ⟨fun d => xs (x d), by simp only [padC, pad_who]; exact sh, fun d => rm (ib d)⟩
  · exact ⟨xs x, rm ib⟩
  · exact ⟨fun d => pad_ok (o.1 d), o.2.imp_right fun j => pad_J j g'.nd g'.cm g'.ak⟩
  · exact pad_ok o
  · exact ⟨o.1, pad_J o.2 g'.nd g'.cm g'.ak⟩
local notation "SC" => scheme (U := U) P S R
local notation "SP" => padded (U := U) P S R
theorem mapM_len {α β} {f : α → Option β} : ∀ {l l'}, List.mapM f l = some l' → l'.length = l.length
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, -, _, e, ⟨⟩⟩ := e; exact congrArg (· + 1) (mapM_len e)
theorem pad_exec : σ.exec SC ω b (padC P C) (padI P i) = σ.exec SP ω b C i := by
  simp only [Priv.exec, show (padC P C).K b = padK P (C.K b) from rfl, pad_who]
  rcases i with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;> try rfl
  rename_i u p r f
  simp only [padI, Priv.alg, pad_ins, pad_outs, List.mapM_append, List.map_append]
  cases e : p.ins.mapM fun h => (σ.took.lookup h).map (·.2); rfl
  cases e' : p.outs.mapM fun o => (σ.res o.2.2.1).map (·, o.2.2.2); rfl
  rw [mapM_f2 (f := fun o : Nat × Bool × (Nat ⊕ Nat) × Nat => (σ.res o.2.2.1).map (·, o.2.2.2))
    (l := (List.range' p.slots.length (gap P p)).map (·, false, .inl 0, 0)) (l' := (List.range' p.slots.length (gap P p)).map fun _ => (0, 0))
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl))), List.map_map,
    List.map_congr_left fun o m => (pad_lt (out_lt m)).2, List.map_congr_left (g := fun _ => 0) (l := List.range' ..) fun k m => by
      exact (pad_ge (u := 0) (List.mem_range'_1.1 m).1).2.1]
  refine congrArg (σ.run SP ω C _) ?_
  simp only [List.map_const', List.length_range', padded, mapM_len e, mapM_len e', sl_len (U := U) p]
  rfl
theorem zip_app {α β} (l l' : List α) (m : List β) : (l ++ l').zip m = l.zip m ++ l'.zip (m.drop l.length) := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => cases m <;> simp [ih]
theorem pad_opened (n : ∀ x ∈ K.pays, ∀ o ∈ x.2.outs, o.2.2.1 ≠ .inl 0) {l} :
    (opened (padK P K) l).filter (·.2.1.1 ≠ 0) = opened K l := by
  simp only [opened, List.filter_flatMap, pad_lk]
  refine List.flatMap_congr fun x _ => ?_
  cases e : K.pays.lookup x.1.u; rfl
  simp only [Option.map_some, Option.toList_some, List.flatMap_singleton, pad_outs, zip_app, List.filterMap_append, List.filter_append]
  rw [List.filter_eq_nil_iff (l := List.filterMap _ (List.zip (List.map ..) _)).2, List.append_nil,
    List.filterMap_congr fun o m => by rw [(pad_lt (out_lt (List.of_mem_zip m).1)).1], List.filter_eq_self.2]
  all_goals
    intro o m0
    obtain ⟨y, m, g0⟩ := List.mem_filterMap.1 m0
    obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 g0
  · exact decide_eq_true fun c => n _ (look_mem e) _ (List.mem_of_getElem? (opn_out g)) (congrArg _ c)
  · obtain ⟨k, l, c⟩ := List.mem_map.1 (List.of_mem_zip m).1
    rw [← c, (pad_ge (u := 0) (List.mem_range'_1.1 l).1).1] at g; split at g <;> cases g; simp
theorem pad_land {x} : land SC ω b (padC P C) σ x = land SP ω b C σ x := by
  simp only [land, show (padC P C).pays = (padH P C.toHist).pays from rfl, pad_lh]
  cases C.pays.lookup x.1.u; rfl
  simp only [Option.map_some, Option.elim, pad_outs, zip_app, List.filter_append]
  rw [List.filter_eq_nil_iff (l := List.zip (List.map ..) _).2 fun o m => by
    obtain ⟨k, l, c⟩ := List.mem_map.1 (List.of_mem_zip m).1; rw [← c]; simp, List.append_nil]; rfl
theorem pad_answer (n : ∀ x ∈ (C.pre b q).pays, ∀ o ∈ x.2.outs, o.2.2.1 ≠ .inl 0) :
    (answer P.E SC ω b (padC P C) σ (padQ P H q)).map unpad id = answer P.E SP ω b C σ q := by
  have sh : ∀ {σ : Priv G} {y r}, (σ.show SC (padK P (C.pre b q)) y r).map unpad id = σ.show SP (C.pre b q) y r := fun {_ _ r} => by
    rcases r with _ | ⟨_, _⟩; rfl
    simp only [Priv.show, Prod.map, unpad, Multiset.filter_coe, pad_opened n]; rfl
  cases q with
  | seen i β =>
    have := fun i => pad_exec (P := P) (S := S) (R := R) (C := C) (ω := ω) (b := b) (σ := σ) (i := i)
    have pr := pad_pre (P := P) (C := C) (H := H) (q := .seen i β) (d := b)
    simp only [answer, padQ] at pr ⊢
    rw [pr]
    cases e : i b <;> simp only [padI, ← this] <;> try exact sh
    show Prod.map _ _ (Prod.map _ _ (σ.run SP ω C _ (SP).addr)) = _
    generalize σ.run SP ω C _ _ = r; rcases r with ⟨_ | _, _⟩ <;> rfl
  | unseen d i =>
    simp only [answer, padQ, pad_exec]; split; rfl
    rcases i with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;> rfl
  | hear => simp only [answer, padQ]; exact sh
  | build k x β =>
    simp only [answer, padQ]; cases (x b).mapM σ.find; rfl
    have := fun l => pad_opened (P := P) n (l := l)
    simp only [Option.elim, Pub.pre] at this ⊢; split
    · simp only [Prod.map, unpad, Multiset.filter_coe]; erw [this]; rfl
    show Prod.map _ _ (Prod.map _ _ (σ.run SP ω C _ ((SP).build _ _))) = _
    generalize σ.run SP ω C _ _ = r; rcases r with ⟨_ | _, _⟩; rfl
    simp only [Prod.map, unpad, Multiset.filter_coe]; erw [this]; rfl
  | give a x =>
    simp only [answer, padQ]; show Prod.map _ _ (Option.elim ((C.K b).adr.lookup _) _ _) = _
    cases (C.K b).adr.lookup _; rfl
    simp only [Option.elim]
    show Prod.map _ _ (Prod.map _ _ (σ.take SP ω C (.given C.t) _ (a, x))) = _
    generalize σ.take SP ω C _ _ _ = r; rcases r with ⟨_ | _, _⟩ <;> rfl
  | block B =>
    simp only [answer, padQ, show (padC P C).pays.map (·.1) = C.pays.map (·.1) from List.map_map]
    show Prod.map _ _ (if (SP).valid B ω C.L σ.box then _ else _) = _
    split; swap; rfl
    exact congrArg _ (congrArg (List.foldl · σ _) (funext₂ fun _ _ => pad_land (C := { C with L := C.L ++ [B] })))
theorem pad_game (h1 : R.last = fun _ => none) (h2 : R.grid = none) (A : Adv G) : ∀ {C σ}, Pd C.toHist →
    (∀ x ∈ (C.K b).pays, ∀ o ∈ x.2.outs, o.2.2.1 ≠ .inl 0) →
    game P.E P.M SP (XW P) ω b A C σ = game P.E P.M SC (X P R) ω b (padA P A C) (padC P C) σ := by
  induction A with
  | out => intros; rfl
  | call c k ih => exact fun g n => ih _ g n
  | query q k ih =>
    intro C σ g n
    simp only [game, padA]; split
    swap
    · rw [game, if_neg (by simp [Pub.allows, Book.ok])]; cases q <;> exact ih _ g n
    rename_i al
    have fm := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 al).1).1).1).2
    have ad : ∀ {i t a}, named i → ∀ x ∈ ((C.K b).add t a i).pays, ∀ o ∈ x.2.outs, o.2.2.1 ≠ .inl 0 := fun {i _ _} c =>
      List.forall_mem_append.2 ⟨n, by cases i <;> first | exact List.forall_mem_singleton.2 (of_decide_eq_true c) | nofun⟩
    rw [game, if_pos (pad_allows h1 h2 g al), pad_after, ← pad_answer (H := C.add P.E q) (by
      cases q <;> first | exact n | exact ad (of_decide_eq_true fm b))]
    refine ih _ ?_ ?_ <;> generalize Prod.fst _ = a <;> cases q <;> cases a <;>
      first | exact g | exact g.add al | exact n | exact ad (of_decide_eq_true fm b) |
        exact ad (t := C.t) (a := .inr C.t) (of_decide_eq_true fm b) | skip
    simp only [Pub.after, Pub.book, Function.update_apply]; split
    exacts [by subst b; exact ad fm, n]
/-- **Ideal encryption**: the clauses are Own inputs, Ground, Age and Shared keys. -/
theorem passes_w {N Q} {Z : Bool → Nat} (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (sig U))
    (h1 : R.last = fun _ => none) (h2 : R.grid = none)
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P S R s t (padA P A .init)) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P S R s t (padA P A .init)) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M (padded P S R) (XW P) N l A ≤ 2 * Q * (Z false + Z true) / N := by
  have : ∀ ω b, play P.E P.M SP (XW P) ω b A = play P.E P.M SC (X P R) ω b (padA P A .init) :=
    fun ω b => pad_game h1 h2 A ⟨.nil, nofun, nofun⟩ nofun
  simp only [advantage, this]; exact passes hP hS hL hN _ hb hc
#print axioms passes_w
end PrivacyGame.Recursive
