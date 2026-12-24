import Counters.ReadPoints
import Game.ReadBirthday
import Game.LiteralWallet
/-! Values and lists of calls depend on H only at the listed calls -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {P : Params} {S : PrunedLedger.Scheme Nat} {H H' : Hash Nat}
theorem flat_eq {α} {l : List α} {f g : α → List Call} (h : Agree H H' (l.flatMap f))
    (e : ∀ x ∈ l, Agree H H' (f x) → g x = f x) : l.flatMap g = l.flatMap f :=
  List.flatMap_congr fun x m => e x m (ag_flat.1 h x m)
theorem treeCalls_eq {t} : ∀ {d l}, Agree H H' (treeCalls H t d l) → treeCalls H' t d l = treeCalls H t d l
  | 0, [], _ | _ + 1, [], _ | 0, _ :: _, _ => rfl
  | d + 1, x :: l, h => by
    simp only [treeCalls, ag_cons, ag_append] at h
    simp only [treeCalls, tree_loc h.2.1, tree_loc h.2.2, treeCalls_eq h.2.1, treeCalls_eq h.2.2]
theorem forestCalls_eq {t ls} (h : Agree H H' (forestCalls P H t ls)) : forestCalls P H' t ls = forestCalls P H t ls := by
  rw [forestCalls, roots_loc h, treeCalls_eq (ag_append.1 h).2, flat_eq (ag_append.1 h).1 fun _ _ => treeCalls_eq]; rfl
theorem anchorCalls_eq {ch} (h : Agree H H' (anchorCalls P H ch)) : anchorCalls P H' ch = anchorCalls P H ch := by
  have l := anchor_loc h
  simp only [anchorCalls, List.cons_append, ag_cons, ag_append] at h
  simp only [anchorCalls, l.rt, l.hist, l.files, forestCalls_eq h.2.1.1, forestCalls_eq h.2.1.2]
theorem anchors_loc {ch} (h : Agree H H' (anchors P H ch)) : (∀ ℓ, AnL P H H' (ch.take ℓ)) ∧ anchors P H' ch = anchors P H ch :=
  ⟨fun ℓ => List.take_eq_take_min ▸ anchor_loc (ag_flat.1 h _ (List.mem_range.2 (by omega))), flat_eq h fun _ _ => anchorCalls_eq⟩
theorem note_eq {N : Note Nat} (h : Agree H H' (N.calls H)) : N.calls H' = N.calls H := by
  simp only [Note.calls, (Note.loc h).1]
theorem keys_eq {K : Keys Nat} {k N fs} (h : Agree H H' (K.calls H k N fs)) : K.calls H' k N fs = K.calls H k N fs := by
  have l := Keys.loc h
  simp only [Keys.calls, List.cons_append, ag_cons, ag_append] at h
  simp only [Keys.calls, l.1, note_eq h.2.1, Full.calls_eq h.2.2]
theorem formV_eq {Y : WForm} (h : Agree H H' (Y.callsV P H)) : Y.callsV P H' = Y.callsV P H :=
  congrArg _ (flat_eq (ag_append.1 h).2 fun _ _ => Wit.calls_eq)
theorem callsV_eq {ch} (h : Agree H H' (callsV P H ch)) : callsV P H' ch = callsV P H ch := by
  rw [callsV, flat_eq (ag_append.1 h).1 fun _ _ => anchorCalls_eq, flat_eq (ag_append.1 h).2 fun _ _ => formV_eq]; rfl
theorem run_calls_eq {R : Run Nat} (h : Agree H H' (R.calls P H)) : R.calls P H' = R.calls P H := by
  have l := Run.loc h
  simp only [Run.calls, l.tx]
  refine congrArg _ (flat_eq (ag_append.1 h).2 fun c m g => ?_)
  simp only [List.cons_append, ag_append, ag_cons] at g
  have fe : ∀ f, c.fee = some f → f.κ H' = f.κ H ∧ H' .fee [f.κ H, f.w, f.cap] = H .fee [f.κ H, f.w, f.cap] := fun f e => by
    have := g.2.2.1.2; rw [e] at this; exact ⟨l.fee c m f e, (ag_cons.1 (ag_cons.1 this).2).1⟩
  have : c.bArgs P H' = c.bArgs P H := by
    unfold DCell.bArgs; congr 1
    · exact List.map_congr_left fun x hx => by
        rw [(l.act c m x hx).1, (l.act c m x hx).2]; exact (ag_cons.1 (ag_flat.1 g.2.2.2 x hx)).1
    · cases hf : c.fee; rfl
      simp only []; rw [(fe _ hf).1]; exact (fe _ hf).2
  rw [this, l.rng c m, (l.op c m).1, Opening.calls, (l.op c m).2.1, rkCalls, rkArgs, List.map_congr_left (l.ak c m),
    flat_eq g.2.2.2 fun x hx a => by rw [(l.act c m x hx).1, (l.act c m x hx).2, note_eq (ag_cons.1 a).2]]
  cases hf : c.fee; rfl
  simp only [(fe _ hf).1]; rfl
theorem find_congr {α} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by simp only [List.find?_cons, h x (.head _), find_congr fun y m => h y (.tail _ m)]
theorem search_loc {ws ch} (h : Agree H H' (search P H ws ch)) (a : Agree H H' (callsV P H (dress P H ws ch))) :
    dress P H' ws ch = dress P H ws ch ∧ search P H' ws ch = search P H ws ch := by
  refine ⟨List.map_congr_left fun b m => List.map_congr_left fun Y y => congrArg (WForm.mk Y · []) (List.map_congr_left
    fun j l => congrArg (Option.getD · _) (find_congr fun w k => ?_)), flat_eq h fun Y _ g => flat_eq g fun j _ g =>
      flat_eq g fun w _ g => ?_⟩
  · have g := ag_append.1 (ag_flat.1 (ag_flat.1 (ag_flat.1 h Y (List.mem_flatten.2 ⟨_, List.fst_mem_of_mem_zipIdx m, y⟩)) j l) w k)
    have an := (anchors_loc (ch := ch) (by simpa only [dress_pub, ← pub_len', anchors] using (ag_append.1 a).1)).1
    have pb : H' .pub [Y.eff.id] = H .pub [Y.eff.id] := by
      obtain ⟨z, mz, e⟩ := List.mem_map.1 (show (b.2, Y) ∈ (forms (dress P H ws ch)).map fun x => (x.1, x.2.toForm) by
        rw [← forms_pub', dress_pub]; exact List.mem_flatMap.2 ⟨b, m, List.mem_map_of_mem y⟩)
      exact (Prod.mk.inj e).2 ▸ (ag_cons.1 (ag_cons.1 (ag_append.1 (ag_flat.1 (ag_append.1 a).2 z mz)).1).2).1
    simp only [(an _).an, decide_eq_decide]
    refine exists_congr fun ℓ => and_congr_right' ?_
    split at g
    · exact (Wit.loc (x := Y.inst P (anchor P H (ch.take ℓ)) j) g.2).v pb
    · exact iff_of_false (fun v => ‹¬ _› ((Opening.loc g.1).2 ▸ v.2.1.2.2)) fun v => ‹¬ _› v.2.1.2.2
  · have g := ag_append.1 g
    rw [Opening.calls, (Opening.loc g.1).1, (Opening.loc g.1).2]
    split; exacts [by rw [Wit.calls_eq (if_pos ‹_› ▸ g.2)]; rfl, rfl]
section
variable {K K' : Keys Nat} {q : Req Nat} {z sig ℓ fee : Nat} {memo : List Nat} {ch : Chain}
/-- the keys agree where they are used -/
def KAg (K K' : Keys Nat) (ks : List Nat) : Prop := K'.avk = K.avk ∧ K'.hk = K.hk ∧ ∀ k ∈ ks, K'.β k = K.β k ∧ K'.nk k = K.nk k
theorem KAg.full {ks k} (g : KAg K K' ks) (m : k ∈ ks) : K'.full H k = K.full H k ∧ K'.calls H k = K.calls H k := by
  have : K'.full H k = K.full H k := funext fun N => by simp only [Keys.full, g.1, g.2.2 k m]
  exact ⟨this, funext₂ fun N fs => by simp only [Keys.calls, g.1, g.2.2 k m, this]⟩
theorem KAg.plan (g : KAg K K' (q.ins.map (·.1))) : coin H K' q z = coin H K q z ∧ rho H K' q z id = rho H K q z id ∧
    plan P H K' q z id memo = plan P H K q z id memo ∧
    planCalls P H K' q z memo sig ch ℓ fee = planCalls P H K q z memo sig ch ℓ fee := by
  have a : coinArgs K' q z = coinArgs K q z := funext₂ fun _ _ => by simp only [coinArgs, g.2.1]
  have c : coin H K' q z = coin H K q z := funext₂ fun _ _ => by simp only [coin, a]
  have o : order H K' q z id = order H K q z id := by simp only [order, c]
  have d : ground H K' q z id = ground H K q z id := by simp only [ground, o]
  have r : rho H K' q z id = rho H K q z id := by simp only [rho, c, d]
  have i : items H K' q z id = items H K q z id := by
    simp only [items, o, c, r, g.1]
    refine List.map_congr_left fun ⟨y, i⟩ m => ?_
    rcases y with ⟨k, M⟩ | _; swap; rfl
    have := List.mem_map_of_mem (f := (·.1)) ((mem_num ((List.mem_insertionSort _).1 m)).2.1 _ rfl)
    simp only [(g.full this).1, (g.2.2 k this).1]
  have p : PrunedLedger.plan P H K' q z id memo = PrunedLedger.plan P H K q z id memo := by
    have o : clearAt P H K' q z id = clearAt P H K q z id := by simp only [clearAt, o]
    have e : dcell P H K' q z id = dcell P H K q z id := funext fun _ => by simp only [dcell, vacantβ, i, c, r, o]
    have f : popen P H K' q z id = popen P H K q z id := funext fun _ => by simp only [popen, e, g.1]
    have : pcell P H K' q z id = pcell P H K q z id := funext fun _ => by
      simp only [pcell, vacantβ, i, c, r, o, d, f, g.1]
    simp only [PrunedLedger.plan, e, f, this, g.1]
  refine ⟨c, r, p, ?_⟩
  simp only [planCalls, a, c, d, r, p, g.1]
  rw [List.flatMap_congr (l := q.ins) fun x m => by rw [(g.full (List.mem_map_of_mem m)).2]]
theorem plan_more (h : Agree H H' (planCalls P H K q z memo sig ch ℓ fee)) (a : AnL P H H' (ch.take ℓ)) (hc : 0 < q.c P) :
    (∀ r i, q.Uses P r i → coin H' K q z r i = coin H K q z r i) ∧ rho H' K q z id = rho H K q z id ∧
    planCalls P H' K q z memo sig ch ℓ fee = planCalls P H K q z memo sig ch ℓ fee := by
  have p := plan_loc h; have b := build_loc h a hc
  simp only [planCalls, WForm.calls, List.cons_append, List.nil_append, ag_append, ag_cons] at h
  obtain ⟨⟨⟨⟨⟨co, pb, rh, -⟩, ou⟩, hi⟩, ru⟩, v, s⟩ := h
  have h1 : q.c P ≤ q.n + P.C - 1 := Nat.div_le_self _ _
  have h2 : q.c P * P.C ≤ q.n + P.C - 1 := Nat.div_mul_le_self _ _
  have co : ∀ r i, q.Uses P r i → coin H' K q z r i = coin H K q z r i := fun r i u => ag_map.1 (ag_flat.1 co r
    (List.mem_range.2 (by unfold Req.Uses at u; omega))) i (List.mem_filter.2 ⟨List.mem_range.2 (by
      unfold Req.Uses at u; omega), decide_eq_true u⟩)
  have o : order H' K q z id = order H K q z id := sort_congr _ fun a ha b hb => by
    rw [co 0 _ (.inl ⟨by omega, (mem_num ha).1⟩), co 0 _ (.inl ⟨by omega, (mem_num hb).1⟩)]
  have g : ground H' K q z id = ground H K q z id := by
    unfold ground; rw [o]; split; · exact pb
    cases hx : (order H K q z id).findSome? _; rfl
    obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some hx
    exact (Keys.loc (ag_flat.1 hi _ ((mem_num ((List.mem_insertionSort _).1 hx)).2.1 _ (by simpa using e)))).2.1
  have r : rho H' K q z id = rho H K q z id := by rw [rho, g, co 7 1 (by simp [Req.Uses])]; exact rh
  refine ⟨co, r, ?_⟩
  simp only [planCalls, WForm.calls, WForm.callsS, p, b, g, r, co 7 1 (by simp [Req.Uses]), run_calls_eq ru, formV_eq v,
    (WForm.locV v).tx]
  rw [flat_eq hi fun _ _ => keys_eq, flat_eq s fun _ _ => SWit.calls_eq, flat_eq ou fun x m _ => by
    have := List.mem_zipIdx m
    rw [co 4 _ (.inr (.inl (by unfold Req.n; omega))), co 3 _ (.inr (.inl (by unfold Req.n; omega))),
      co 2 _ (.inr (.inl (by unfold Req.n; omega)))]]
end
end PrivacyGame.Recursive
