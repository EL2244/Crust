import PrunedLedger.NamedDerivations
import PrunedLedger.LinkedCompleteness
import PrunedLedger.SweepDefaults
import Ledger.ProveEvidence
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {r : Row} {ch : Chain}
def Gv (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (r : Row) (l : List Take) (a b : List Nat) : Prop :=
  ∀ tk rest W, a ⊆ tk → (∀ tk', tk ⊆ tk' → b ⊆ tk' → Takes T H S G r W rest tk') → Takes T H S G r W (l ++ rest) tk
local notation "GV" => Gv T H S G r
theorem Gv.nil {a b} (h : b ⊆ a) : GV [] a b := fun tk _ _ s k => k tk (fun _ => id) fun _ m => s (h m)
theorem Gv.one {t : Take} {a} (h : ∀ tk, a ⊆ tk → t.Ok T H S G r tk) : GV [t] a (t.adds H) :=
  fun tk _ _ s k => ⟨h tk s, k _ (List.subset_append_right ..) (List.subset_append_left ..)⟩
theorem Gv.app {l l' a b a' c d} (h : GV l a b) (g : GV l' a' c) (s : a' ⊆ a ++ b) (t : d ⊆ b ++ c) : GV (l ++ l') a d :=
  fun tk rest W u k => by
    rw [List.append_assoc]
    exact h _ _ _ u fun t1 x y => g _ _ _ (fun _ m => (List.mem_append.1 (s m)).elim (fun m => x (u m)) (y ·)) fun t2 z w =>
      k _ (fun _ m => z (x m)) fun _ m => (List.mem_append.1 (t m)).elim (fun m => z (y m)) (w ·)
theorem Gv.flat {α} {f : α → List Take} {g a} : ∀ l : List α, (∀ x ∈ l, GV (f x) a (g x)) → GV (l.flatMap f) a (l.flatMap g)
  | [], _ => .nil nofun
  | x :: l, h => (h x (.head _)).app (Gv.flat l fun y m => h y (.tail _ m)) (List.subset_append_left ..) fun _ => id
theorem Gv.tree {a} (z : 0 ∈ a) : ∀ n l, l ⊆ a → GV (treeTk H n l) a [tree (H .jn) n l]
  | n, [], _ => by rw [tree_nil]; cases n <;> exact .nil (by simpa)
  | 0, x :: _, h => .nil (List.cons_subset.2 ⟨h (.head _), nofun⟩)
  | n + 1, _ :: _, h => ((Gv.tree z n _ fun x m => h (List.mem_of_mem_take m)).app (Gv.tree z n _ fun x m => h (List.mem_of_mem_drop m))
      (List.subset_append_left ..) fun _ => id).app (.one fun _ s => ⟨s (.head _), s (.tail _ (.head _))⟩)
      (List.subset_append_right ..) (List.subset_append_right ..)
theorem Gv.chain : ∀ l W, GV (chainTk H W l) (W :: l) [chain H W l]
  | [], _ => .nil fun _ => id
  | u :: l, W => (Gv.one (t := .join false W u) fun _ s => ⟨s (.head _), s (.tail _ (.head _))⟩).app (Gv.chain l _)
      (by intro x; simp [Take.adds, jt]; tauto) (List.subset_append_right ..)
theorem Gv.cut : ∀ l W, GV (cutTk H W l) [M.chain H W l] (W :: l)
  | [], _ => .nil fun _ => id
  | u :: l, W => (Gv.cut l _).app (Gv.one (t := .split false W u) (a := [H .ls [W, u]]) fun _ s => s (.head _))
      (by simp) (by intro x; simp [Take.adds]; tauto)
theorem Gv.fin {l a b ws tk} (h : GV l a b) (s : a ⊆ 0 :: tk) (w : ws ⊆ b) :
    Takes T H S G r (top H ws) (l ++ chainTk H 0 ws) (0 :: tk) :=
  h _ _ _ s fun t1 x y => by
    rw [← List.append_nil (chainTk ..)]
    refine Gv.chain ws 0 _ _ _ (List.cons_subset.2 ⟨x (.head _), fun _ m => y (w m)⟩) fun t2 z q => ?_
    show top H ws ∈ t2
    unfold top; split
    exacts [z (y (w (.head _))), q (.head _)]
theorem adds_named {root m} : ∀ (l : List Slot) t, (∀ s ∈ l, s.Signed H S root m ∧ s.place ∉ t) → (l.map (·.place)).Nodup →
    Adds H S root m l l.length t 0 ((l.map (·.place)).reverse ++ t)
  | [], t, _, _ => ⟨rfl, by simp⟩
  | s :: l, t, h, n => have n := List.nodup_cons.1 n
    have k := adds_named l (s.place :: t) (fun y m => ⟨(h y (.tail _ m)).1, fun q => (List.mem_cons.1 q).elim
      (fun e => n.1 (List.mem_map.2 ⟨y, m, e⟩)) (h y (.tail _ m)).2⟩) n.2
    ⟨(h s (.head _)).1, (h s (.head _)).2, by simp, by simpa using k⟩
theorem read_named (hT : T.Ok) (f1 : Fits T ch) {ℓ q f} (hl : ℓ ≤ ch.length) (hf : f < ep T.P ℓ) (n : q ∉ 0 :: F T.P ch f) :
    ∃ x, readOf T.P H (ch.take ℓ) q f = some x ∧ x.Ok T.P H q f (hist T.P H (ch.take ℓ)) := by
  rw [List.mem_cons, ← show _ ∈ F T.P (ch.take ℓ) f ↔ _ ∈ F T.P ch f from PrunedLedger.F_final (hT.at 0) hf, ← List.mem_cons] at n
  obtain ⟨x, h⟩ := PrunedLedger.readOf_some (H := H) n
  refine ⟨x, h, ?_⟩
  simp only [readOf, Option.ite_none_left_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨-, g, hg, rfl⟩ := h
  have p := List.find?_some hg; have m := List.mem_of_find?_eq_some hg
  simp only [decide_eq_true_eq] at p
  have len : (ch.take ℓ).length = ℓ := by simp [hl]
  have e : (files T.P H (ch.take ℓ) (ep T.P ℓ)).getD f [] = file H (F T.P (ch.take ℓ) f) := by simp [files, List.getD, hf]
  obtain ⟨a, b⟩ := paths_complete (P := T.P) (H .hn) (ls := files T.P H (ch.take ℓ) (ep T.P ℓ)) (i := f) (x := H .gap [g.1, g.2])
    (by have := f1.1; have := ep_le (P := T.P) (le_refl ℓ); have := Nat.div_le_self ℓ T.P.E
        simp [files]; omega) (by simpa [files])
    (by rw [e]; have := gaps_len (F T.P (ch.take ℓ) f); have := f1.2 ℓ f; simp [file]; omega)
    (by rw [e]; exact List.mem_map.2 ⟨g, m, rfl⟩)
  rw [hist, len]; exact ⟨b, p.1, p.2, a⟩
theorem child_ok (c : Cache) (n : c.facts.length ≤ 2 ^ dc) {o} (m : H .cr (c.args H dc) ∈ o) :
    (c.child H dc).facts = c.facts ∧ (c.child H dc).Ok H dc o := by
  refine ⟨by simp [Cache.child, Child.facts, Function.comp_def], m, List.forall_mem_map.2 fun x m => ⟨sibs_len .., (sibs_ok _ _ _ _
      (by have := List.snd_lt_of_mem_zipIdx m; omega) ?_).1⟩⟩
  rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 m]; rfl
theorem cache_ok (hT : T.Ok) (f1 : Fits T ch) (L : List (Nat × Nat)) (n : L.length ≤ 2 ^ dc) : ∀ ℓ ≤ ch.length,
    (∀ x ∈ L, ∀ f < ep T.P ℓ, x.1 ≤ f → H .nf [x.2, f] ∉ 0 :: F T.P ch f) → Der T H S G dc r (cacheD T H dc ch L ℓ) ∧
      H .cr ((held' T H ch L ℓ).args H dc) ∈ (cacheD T H dc ch L ℓ).map (·.out H dc)
  | 0, _, _ => ⟨⟨⟨rfl, List.forall_mem_map.2 fun _ _ => by simp [Swept, Sweep, ep, nfs]⟩, trivial⟩,
      by simp [cacheD, sync, held', Step.out, Step.call, CStep.cache, Call.val, ep, an, Function.comp_def]⟩
  | ℓ + 1, hl, h => by
    obtain ⟨e1, e2⟩ := ep_succ T.P ℓ
    obtain ⟨old, om⟩ := cache_ok hT f1 L n ℓ (by omega) fun x m f p => h x m f (by omega)
    refine ⟨⟨⟨(child_ok _ (by simpa [sync, CStep.cache]) (.head _)).2, (child_ok _ (by simpa [held']) (.tail _ om)).2, .inl rfl, .inl rfl,
      List.forall_mem_map.2 fun x m => .inr ?_⟩, ⟨lift_exists hT (Nat.lt_succ_self ℓ) e2, List.forall_mem_map.2 fun x q => ?_⟩, old⟩, .head _⟩
    · simp only [Joined, (child_ok _ (by simpa [held']) om).1]
      rw [(child_ok _ (by simpa [sync, CStep.cache]) (.head [])).1]
      by_cases c : ep T.P (ℓ + 1) ≤ x.1
      · exact .inl (List.mem_map.2 ⟨_, List.mem_map_of_mem m, by rw [if_pos c, min_eq_right c]⟩)
      · exact .inr (.inr ⟨_, List.mem_map_of_mem m, _, List.mem_map_of_mem (List.mem_map_of_mem m), rfl,
          by rw [if_neg c], by congr 1; omega⟩)
    · by_cases m : x.1 < ep T.P (ℓ + 1) ∧ ep T.P (ℓ + 1) = ep T.P ℓ + 1
      · obtain ⟨y, u, k⟩ := read_named (H := H) hT f1 hl (by omega) (h x q (ep T.P ℓ) (by omega) (by omega))
        rw [if_pos m, u, if_neg (by omega)]; exact ⟨rfl, ⟨m.2.symm, by simpa using k⟩, by simp [nfs, m]⟩
      · rw [if_neg m, show (if ep T.P (ℓ + 1) ≤ x.1 then ep T.P (ℓ + 1) else ep T.P ℓ) = ep T.P (ℓ + 1) by split <;> omega]
        simp [Swept, Sweep, nfs]
theorem cache_len (L) : ∀ ℓ, (cacheD T H dc ch L ℓ).length = 2 * ℓ + 1
  | 0 => rfl | ℓ + 1 => by simp only [cacheD, List.length_cons, cache_len L ℓ]; omega
theorem der_len (b ℓ Y e) : (der T H dc r ch b ℓ Y e).length = Y.eff.c * (if b then 2 * ℓ + 2 else 1) + 1 := by
  cases b <;> simp [der, payD, List.length_flatMap, cache_len]
theorem Der.flat {α} {f : α → List Step} : ∀ l : List α, (∀ x ∈ l, Der T H S G dc r (f x)) → Der T H S G dc r (l.flatMap f)
  | [], _ => trivial | x :: l, h => (Der.flat l fun y m => h y (.tail _ m)).append (h x (.head _))
theorem der_ok (hT : T.Ok) {b : Bool} {ℓ} (hl : ℓ ≤ ch.length) {Y : WForm} {e} (c0 : 0 < Y.eff.c) (p : Passing T H r S G Y.eff e)
    (ee : Y.e = ep T.P ℓ) (v : ∀ j < Y.eff.c, let x := Y.inst (T.par r) (an T H ch ℓ) j
      VRest H (T.par r) x (Y.v j) (span T H (ancs T H ch ℓ)) ∧ if b then Fits T ch ∧ (Y.v j).spends.length ≤ 2 ^ dc ∧
        ∀ s ∈ (Y.v j).spends, ∀ f < Y.e, s.2.birth T.P ≤ f → s.1.nf H f ∉ 0 :: F T.P ch f else V8 (T.par r) H x (Y.v j)) :
    Der T H S G dc r (der T H dc r ch b ℓ Y e) := by
  refine ⟨⟨List.forall_mem_map.2 fun j hj => ⟨List.mem_map.2 ?_, .inl (.inr rfl)⟩, ?_⟩, .flat _ fun j hj => ?_⟩
  · cases b <;> exact ⟨_, List.mem_flatMap.2 ⟨j, hj, .head _⟩, rfl⟩
  · rw [← List.append_assoc]
    refine ((Gv.flat (g := fun j => (authTk H r Y.eff e j).flatMap (·.adds H)) _ fun j hj => ?_).app
      (Gv.tree (.head _) _ _ ?_) (fun _ => id) fun _ => id).fin (fun _ => id) ?_
    · have hj := List.mem_range.1 hj
      cases f : r.file <;> simp only [Passing, f, authTk, reduceCtorEq, if_true, if_false] at p ⊢
      · exact .one fun _ _ => .inl ⟨f, p j hj⟩
      · exact .one fun _ _ => .inr (.inl ⟨f, p j hj⟩)
      · have p := p j hj
        have k := adds_named _ [] (fun s m => ⟨p.2.2.2.1 s m, nofun⟩) p.2.2.2.2
        rw [List.append_nil, p.2.2.1] at k
        exact fun tk _ _ s g => ⟨⟨f, p.2.1, k⟩, .inr (.inr ⟨f, p.1, .head _⟩), g _ (fun _ m => .tail _ (.tail _ m)) (by simp [Take.adds])⟩
      · exact fun tk _ _ s g => ⟨⟨f, p.2 j hj⟩, ⟨f, p.1⟩, g _ (fun _ m => .tail _ (.tail _ m)) (by simp [Take.adds])⟩
    · intro _ m
      obtain ⟨c, m1, rfl⟩ := List.mem_map.1 m
      obtain ⟨j, hj, m2⟩ := List.mem_flatMap.1 m1
      rcases List.mem_cons.1 m2 with rfl | m2
      · exact .tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hj)))
      refine .tail _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, hj, ?_⟩))
      rw [List.mem_singleton.1 m2]
      cases f : r.file <;> simp [authTk, f, Take.adds, sItem, Call.val]
    · simp only [words, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.cons_subset.2 ⟨List.mem_append_right _ (.head _), fun _ m => List.mem_append_left _ ?_⟩
      unfold drCalls at m; split at m <;> rename_i f
      swap; · cases m
      exact List.mem_flatMap.2 ⟨0, List.mem_range.2 c0, by simp [Call.val] at m; simp [authTk, f, m, Take.adds]⟩
  · obtain ⟨v', c⟩ := v j (List.mem_range.1 hj)
    cases b; · exact ⟨⟨v', c⟩, trivial⟩
    obtain ⟨f1, n, c⟩ := c
    obtain ⟨d, m⟩ := cache_ok (S := S) (G := G) (r := r) (dc := dc) hT f1 ((Y.v j).spends.map fun s => (s.2.birth T.P, s.1.mk' H))
      (by simpa) ℓ hl (List.forall_mem_map.2 (ee ▸ c))
    obtain ⟨o3, o4⟩ := child_ok _ (by simpa [held']) m
    exact ⟨⟨v', o4, rfl, fun s m _ => ⟨_, min_le_left _ (ep T.P ℓ), by
      rw [show Inst.e _ = _ from ee]; exact o3.ge' (List.mem_map_of_mem (List.mem_map_of_mem m))⟩⟩, d⟩
theorem regroup_ok {ot src l a outs} (h : ∀ s ∈ src, H .it [top H (words T H r ot s.1), s.2.1] ∈ outs ∧ Lifts T H s.2.1 s.2.2 a)
    (c : ∀ Y ∈ l, ∃ s ∈ src, Y ∈ s.1) : (regroup T H r ot src l a).Ok T H S G dc r outs := by
  refine ⟨List.forall_mem_map.2 fun s m => (h s m).imp_right fun l => .inl (.inr l),
    (Gv.flat (g := fun s => words T H r ot s.1) _ fun s m tk rest W u k => ?_).fin (fun _ => id) fun x m => ?_⟩
  · have t : top H (words T H r ot s.1) ∈ tk := u (.tail _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, m, rfl⟩, rfl⟩))
    generalize words T H r ot s.1 = ws at *
    unfold top at t; split at t
    · exact k tk (fun _ => id) (by simpa)
    · rw [if_neg fun q => by obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 q; simp_all]
      exact Gv.cut _ 0 _ _ _ (by simpa) fun t1 x y => k t1 x fun _ m => y (.tail _ m)
  · obtain ⟨Y, a, b⟩ := mem_words.1 m; obtain ⟨s, u, v⟩ := c Y a
    exact List.mem_flatMap.2 ⟨s, u, mem_words.2 ⟨Y, v, b⟩⟩
theorem Passes.named (hT : T.Ok) {J : Job} {ch : WChain} {b ℓ fee} {c : Bool} (p : Passes T H J ch b ℓ fee)
    (k : J.Ok T H S) (hS : S.Correct) (hG : J.Answered T H G) (s : Sized T ch.pub) (hl : ℓ ≤ ch.length)
    (y : if c then J.r.C ≤ 2 ^ dc else J.Young T H ch.pub ℓ) :
    J.Proved T H S G dc c ch.pub ℓ fee := by
  obtain ⟨r, m, bn⟩ := s.bnd hT
  have f := k.fit.files hT hS hG
  rw [LinkedOwners.Files, Files, Table.parOf, (k.fit.rowOf hT).2, show (J.eff T H).br = J.r.br from k.br] at f
  refine ⟨der_ok hT (by simpa) ((Req.c_pos (hT.par _ k.row) k.req).trans_eq (Job.eff_c (J := J) (H := H)).symm) f (congrArg (ep T.P) (by simp [hl])) fun j hj => ?_, .head _⟩
  obtain ⟨a, b, d⟩ := p.2.2.2.2 j hj
  cases c; · exact ⟨a, b y⟩
  refine ⟨a, ⟨s.1.le, fun i f => (F_len (hT.par r m) (bn i) f).trans_lt (hT.par r m).cap⟩, ?_,
    fun s m f hf _ => d _ (List.of_mem_zip m).1 f hf⟩
  have := a.2.2.1.1
  rw [Cell.aks, List.length_append, List.length_map] at this
  rw [Wit.spends, List.length_zip]
  exact (Nat.min_le_left ..).trans ((List.length_filterMap_le ..).trans ((Nat.le.intro this).trans y))
theorem sweep (hT : T.Ok) (hs : T.Sound) (hS : S.Correct) {Q : Kem} {O : Order} {ch : WChain} {k N cd}
    (hG : ((O.sweep T ch.length k N).job T H Q).Answered T H G)
    (c : Clean H (((O.sweep T ch.length k N).job T H Q).calls T H ch [] ch.length 0)) : SweepSpends T H S G Q dc cd O ch k N := by
  unfold SweepSpends; intro h O' J Y W s len mv a en age
  have f : forms (ch ++ [[]]) = forms ch := by simp [forms_concat]
  have cr : Credited T.P H (WChain.pub (ch ++ [[]])) ((O.A.keys H).full H k N) :=
    ⟨a.2.1.imp fun b m => ⟨by rw [pub_concat]; exact List.mem_append_left _ m.1, m.2⟩,
      by rw [shown, forms_pub, f, ← forms_pub]; exact a.2.2⟩
  have nz : h ≠ 0 := fun e => by obtain rfl := List.length_eq_zero_iff.1 e; obtain ⟨_, m, -⟩ := a.2.1; cases m
  have v := value_le hT (c.mono (List.append_subset.2 ⟨fun _ a => List.mem_append_left _ (List.mem_append_left _ a),
    fun _ a => List.mem_append_right _ (List.mem_append_left _ a)⟩)) W.empty (f ▸ mv) cr.1
  have ok : O'.Ok T H S Q := sweep_ok hT hs nz v a.1 en
  have k' : J.Ok T H S := ok.job hT hs _
  have tk : ch.pub.take h = ch.pub := List.take_of_length_le (by simp [h])
  have hh : h + (T.P.E - T.P.L) ≤ (ep T.P h + 2) * T.P.E := heights (hT.at 0) h
  have L : T.P.L < T.P.E := (hT.at 0).L
  have p := passes hT c W.empty s k' ⟨⟨le_rfl, show h < (ep T.P h + 2) * T.P.E by omega, le_rfl, le_rfl⟩, ⟨rfl, .inr le_rfl⟩,
    List.forall_mem_singleton.2 ⟨cr, tk.symm ▸ a.2.1⟩, .inl rfl⟩
  have i : Y.ins = [(O.A.keys H).full H k N] := List.perm_singleton.1 p.2.2.1
  have n1 : N1 (T.at h) Y.toForm := build_N1 (hT.at h) k'.req
  refine ⟨k'.press hT, ok.d5 hT (Order.few (hT.at h) ok.req (Nat.zero_le _)), k'.fit.files hT hS hG, i, p, ⟨by simpa, ?_⟩,
    p.named hT k' hS hG s le_rfl ?_⟩
  · rw [pub_concat, List.zipIdx_append, List.forall_mem_append]
    refine ⟨s.2, List.forall_mem_singleton.2 ?_⟩
    have : Y.pairs.length + 1 ≤ (T.row h).ν := n1.2.2.1 ▸ n1.2.1.trans_lt (hT.at h).ν
    simpa [leaves] using this
  · cases cd; swap; · exact age
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have s := sub_flat (fun j => (Y.v j).ins) (List.singleton_sublist.2 (show j ∈ List.range Y.eff.c from build_c.symm ▸ hj))
    rw [List.flatMap_singleton, show Y.v j = _ from build_v (List.mem_range.1 hj), ← WForm.ins, i] at s
    rw [tk]
    rcases List.sublist_singleton.1 s with s | s <;> rw [show Cell.ins _ = _ from s]
    · exact Nat.zero_le _
    · exact Nat.sub_le_iff_le_add'.2 age
end PrunedLedger.M
