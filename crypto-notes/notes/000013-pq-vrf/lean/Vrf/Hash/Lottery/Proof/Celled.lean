import Vrf.Hash.Lottery.Proof.Seize
/-! # Corruption: from the ideal chain trees to cells -/
noncomputable section
namespace Vrf.Hash.Lottery.Terms
open Classical Common Function Common.Prog Common.Subgaussian Quantum Vrf.Core
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node)
abbrev chains (n : ℕ) := (Secrecy.chainLayout e T.shape n true).sim
theorem under_same {α} (l) (p : (T.trees e n).Reads (T.tamed e n).V α) : (T.tamed e n).under l p = (T.chains e n).under l p := by
  refine congrArg (Prog.via · p) (funext fun z => ?_)
  rcases z with (x | z) | x
  · rfl
  · rfl
  · by_cases c : System.Opened (S := T.trees e n) l x
    · exact (if_pos c).trans (if_pos c).symm
    · exact (if_neg c).trans (if_neg c).symm
theorem under_tamed {α} (b l) (p : (T.trees e n).Reads (T.tamed e n).V α) :
    ((T.chains e n).under l p).via (T.renamed e (T.tamed e n)) = (T.plain e account (T.tamed e n)).reads b l p :=
  (congrArg (Prog.via _) (T.under_same e l p)).symm.trans (T.under_moved e account (T.tamed e n) b l p)
theorem raid_plain (A : T.Raider n X) : (rom X).law (((T.chains e n).game fun _ => unif Node).run ((T.raidLayer e account).run A) ()) =
    lazy (both (T.sides e (T.tamed e n)) fun _ => unif Node) ((T.plain e account (T.tamed e n)).raid account A) fun _ => none := by
  let M := T.tamed e n
  refine (Env.law_random ..).trans ((Common.moved _ _ _ _ _ _ _ _ _ _).trans ?_)
  refine Eq.trans (congrArg _ (funext fun c => by cases c <;> rfl)) ((Textbook.lazy_rename _
    (both (T.sides e M) fun _ => unif Node) (T.move e M) (T.retype e M) ?_ ?_ _).symm.trans (congrArg (lazy _ · _) ?_))
  · rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [move]
  · rintro (_ | _ | _) <;> exact PMF.map_id _
  refine (via_bind ..).trans ((congrArg (· >>= _) ((via_map ..).trans (congrArg _ (T.under_tamed e account [] [] _)))).trans
    ((bind_map_left ..).trans (congrArg _ (funext fun y => ?_))))
  refine (via_bind ..).trans ((congrArg (· >>= _) (via_serve ..)).trans ?_)
  rw [raid_run]
  refine (seize_twice ..).trans (Eq.symm ?_)
  refine seize_inv (fun s : T.St e M => (s.2.2.map Prod.fst, s.1, s.2.1)) (fun _ _ => True)
    (fun x s _ _ _ => ⟨?_, leaves_all (fun _ => trivial) _⟩) (fun i s _ _ => by exact ⟨rfl, leaves_all (fun _ => trivial) _⟩)
    _ (y.2, [], []) [] trivial
  have cand (i) (t : ℕ) := T.sim_candidate
    (Sim.served (fun x u => (((T.chains e n).game fun _ => unif Node).host x u).via (T.renamed e M)) (s.1, s.2.1))
    (out := fun x => .ask (.inr (.output (i, x))) fun y => .ret (y.getD fun _ => 0)) (out' := fun x => .ask (.inr (i, x)) .ret)
    (fun x => rfl) (account i) (known (s.2.2.map Prod.fst)) t
  simp only [Sim.served] at cand
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · simp only [Way.host, relay, System.Sim.game, M, ← T.under_tamed e account, Functor.map_map]
    erw [Common.serve_map, serve_call, via_map]; simp only [Functor.map_map]; rfl
  · simp only [Way.host, relay, map_pure, List.map_append]; rfl
  · simp only [Way.host, relay]; split_ifs
    · erw [Common.serve_map, cand]; simp only [Functor.map_map]; rfl
    · rfl
  · simp only [Way.host, relay]; split_ifs
    · erw [serve_seq, cand]; simp only [bind_map_left, _root_.map_bind]
      refine congrArg _ (funext fun c => ?_)
      cases c with
      | none => rfl
      | some c => dsimp only; split_ifs <;> rfl
    · rfl
variable (M : (T.trees e n).Sim)
abbrev Tabs := Tab (Two (Two (T.U e M) fun _ : T.En e (n := n) => Node) fun _ : Fin n × T.Cell => Node)
def Kept (s : T.St e M) (t : T.Tabs e M) : Prop := ∀ z, t z ≠ none → T.Read e M s.2.1 s.2.2.length z
theorem celled_step (x s t) (hs : T.Kept e M s t) (r)
    (hr : r ∈ (lawWith (ro (both (both (T.sides e M) fun _ => unif Node) fun _ => unif Node))
    ((T.celled e account M).host account x s) t).support) :
    T.Kept e M r.1.2 r.2 ∧ view (T.label e account r.1.2.2.2) r.2 = view (T.label e account s.2.2) r.2 := by
  let J := T.Kept e M
  have stay {α} {p} {f : α → _} (hp : Only (T.Read e M s.2.1 s.2.2.length) p) (hf : ∀ a, (f a).2.2 = s.2) {t r} (ht : J s t)
      (hr : r ∈ (lawWith (ro (both (both (T.sides e M) fun _ => unif Node) fun _ => unif Node)) (f <$> p) t).support) :
      J (Prod.snd (α := Two (fun _ => Node) (T.Reply n) x) r.1) r.2 ∧
        view (T.label e account r.1.2.2.2) r.2 = view (T.label e account s.2.2) r.2 := by
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨fun z hz => by rw [hf]; exact (hp.held hu z hz).elim (ht z) id, by rw [hf]⟩
  have rest {a t r} (ht : J s t) (hr) := stay (p := pure ()) (f := fun _ => (a, s)) (r := r) trivial (fun _ => rfl) ht hr
  rcases x with x | b | ⟨i, u⟩ | ⟨i, u, q⟩
  · exact stay (T.only_reads e account M ..) (fun _ => rfl) hs hr
  · cases mem_lawWith_pure.1 hr
    refine ⟨fun z hz => ?_, funext fun | .inl _ => rfl | .inr x => ?_⟩
    · have := hs z hz
      rcases z with (_ | x) | c
      exacts [trivial, this.imp_right fun h => h.trans_le (by simp), lt_of_lt_of_le this (by simp)]
    · rw [view_inr, view_inr]
      by_cases k : x.2.2.epoch.val = s.2.2.length
      · have : ¬ T.Timely e account s.2.2 x := fun ⟨_, _, c, _⟩ => by simp [k] at c
        rw [label, label, if_neg this]
        split_ifs with c
        · obtain ⟨-, l, c1, c2⟩ := c
          rw [k, List.getElem?_concat_length] at c1
          cases (Prod.mk.inj (Option.some.inj c1)).2
          exact (not_not.1 fun h => k.not_lt (hs (.inr (x.1, x.2.1, x.2.2.value, x.2.2.epoch)) h)).trans
            (not_not.1 fun h => (hs (.inl (.inr x)) h).elim c2 k.not_lt).symm
        · rfl
      · have : (s.2.2 ++ [(b, s.2.1)])[x.2.2.epoch.val]? = s.2.2[x.2.2.epoch.val]? := by
          rcases lt_or_gt_of_ne k with k | k
          · exact List.getElem?_append_left k
          · rw [List.getElem?_eq_none k.le, List.getElem?_eq_none (by simpa using k)]
        rw [show T.label e account (s.2.2 ++ [(b, s.2.1)]) x = T.label e account s.2.2 x from
          if_congr (by unfold Timely; rw [this]) rfl rfl]
  · simp only [Way.host] at hr; split_ifs at hr with d
    exacts [stay (T.only_cand e account M _ i d) (fun _ => rfl) hs hr, rest hs hr]
  · simp only [Way.host] at hr; split_ifs at hr with d
    swap; · exact rest hs hr
    obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
    have j : J s c.2 := fun z hz => ((T.only_cand e account M _ i d).held hc z hz).elim (hs z) id
    obtain ⟨_ | c, t'⟩ := c
    · exact rest j hr
    · dsimp only at hr; split_ifs at hr
      swap; · exact rest j hr
      obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
      exact ⟨fun z hz => ((T.only_reads e account M ..).held hu z hz).elim (fun h => (j z h).mono T e M (List.suffix_cons ..)) id, rfl⟩
theorem raid_celled (A : T.Raider n X) :
    lazy (both (T.sides e M) fun _ => unif Node) ((T.plain e account M).raid account A) (fun _ => none) =
    lazy (both (both (T.sides e M) fun _ => unif Node) fun _ => unif Node) ((T.celled e account M).raid account A) fun _ => none := by
  have hv (b w) : ((T.plain e account M).side w).via (shift (T.label e account b)) = .ask (.inl (.inl w)) .ret := rfl
  have v0 : (fun _ => none) = view (U := T.U e M) (Y := Node) (T.label e account []) fun _ => none :=
    funext fun | .inl _ => rfl | .inr x => by rw [view_inr]; cases T.label e account [] x <;> rfl
  unfold Way.raid
  rw [lazy_seq, lazy_seq, v0, ← lawWith_shift _ _ (T.label_inj e account []), PMF.bind_map, Way.reads_via _ hv]
  refine bind_congr_support _ fun y hy => ?_
  rw [comp_apply, lazy_map', lazy_map', celled, ← funext₂ ((T.plain e account M).seize_via account hv)]
  refine congrArg _ (lazy_shift _ _ (fun s : T.St e M × List (Fin n) => T.label e account s.1.2.2)
    (fun s => T.label_inj e account s.1.2.2) _
    (fun s => T.Kept e M s.1) (fun x s t hs r hr => ?_) _ ((y.1.2, [], []), []) _
    fun z hz => ((T.only_reads e account M [] [] _).held hy z hz).resolve_left (· rfl))
  rw [(T.plain e account M).seize_via account hv, ← celled] at hr
  rcases x with x | y | i <;> simp only [seize] at hr
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
    exact T.celled_step e account M _ _ _ hs _ hu
  · split_ifs at hr
    · cases mem_lawWith_pure.1 hr; exact ⟨hs, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
      exact T.celled_step e account M _ _ _ hs _ hu
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
    exact ⟨fun z hz => ((T.only_reads e account M ..).held hw z hz).elim (fun h => (hs z h).mono T e M (List.suffix_cons ..)) id, rfl⟩
end Vrf.Hash.Lottery.Terms
