import Vrf.Hash.Lottery.Proof.Middle
import Vrf.Hash.Lottery.Proof.Local
/-! # Timely inputs become cells, and the cells are drawn first -/
noncomputable section
namespace Vrf.Hash.Lottery.Terms
open Classical Common Function Common.Prog Common.Subgaussian Quantum Vrf.Core
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (M : (T.trees e n).Sim)
def label (b : T.Marks e (n := n)) (x : T.En e (n := n)) : Option (Fin n × T.Cell) :=
  if T.Timely e account b x then some (x.1, x.2.1, x.2.2.value, x.2.2.epoch) else none
theorem label_inj (b x x' c) (h : T.label e account b x = some c) (h' : T.label e account b x' = some c) : x = x' := by
  unfold label at h h'
  split_ifs at h h' with a a'
  obtain ⟨i, p, d⟩ := x; obtain ⟨i', p', d'⟩ := x'
  obtain ⟨a1, l, a2, -⟩ := a; obtain ⟨b1, l', b2, -⟩ := a'
  have k := (Option.some.inj h).trans (Option.some.inj h').symm
  simp only [Prod.mk.injEq] at k a1 a2 b1 b2
  obtain ⟨rfl, rfl, k1, k2⟩ := k
  rw [k2, b2] at a2
  cases d; cases d'; simp_all
/-- The way with cells. -/
def celled := (T.plain e account M).via (fun b => shift (T.label e account b)) fun w => .ask (.inl (.inl w)) .ret
/-- What may have been read: open inputs, and inputs and cells of epochs with a beacon. -/
def Read (l : T.Acts e n) (k : ℕ) : ((X ⊕ M.Z) ⊕ T.En e (n := n)) ⊕ Fin n × T.Cell → Prop
  | .inl (.inl _) => True
  | .inl (.inr x) => System.Opened l x ∨ x.2.2.epoch.val < k
  | .inr c => c.2.2.2.val < k
theorem Read.mono {l l' k z} (h : T.Read e M l k z) (s : l <:+ l') : T.Read e M l' k z := by
  rcases z with (_ | x) | c
  · trivial
  · exact h.imp_left fun ⟨u, a, b⟩ => ⟨u, a.trans s, b⟩
  · exact h
theorem only_tab {b : T.Marks e (n := n)} {l} {x : T.En e (n := n)} (h : System.Opened l x ∨ x.2.2.epoch.val < b.length) :
    Only (T.Read e M l b.length) ((T.celled e account M).tab b x) := by
  show Only _ (shift _ _ >>= _)
  refine Only.bind ?_ fun _ => trivial
  simp only [shift, label]; split_ifs with c
  · obtain ⟨-, l', c, -⟩ := c
    exact ⟨(List.getElem?_eq_some_iff.1 c).1, fun _ => trivial⟩
  · exact ⟨h, fun _ => trivial⟩
theorem only_reads {α} (b l) (p : (T.trees e n).Reads M.V α) : Only (T.Read e M l b.length) ((T.celled e account M).reads b l p) :=
  (Only.all p).via fun z _ => by
    rcases z with w | x
    · exact ⟨trivial, fun _ => trivial⟩
    · dsimp only; split_ifs with c
      exacts [(T.only_tab e account M (.inl c)).map _, trivial]
theorem cand_celled (b i t) : (T.celled e account M).cand b i t =
    T.candidate (fun x => (T.celled e account M).tab b (i, x)) (account i) (known (b.map Prod.fst)) t :=
  T.sim_candidate (Sim.via _) (fun _ => rfl) ..
theorem only_cand {b : T.Marks e (n := n)} (l i) {t : Fin T.slots} (h : T.Due (b.map Prod.fst) t) :
    Only (T.Read e M l b.length) ((T.celled e account M).cand b i t) := by
  rw [cand_celled]
  refine T.only_candidate _ _ _ fun v s hs => T.only_tab e account M (.inr ?_)
  have : s.slot / T.epoch ≤ t / T.epoch := Nat.div_le_div_right hs
  simp only [Due, List.length_map] at h
  exact (Nat.mod_le ..).trans_lt (by omega)
theorem plain_celled (A : T.Player n X) :
    lazy (both (T.sides e M) fun _ => unif Node) ((T.plain e account M).whole account A) (fun _ => none) =
    lazy (both (both (T.sides e M) fun _ => unif Node) fun _ => unif Node) ((T.celled e account M).whole account A) fun _ => none := by
  let J (s : T.St e M) (t : Tab (Two (Two (T.U e M) fun _ : T.En e (n := n) => Node) fun _ : Fin n × T.Cell => Node)) :=
    ∀ z, t z ≠ none → T.Read e M s.2.1 s.2.2.length z
  have hv (b w) : ((T.plain e account M).side w).via (shift (T.label e account b)) = .ask (.inl (.inl w)) .ret := rfl
  have v0 : (fun _ => none) = view (U := T.U e M) (Y := Node) (T.label e account []) fun _ => none :=
    funext fun | .inl _ => rfl | .inr x => by rw [view_inr]; cases T.label e account [] x <;> rfl
  unfold Way.whole
  rw [lazy_seq, lazy_seq, v0, ← lawWith_shift _ _ (T.label_inj e account []), PMF.bind_map, Way.reads_via _ hv]
  refine bind_congr_support _ fun y hy => ?_
  rw [comp_apply, lazy_map', lazy_map', celled, ← funext₂ ((T.plain e account M).host_via account hv)]
  refine congrArg _ (lazy_shift _ _ (fun s : T.St e M => T.label e account s.2.2) (fun s => T.label_inj e account s.2.2) _ J
    (fun x s t hs r hr => ?_) _ (y.1.2, [], []) _ fun z hz => ((T.only_reads e account M [] [] _).held hy z hz).resolve_left (· rfl))
  rw [(T.plain e account M).host_via account hv, ← celled] at hr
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
end Vrf.Hash.Lottery.Terms
