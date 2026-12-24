import Proofs.AcceptedChain
import Proofs.Names
import Proofs.Lists
/-! The validator gives Accepted. -/
namespace PrimeDesign
variable {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop} {acc : W → W → Str → Bool}
theorem stamp_ok {s : Hi.St} {ht : Nat} {cov : List Body} {t : StampPart} {r} (h1 : Ok E C (stamp c Hi acc s ht cov t) r) :
    r.2.2 = sorted (cov.flatMap (·.words)) ∧ Ok E C (name c .tg r.2.2) r.2.1 ∧ ∃ e ws, (e, r.1.1) ∈ Hi.seen s ∧ c.ep ht ≤ e + 1 ∧
      Ok E C (name c .wd ws) r.1.2 ∧ ∀ b ∈ cov, ∃ w ∈ ws, Ok E C (b.word c e) w := by
  simp only [stamp, ok_bind, ok_get, ok_need, ok_pure, ok_mapM] at h1
  obtain ⟨e, he, n, hn, l, hl, A, hA, _, h2, rfl⟩ := h1
  have h3 := List.find?_some he
  refine ⟨rfl, hn, e.1, _, ?_, (of_decide_eq_true h2.1).1, hA, fun b hb => ?_⟩
  · have : e.2 = t.anchor := by simpa using h3
    rw [← this]; exact List.mem_of_find?_eq_some he
  · obtain ⟨w, hw, h4, _⟩ := hl.left b hb; exact ⟨w, mem_sorted.mpr hw, h4⟩
theorem tx_on {t : Tx} {id : W} (h1 : Ok E C t.ok id) {s} (hs : t.stamp = some s) : t.body.eff.on = true := by
  simp only [Tx.ok, ok_bind, ok_need] at h1
  obtain ⟨_, h2, _⟩ := h1
  cases ho : t.body.eff.on
  · simp [ho, hs] at h2
  · rfl
theorem filed_snoc {B : List Blk} {b : Blk} {t : Nat} {x : W} : Filed (B ++ [b]) t x ↔ Filed B t x ∨ (t = B.length ∧ x ∈ b.words) := by
  unfold Filed
  rcases Nat.lt_trichotomy t B.length with h | h | h
  · rw [List.getElem?_append_left h]; exact ⟨.inl, fun g => g.elim id fun g => by omega⟩
  · subst h; simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; simp; omega
/-- The part of Accepted that reads no input. -/
def Lite (c : Cfg) (E : Env) (C : Ev → Prop) (v : View Hi) (B : List Blk) : Prop :=
  Run c Hi E C B v.st ∧ B.length = v.ch.len ∧ ∀ t x, Filed B t x ↔ ∃ b ∈ v.ch.bodies, b.1 = t ∧ x ∈ b.2.words
theorem block_two {v v' : View Hi} {B : List Blk} {s : Str} (h1 : Ok E C (block c Hi acc v s) v') :
    ∃ b, v'.arch = v.arch ++ [b] ∧ (Lite c E C v B → Lite c E C v' (B ++ [b])) ∧ (Accepted c Hi E C v B → Accepted c Hi E C v' (B ++ [b])) := by
  simp only [block, ok_bind, ok_get, ok_need, ok_pure, ok_mapM] at h1
  obtain ⟨txs, _, ids, hids, _, ⟨_, hht, _, hperm, hnd, hwin, hin, hep, _, hex⟩, r, hr, st, hst, rfl⟩ := h1
  -- every bundle of the block is covered, and only those
  have cover : ∀ t ∈ txs, t.body.eff.on = true → ∃ y ∈ r, ∃ cov tr, t.body ∈ cov ∧ Ok E C (stamp c Hi acc v.st v.ch.len cov tr) y := by
    intro t ht ho
    cases hs : t.stamp with
    | some tr =>
      obtain ⟨y, hy, h2, _⟩ := hr.left (t.body, tr) (List.mem_filterMap.mpr ⟨t, ht, by simp [hs]⟩)
      exact ⟨y, hy, _, _, List.mem_cons_self, h2⟩
    | none =>
      obtain ⟨id, _, _, _, hz⟩ := hids.left t ht
      have hb : (id, t) ∈ (ids.zip txs).filter fun x => x.2.body.eff.on ∧ x.2.stamp.isNone := List.mem_filter.mpr ⟨hz, by simp [ho, hs]⟩
      obtain ⟨x, hx, hx'⟩ := List.mem_flatMap.mp (hperm.symm.subset (List.mem_map.mpr ⟨_, hb, rfl⟩))
      obtain ⟨y, hy, h2, _⟩ := hr.left x hx
      exact ⟨y, hy, _, _, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(id, t), List.mem_filter.mpr ⟨hb, by simpa using hx'⟩, rfl⟩), h2⟩
  have only : ∀ y ∈ r, ∃ cov tr, cov ≠ [] ∧ Ok E C (stamp c Hi acc v.st v.ch.len cov tr) y ∧ ∀ b ∈ cov, ∃ t ∈ txs, t.body.eff.on = true ∧ t.body = b := by
    intro y hy
    obtain ⟨x, hx, h2, _⟩ := hr.right y hy
    refine ⟨_, _, List.cons_ne_nil _ _, h2, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨t, ht, h3⟩ := List.mem_filterMap.mp hx
      obtain ⟨tr, h4, rfl⟩ := Option.map_eq_some_iff.mp h3
      obtain ⟨id, _, h5, _⟩ := hids.left t ht
      exact ⟨t, ht, tx_on h5 h4, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      have h3 := List.mem_filter.mp (List.mem_filter.mp hz).1
      exact ⟨z.2, (List.of_mem_zip h3.1).2, by have := h3.2; simp at this; exact this.1, rfl⟩
  have bod : Chain.bodies ⟨v.ch.len + 1, v.ch.all ++ txs.map fun t => (v.ch.len, t.body)⟩ =
      v.ch.bodies ++ (txs.filter (·.body.eff.on)).map fun t => (v.ch.len, t.body) := by
    simp only [Chain.bodies, List.filter_append, List.filter_map]; rfl
  refine ⟨r.map (·.2), rfl, (and_iff_left_of_imp fun lt A => ?_).mpr fun ⟨a1, hlen, a3⟩ =>
    ⟨.snoc a1 (by omega) (fun x hx => ?_) (hlen ▸ hst), by simp; omega, fun t x => ?_⟩⟩
  rotate_left
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨cov, tr, h2, h3, _⟩ := only y hy
    obtain ⟨h4, h5, _⟩ := stamp_ok h3
    refine ⟨h5, fun e => ?_, (name_op h5).2.2.1.imp fun h => BitVec.le_of_lt h⟩
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h2
    have : b.chg ∈ y.2.2 := h4 ▸ mem_sorted.mpr (by simp [Body.words])
    rw [e] at this; cases this
  · rw [filed_snoc, bod, a3]
    constructor
    · rintro (⟨b, hb, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨b, List.mem_append_left _ hb, h2⟩
      · obtain ⟨z, hz, h2⟩ := List.mem_flatMap.mp h2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        obtain ⟨cov, tr, _, h3, h4⟩ := only y hy
        rw [(stamp_ok h3).1, mem_sorted] at h2
        obtain ⟨b, hb, h2⟩ := List.mem_flatMap.mp h2
        obtain ⟨t, ht, ho, rfl⟩ := h4 b hb
        exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, ho⟩, rfl⟩), hlen.symm, h2⟩
    · rintro ⟨b, hb, rfl, h2⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact .inl ⟨b, hb, rfl, h2⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        obtain ⟨y, hy, cov, tr, h3, h4⟩ := cover t (List.mem_filter.mp ht).1 (List.mem_filter.mp ht).2
        exact .inr ⟨hlen.symm, List.mem_flatMap.mpr ⟨y.2, List.mem_map.mpr ⟨y, hy, rfl⟩,
          (stamp_ok h4).1 ▸ mem_sorted.mpr (List.mem_flatMap.mpr ⟨_, h3, h2⟩)⟩⟩
  have hlen := A.len.1
  replace lt := lt ⟨A.run, hlen, A.filed⟩
  have old : ∀ b ∈ v.ch.bodies, b.1 < B.length := fun b hb => hlen ▸ A.ht.2 b (List.mem_filter.mp hb).1
  have hnd' := List.pairwise_flatMap.mp hnd
  refine ⟨lt.1, by simp; omega, ⟨?_, fun b hb => ?_⟩, lt.2.2, ⟨?_, fun b hb => ?_⟩, fun b hb => ?_, hin, fun b hb => ?_, fun b hb => ?_⟩
  · refine List.pairwise_append.mpr ⟨A.ht.1, List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => Nat.le_refl _), fun a ha b hb => ?_⟩
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb; exact Nat.le_of_lt (A.ht.2 a ha)
  · rcases List.mem_append.mp hb with hb | hb
    · exact Nat.lt_succ_of_lt (A.ht.2 b hb)
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb; exact Nat.lt_succ_self _
  · rw [bod]
    refine List.pairwise_append.mpr ⟨A.window.1, List.pairwise_map.mpr (hnd'.2.imp fun h _ w hw hw' => h w hw w hw' rfl), fun a ha b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    exact fun h w hw hw' => hwin a ha h w hw (List.mem_flatMap.mpr ⟨t, ht, hw'⟩)
  · rw [bod] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact A.window.2 b hb
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb; exact hnd'.1 t ht
  · rcases List.mem_append.mp hb with hb | hb
    · exact A.txok b hb
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      obtain ⟨id, _, h2, _⟩ := hids.left t ht; exact ⟨t, id, rfl, h2⟩
  · rw [bod] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨a, Y, s, e, ws, w, h2, h3, h4⟩ := A.cov b hb
      exact ⟨a, Y, s, e, ws, w, List.mem_append_left _ h2, by rwa [List.take_append_of_le_length (Nat.le_of_lt (old b hb))], h4⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      obtain ⟨y, hy, cov, tr, h3, h4⟩ := cover t (List.mem_filter.mp ht).1 (List.mem_filter.mp ht).2
      obtain ⟨_, _, e, ws, h5, h6, h7, h8⟩ := stamp_ok h4
      obtain ⟨w, hw, h9⟩ := h8 _ h3
      exact ⟨y.1.1, y.1.2, v.st, e, ws, w, List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩),
        by rw [← hlen, List.take_left]; exact A.run, h5, h6, h7, hw, h9⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact A.dated b hb
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb; exact ⟨hep, hex t ht⟩
theorem block_ok {v v' : View Hi} {B : List Blk} {s : Str} (A : Accepted c Hi E C v B) (h1 : Ok E C (block c Hi acc v s) v') :
    ∃ b, Accepted c Hi E C v' (B ++ [b]) ∧ v'.arch = v.arch ++ [b] := let ⟨b, e, _, k⟩ := block_two h1; ⟨b, k A, e⟩
theorem blocks_ok : ∀ {bs : List Str} {v v' : View Hi}, Accepted c Hi E C v v.arch → Ok E C (bs.foldlM (block c Hi acc) v) v' → Accepted c Hi E C v' v'.arch
  | [], _, _, A, h1 => ok_foldlM_nil.mp h1 ▸ A
  | _ :: _, _, _, A, h1 => let ⟨_, h2, h3⟩ := ok_foldlM_cons.mp h1; let ⟨_, A', e⟩ := block_ok A h2; blocks_ok (e ▸ A') h3
/-- The blocks that history took are the view's archive. -/
theorem arch_ok {bs : List Str} {v : View Hi} (h1 : Ok E C (validate c Hi acc bs) v) : Accepted c Hi E C v v.arch := by
  simp only [validate, ok_bind] at h1
  obtain ⟨s, hs, h1⟩ := h1
  exact blocks_ok ⟨.nil hs, by simp, by simp, by simp [Filed, Chain.bodies], by simp [Chain.bodies], by simp, by simp, by simp [Chain.bodies], by simp⟩ h1
theorem node_ok (c : Cfg) (Hi : Hist) : NodeOK c Hi := fun _ _ _ _ _ h1 => ⟨_, arch_ok h1⟩
end PrimeDesign
