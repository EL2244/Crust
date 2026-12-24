import Ledger.WordPrefixes
import Ledger.FormActions
/-! Node rules for a form whose inputs are credited -/
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {ch : WChain}

theorem theft_bound_form (hP : P.Ok) (hH : Inj H) (ch : WChain) (runs os) : TheftBound P H S ch runs os := by
  unfold TheftBound
  intro fo held ⟨W, ws, ok, ow⟩ _ hin
  refine ⟨W.theft_bound_sum hP hH fo held fun x hx N n => ?_, fun x hx nf => ?_⟩
  · by_cases c : fo x = true
    · rw [c]; simp only [held, Bool.not_true, decide_eq_false_iff_not, List.mem_map, Full.tri_inj hH]
      rintro ⟨o, ho, rfl⟩
      obtain ⟨j, hj, n⟩ := mem_Yins.1 n
      obtain ⟨R, hR, _, e, _⟩ := approval_owner_ok hP hH _ x.2 runs o.2.1 o.2.2 o.1 0 0 j (W.1.ring hx) (ws x hx) ok
        ((ow o ho).2 x hx) hj (.inl ⟨(ow o ho).1, _, n, .inl rfl⟩)
      simp only [fo, decide_eq_true_eq] at c
      exact c R hR (by rw [e])
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 (hin x hx c N n)
      simp only [c, held, Bool.not_false, decide_eq_true_eq]
      exact List.mem_map.2 ⟨o, ho, by rw [← e]⟩
  · simp only [fo, decide_eq_true_eq, not_forall, not_not] at nf
    obtain ⟨R, hR, e⟩ := nf
    exact ⟨R, hR, approval_truth_ok hP hH _ x.2 R (W.1.ring hx) ⟨ok R hR, e⟩⟩

theorem PairsOk.perm {Y : WForm} (h : PairsOk H Y) : Y.pairs.Perm
    ((Y.ins.map fun N => (N.nf H Y.e, N.nf H (Y.e + 1))) ++ (Y.outs H).map fun t => (t.cm H, t.ψ)) := by
  rw [h, WForm.ins, WForm.outs, List.map_flatMap, List.map_flatMap]
  refine .trans (List.Perm.flatMap_left _ fun j _ => ?_) (List.flatMap_append_perm ..).symm
  unfold Cell.ins Cell.outs
  induction (Y.v j).acts with
  | nil => simp
  | cons a l ih =>
    cases a with
    | spend => exact ih.cons _
    | out => exact (ih.cons _).trans List.perm_middle.symm
theorem Ring.n3 (hP : P.Ok) (hH : Inj H) {an Y} (r : Ring P H an Y) (a : (Y.ins.map (·.mk' H)).Nodup)
    (b : ((Y.outs H).map (·.ψ)).Nodup) : N3 Y.toForm := by
  have po : PairsOk H Y := r.pairs hP
  refine List.nodup_append.2 ⟨?_, by simp, fun w m u hu e => ?_⟩
  · rw [Form.shows, (po.perm.flatMap_right _).nodup_iff, List.flatMap_append, List.flatMap_map,
      List.flatMap_map, List.nodup_append]
    refine ⟨List.pairwise_flatMap.2 ⟨fun N _ => by simp [Full.nf_inj hH], (List.pairwise_map.1 a).imp
        fun n => by simp [Full.nf_inj hH, n]⟩, List.pairwise_flatMap.2 ⟨fun t m => by simp [cm_ne_out hH m],
        (List.pairwise_map.1 b).imp_of_mem fun {t u} m m' n => ?_⟩, fun x hx y hy => ?_⟩
    · have : t ≠ u := fun e => n (e ▸ rfl)
      simp [Tri.cm_inj hH, this, n, cm_ne_out hH m', (cm_ne_out hH m).symm]
    · obtain ⟨N, _, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨t, m, hy⟩ := List.mem_flatMap.1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact nf_ne_cm hH | exact nf_ne_out hH m
  · rw [List.mem_singleton.1 hu, (r.last hP).2.2.2] at e
    rcases po.shows.1 m with ⟨N, _, rfl | rfl⟩ | ⟨t, n, rfl | rfl⟩
    · exact nf_ne_cm hH e
    · exact nf_ne_cm hH e
    · obtain ⟨x, e1⟩ := outs_pad n
      obtain ⟨y, e2⟩ := r.change_psi hP
      rw [(Tri.cm_inj hH).1 e, e2, hH.eq] at e1; simp at e1
    · exact cm_ne_out hH n e.symm
theorem forms_snoc {α} (c : List (List α)) (b Y) :
    forms (c ++ [b ++ [Y]]) = forms (c ++ [b]) ++ [(c.length, Y)] := by simp [forms_concat]
theorem filed_mem (a : Shown) : a.filed.2 ∈ [a.tg.1, a.tg.2] := by unfold Shown.filed; split <;> simp
theorem n4_snoc {c : Chain} {b Y} (n : N4 P (c ++ [b])) (n3 : N3 Y)
    (m : ∀ x ∈ forms (c ++ [b]), ¬ Meets x.2 Y) : N4 P (c ++ [b ++ [Y]]) := by
  have k : ∀ a b : Shown, a.filed.2 ∉ [b.tg.1, b.tg.2] →
      a.filed ≠ (b.e, b.tg.1) ∧ a.filed ≠ (b.e + 1, b.tg.2) :=
    fun a b h => ⟨fun e => h (by simp [e]), fun e => h (by simp [e])⟩
  rw [N4, shown, forms_snoc, List.flatMap_append, List.pairwise_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨n, List.pairwise_map.2 ((List.pairwise_flatMap.1 (List.nodup_append.1 n3).1).2.imp
    fun h => k _ _ fun e => h _ (filed_mem ⟨_, _, _⟩) _ e rfl), fun a ha b' hb => k _ _ fun e => ?_⟩
  obtain ⟨x, hx, p, hp, rfl⟩ := mem_shown.1 ha
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hb
  exact m x hx ⟨_, List.mem_flatMap.2 ⟨p, hp, filed_mem ⟨_, _, _⟩⟩, List.mem_flatMap.2 ⟨p', hp', e⟩⟩
theorem take_pub {b ℓ} (h : ℓ ≤ ch.length) : (WChain.pub (ch ++ [b])).take ℓ = ch.pub.take ℓ := by
  rw [pub_concat, List.take_append_of_le_length (by simpa)]
theorem Wd.n34 (hP : P.Ok) (hH : Inj H) {b} (W : Wd P H (ch ++ [b])) {ℓ Y} (hl : ℓ ≤ ch.length)
    (r : Ring P H (anchor P H (ch.pub.take ℓ)) Y) (a : Y.ins.Nodup) (p : ((Y.outs H).map (·.ψ)).Nodup)
    (c : ∀ N ∈ Y.ins, Credited P H (WChain.pub (ch ++ [b])) N) (u : Unused (WChain.pub (ch ++ [b])) Y.eff.id) :
    N3 Y.toForm ∧ N4 P (ch.pub ++ [b.map (·.toForm) ++ [Y.toForm]]) := by
  have n3 := r.n3 hP hH (a.map_on fun N m N' m' e => W.mk_inj hP hH ((W.credited_iff hP hH).1 (c N m)).1
    ((W.credited_iff hP hH).1 (c N' m')).1 e) p
  refine ⟨n3, n4_snoc (pub_concat ch b ▸ W.1.1.2.2.2) n3 ?_⟩
  rw [← pub_concat]
  exact public_no_meet hP hH _ ℓ Y W ⟨by simp; omega, by rwa [take_pub hl]⟩ c u
/-- an empty block may be appended while the chain fits (any hash); Wd.snoc then adds one form -/
theorem Wd.empty (W : Wd P H ch) (h : ch.length + 1 < 2 ^ P.d') : Wd P H (ch ++ [[]]) := by
  have f : forms (ch ++ [[]]) = forms ch := by simp [forms_concat]
  have f' : forms (WChain.pub (ch ++ [[]])) = forms ch.pub := by rw [forms_pub, f, forms_pub]
  refine ⟨⟨⟨by simpa, fun b hb => ?_, f' ▸ W.1.1.2.2.1, by rw [N4, shown, f']; exact W.1.1.2.2.2⟩,
    fun x hx => ?_⟩, by rw [N6, f']; exact W.2⟩
  · rw [pub_concat, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact W.1.1.2.1 b hb
    · simp [leaves]
  · rw [f] at hx
    rw [take_pub ((W.1.1.2.2.1 _ (mem_pub hx)).2.1.1.trans (forms_lt hx).le)]; exact W.1.2 x hx
theorem Wd.snoc {b Y} (W : Wd P H (ch ++ [b])) (p : Passes P H S ch.pub (b.map (·.toForm)) Y)
    (l : (leaves (b.map (·.toForm) ++ [Y.toForm])).length ≤ P.ν)
    (u : Unused (WChain.pub (ch ++ [b])) Y.eff.id) : Wd P H (ch ++ [b ++ [Y]]) := by
  have e : WChain.pub (ch ++ [b ++ [Y]]) = ch.pub ++ [b.map (·.toForm) ++ [Y.toForm]] := by
    simp [pub_concat]
  have f : forms (WChain.pub (ch ++ [b ++ [Y]])) =
      forms (WChain.pub (ch ++ [b])) ++ [(ch.pub.length, Y.toForm)] := by rw [e, forms_snoc, pub_concat]
  refine ⟨⟨⟨by simpa using W.1.1.1, fun c hc => ?_, fun x hx => ?_, e ▸ p.2.2.2.1⟩, fun x hx => ?_⟩, ?_⟩
  · rw [e, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact W.1.1.2.1 c (by rw [pub_concat]; exact List.mem_append_left _ hc)
    · exact l
  · rw [f, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact W.1.1.2.2.1 x hx
    · exact ⟨p.1, p.2.1, p.2.2.1⟩
  · rw [forms_snoc, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have a := (W.1.1.2.2.1 _ (mem_pub hx)).2.1.1
      have b := forms_lt hx
      have : x.2.ℓ ≤ ch.length := by simp at a b; omega
      have v := W.1.2 x hx
      rw [take_pub this] at v ⊢; exact v
    · rw [take_pub (by simpa using p.2.1.1)]; exact p.2.2.2.2.1
  · rw [N6, f, List.pairwise_append]
    refine ⟨W.2, by simp, fun x hx y hy n => ?_⟩
    rw [List.mem_singleton.1 hy]
    exact u.elim (fun z => z ▸ n) fun u => u x hx
end PrunedLedger
