import Ledger.MadeNotes
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {ch : WChain}

theorem Base.words (B : Base P H ch) {x} (hx : x ∈ forms ch) {w} (m : w ∈ x.2.shows ++ [x.2.cms]) :
    (∃ N ∈ x.2.ins, ∃ f, w = N.nf H f) ∨ (∃ t ∈ x.2.makes H, w = t.cm H) ∨ ∃ t ∈ x.2.outs H, w = t.ψ := by
  rcases List.mem_append.1 m with m | m
  · rcases (B.pairs x hx).shows.1 m with ⟨N, n, e | e⟩ | ⟨t, n, e | e⟩
    · exact .inl ⟨N, n, _, e⟩
    · exact .inl ⟨N, n, _, e⟩
    · exact .inr (.inl ⟨t, outs_makes n, e⟩)
    · exact .inr (.inr ⟨t, n, e⟩)
  · exact .inr (.inl ⟨_, by simp [WForm.makes], (List.mem_singleton.1 m).trans (B.cms x hx)⟩)
theorem public_covers (hP : P.Ok) (hH : Inj H) (ch : WChain) (Ns) : PublicCovers P H ch Ns := fun W => by
  refine ⟨W.covers hP hH Ns, ?_, W.apart hP hH⟩
  have B := W.1.base hP hH
  have k := W.mk_nodup hP hH
  rw [spent, List.map_flatMap, List.Nodup, List.pairwise_flatMap] at k
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun y hy => (W.1.1.2.2.1 y hy).2.2, ?_⟩
  rw [forms_pub, List.pairwise_map]
  refine (k.2.and (W.far hP hH)).imp_of_mem fun {x y} hx hy ⟨k, c⟩ a ha b hb e => ?_
  rcases B.words hx ha with ⟨N, n, f, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, n, rfl⟩ <;>
    rcases B.words hy hb with ⟨N', n', f', rfl⟩ | ⟨t', n', rfl⟩ | ⟨t', n', rfl⟩
  · exact k _ (List.mem_map_of_mem n) _ (List.mem_map_of_mem n') ((Full.nf_inj hH).1 e).1
  · exact nf_ne_cm hH e
  · exact nf_ne_out hH n' e
  · exact nf_ne_cm hH e.symm
  · exact c (.inl ⟨t, n, t', n', by rw [(Tri.cm_inj hH).1 e]⟩)
  · exact cm_ne_out hH n' e
  · exact nf_ne_out hH n e.symm
  · exact cm_ne_out hH n e.symm
  · exact c (.inl ⟨t, outs_makes n, t', outs_makes n', e⟩)
theorem pair_nf (hH : Inj H) {a : Act Nat} {ρ e} {N : Full Nat} {f}
    (h : (a.pair H ρ e).1 = N.nf H f ∨ (a.pair H ρ e).2 = N.nf H f) :
    ∃ N' θ, a = .spend N' θ ∧ N'.mk' H = N.mk' H := by
  cases a with
  | spend N' θ => exact ⟨N', θ, rfl,
      h.elim (fun e => ((Full.nf_inj hH).1 e).1) fun e => ((Full.nf_inj hH).1 e).1⟩
  | out => simp [Act.pair, Act.tri, Tri.cm, Full.nf, hH.eq] at h
theorem public_tags_apart (hP : P.Ok) (hH : Inj H) (ch : WChain) (N N' f f') : PublicTagsApart P H ch N N' f f' := fun W => by
  have B := W.1.base hP hH
  refine ⟨?_, fun a b n => ⟨fun e => n ?_, distinct_nullifiers hP hH ch N N' f f' W a b n⟩⟩
  · let L := (forms ch).flatMap fun x => (List.range x.2.eff.c).flatMap fun j =>
      (x.2.v j).acts.map fun a => (x, j, a)
    let s : Act Nat → Option (Full Nat) := fun | .spend N _ => some N | _ => none
    have a : shown P ch.pub = L.map fun t =>
        ⟨t.1.1 / P.E, t.1.2.e, t.2.2.pair H (t.1.2.v t.2.1).ρ t.1.2.e⟩ := by
      rw [shown, forms_pub, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun x hx => ?_
      have := B.pairs x hx
      simp only [PairsOk] at this
      simp only [this, List.map_flatMap, List.map_map, Function.comp_def]
    have b : spent ch = L.filterMap fun t => s t.2.2 := by
      simp only [spent, L, WForm.ins, Cell.ins, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]
      congr; funext x; congr; funext j; congr; funext a; cases a <;> rfl
    have k := W.mk_nodup hP hH
    rw [b, List.Nodup, List.pairwise_map, List.pairwise_filterMap] at k
    rw [a, List.pairwise_map]
    refine k.imp fun {t u} k ⟨c, d⟩ => ?_
    obtain ⟨A, θ, e1, c⟩ := pair_nf hH c
    obtain ⟨A', θ', e2, d⟩ := pair_nf hH d
    exact k A (by rw [e1]) A' (by rw [e2]) (c.trans d.symm)
  · exact congrArg (Tri.cm H) (W.psi_inj hP hH ((B.leaf_iff hH).1 a) ((B.leaf_iff hH).1 b) e)

theorem Wd.theft_bound_sum (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) (fo : Nat × WForm → Bool)
    (held : Tri Nat → Bool) (h : ∀ x ∈ forms ch, ∀ N ∈ x.2.ins, held (N.tri H) = !fo x) :
    (((forms ch).filter fo).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum
    + val (·.v) ((((forms ch).filter fo).flatMap (·.2.makes H)).filter held)
    + val (·.v) ((unspent H ch).filter (!held ·))
    = val (·.v) ((((forms ch).filter (!fo ·)).flatMap (·.2.makes H)).filter (!held ·)) := by
  have a := bal_sum (l := (forms ch).filter fo) fun x hx => W.1.balfee hP hH x (List.mem_filter.1 hx).1
  have b := val_split (·.v) held (((forms ch).filter fo).flatMap (·.2.makes H))
  have p := List.filter_append_perm fo (forms ch)
  have c := val_perm (v := Tri.v) (((p.flatMap_right fun x : Nat × WForm => x.2.makes H).trans
    (W.made_perm hP hH)).filter (!held ·))
  have d := val_perm (v := Tri.v) (((p.flatMap_right fun x : Nat × WForm => x.2.ins).map
    (Full.tri H)).filter (!held ·))
  rw [List.flatMap_append, List.map_append, List.filter_append, List.filter_eq_self.2,
    (List.filter_eq_nil_iff (p := (!held ·))).2, List.append_nil, val_tri] at d
  · rw [List.flatMap_append, List.filter_append, List.filter_append, val_append, val_append] at c
    unfold spent at c; linarith
  all_goals
    intro t m
    obtain ⟨N, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨x, hx, n⟩ := List.mem_flatMap.1 m'
    obtain ⟨hx, k⟩ := List.mem_filter.1 hx
    rw [h x hx N n]; simpa using k

/-! prefixes (any hash) -/
theorem sub_flat {α β} (f : α → List β) {a b : List α} (s : a.Sublist b) :
    (a.flatMap f).Sublist (b.flatMap f) := by
  induction s with
  | slnil => exact .slnil
  | cons _ _ ih => exact ih.trans (List.sublist_append_right ..)
  | cons_cons _ _ ih => exact (List.Sublist.refl _).append ih
theorem Wd.of_sub {a b : WChain} (W : Wd P H b) (len : a.length ≤ b.length)
    (lv : ∀ x ∈ a.pub, ∃ y ∈ b.pub, (leaves x).length ≤ (leaves y).length)
    (s : (forms a).Sublist (forms b)) (t : ∀ ℓ < a.length, a.pub.take ℓ = b.pub.take ℓ) : Wd P H a := by
  have s' : (forms a.pub).Sublist (forms b.pub) := by rw [forms_pub, forms_pub]; exact s.map _
  refine ⟨⟨⟨by have := W.1.1.1; simp at this ⊢; omega, fun x hx => ?_, fun x hx => W.1.1.2.2.1 x (s'.subset hx),
    W.1.1.2.2.2.sublist (sub_flat _ s')⟩, fun x hx => ?_⟩, W.2.sublist s'⟩
  · obtain ⟨y, hy, l⟩ := lv x hx; exact l.trans (W.1.1.2.1 y hy)
  · rw [t _ ((W.1.1.2.2.1 _ (mem_pub (s.subset hx))).2.1.1.trans_lt (forms_lt hx))]
    exact W.1.2 x (s.subset hx)
theorem Wd.place {b b' : List WForm} {rest : WChain} (W : Wd P H (ch ++ (b ++ b') :: rest)) :
    Wd P H (ch ++ [b]) := by
  refine W.of_sub (by simp) (fun x hx => ?_) ?_ fun ℓ hl => ?_
  · simp only [WChain.pub, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with hx | rfl
    · exact ⟨x, .inl hx, le_rfl⟩
    · exact ⟨_, .inr (.inl rfl), by simp [leaves]⟩
  · simp [forms, List.zipIdx_append]
  · simp only [List.length_append, List.length_singleton] at hl
    simp only [WChain.pub, List.map_append]
    rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
theorem Wd.init {rest : WChain} (W : Wd P H (ch ++ rest)) : Wd P H ch := by
  refine W.of_sub (by simp) (fun x hx => ⟨x, ?_, le_rfl⟩) ?_ fun ℓ hl => ?_
  · simp only [WChain.pub, List.map_append, List.mem_append] at hx ⊢; exact .inl hx
  · simp [forms, List.zipIdx_append]
  · simp only [WChain.pub, List.map_append]
    rw [List.take_append_of_le_length (by simp; omega)]
end PrunedLedger
