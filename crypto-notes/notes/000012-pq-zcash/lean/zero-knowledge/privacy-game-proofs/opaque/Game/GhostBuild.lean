import Game.RepeatPattern
/-! A Build that fails books nothing. The play still names its payments, in a longer list than the real list ps. -/
namespace PrivacyGame
variable {G : Sig} {E vmax : Nat} {ps : List (Nat × Pay G)} {D : Pub G} {q : Query G}
structure Ghost (ps : List (Nat × Pay G)) (D : Pub G) : Prop where
  sub : ps ⊆ D.pays
  bk : ∀ x ∈ D.pays, ∀ d, (D.K d).pays.lookup x.1 = some (x.2 d)
  fm : ∀ y ∈ D.forms, y.u ∈ ps.map (·.1)
  j : ∃ β, J0 D.toHist β ∧ J1 D.toHist β
  nd : (ps.map (·.1)).Nodup
  nd' : (D.pays.map (·.1)).Nodup
def Query.set (γ : Bij) : Query G → Query G | .seen i _ => .seen i γ | .build k x _ => .build k x γ | q => q
theorem look_nd' {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x} (d : (l.map (·.1)).Nodup) (m : x ∈ l) :
    l.lookup x.1 = some x.2 := by
  obtain ⟨y, e⟩ := look_some (List.mem_map_of_mem (f := (·.1)) m)
  rw [e, List.inj_on_of_nodup_map d m (look_mem e) rfl]
theorem add_nd {C : Pub G} (nd : (C.pays.map (·.1)).Nodup) (q) : ((C.pays ++ C.news q).map (·.1)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨nd, news_nodup C q, fun x m y m' e => ?_⟩
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m'
  exact look_none.1 (mem_news mz).2.1 (e ▸ m)
theorem news_of {C : Pub G} {x : Nat × Pay G} (a : x.1 ∈ (C.vers false q).map (·.u)) (b : x.1 ∉ C.pays.map (·.1))
    (c : ∀ d, (C.pre d q).pays.lookup x.1 = some (x.2 d)) : x ∈ C.news q := by
  refine List.mem_filterMap.2 ⟨x.1, List.mem_filter.2 ⟨List.mem_dedup.2 a, by simpa using b⟩, ?_⟩
  simp only [c, Option.bind_some, Option.map_some, Option.some.injEq]
  exact Prod.ext rfl (funext fun d => by cases d <;> rfl)
theorem Ghost.pre (g : Ghost ps D) (q) : ∀ x ∈ D.pays ++ D.news q, ∀ d, (D.pre d q).pays.lookup x.1 = some (x.2 d) :=
  List.forall_mem_append.2 ⟨fun x m d => by have := g.bk x m d; cases q <;> first | exact this | exact look_app this,
    fun _ m => (mem_news m).2.2⟩
theorem Ghost.add (g : Ghost ps D) (q) : ps ++ (D.real ps).news q ⊆ D.pays ++ D.news q ∧
    ∀ x ∈ D.news q, x ∈ (D.real ps).news q := by
  have v : (D.real ps).vers false q = D.vers false q := by cases q <;> rfl
  have p : ∀ d, (D.real ps).pre d q = D.pre d q := fun d => by cases q <;> rfl
  refine ⟨List.append_subset.2 ⟨List.subset_append_of_subset_left _ g.sub, fun x m => ?_⟩, fun x m => ?_⟩
  · obtain ⟨a, -, c⟩ := mem_news m
    by_cases o : x.1 ∈ D.pays.map (·.1)
    · obtain ⟨z, mz, e⟩ := List.mem_map.1 o
      obtain rfl : z = x := Prod.ext e (funext fun d => Option.some.inj
        ((g.pre q z (List.mem_append_left _ mz) d).symm.trans (e ▸ p d ▸ c d)))
      exact List.mem_append_left _ mz
    · exact List.mem_append_right _ (news_of (v ▸ a) o fun d => p d ▸ c d)
  · obtain ⟨a, b, c⟩ := mem_news m
    exact news_of (v ▸ a) (fun o => look_none.1 b (List.map_subset _ g.sub o)) fun d => (p d).symm ▸ c d
theorem Ghost.look (g : Ghost ps D) {u} (m : u ∈ ((D.real ps).add E q).pays.map (·.1)) :
    (D.add E q).pays.lookup u = ((D.real ps).add E q).pays.lookup u := by
  obtain ⟨p, e⟩ := look_some m
  exact (look_nd' (add_nd g.nd' q) ((g.add q).1 (look_mem e))).trans e.symm
theorem Ghost.forms (g : Ghost ps D) (p : (D.real ps).P E q) : (D.add E q).forms = ((D.real ps).add E q).forms ∧
    ∀ y ∈ ((D.real ps).add E q).forms, y.u ∈ ((D.real ps).add E q).pays.map (·.1) := by
  refine ⟨by cases q <;> rfl, List.forall_mem_append.2 ⟨fun y m => List.map_subset _ (List.subset_append_left ..) (g.fm y m),
    fun y m => ?_⟩⟩
  split at m; cases m
  obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨p, e, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 p).1 z m'
  exact List.mem_map.2 ⟨_, look_mem e, rfl⟩
theorem Ghost.fits (g : Ghost ps D) (p : (D.real ps).P E q) {β} (j : J ((D.real ps).add E q) β) : ∃ γ, J (D.add E q) γ := by
  obtain ⟨β0, a, b⟩ := g.j
  obtain ⟨f1, f2⟩ := g.forms p
  let γ : Bij := fun u => if u ∈ ((D.real ps).add E q).pays.map (·.1) then β u else β0 u
  have c : ∀ x ∈ (D.add E q).pays, x ∈ ((D.real ps).add E q).pays ∧ γ x.1 = β x.1 ∨ x ∈ D.pays ∧ γ x.1 = β0 x.1 := by
    intro x m
    by_cases o : x.1 ∈ ((D.real ps).add E q).pays.map (·.1)
    · exact .inl ⟨look_mem ((g.look o).symm.trans (look_nd' (add_nd g.nd' q) m)), if_pos o⟩
    · exact .inr ⟨(List.mem_append.1 m).resolve_right fun m => o (List.mem_map_of_mem
        (List.mem_append_right _ ((g.add q).2 x m))), if_neg o⟩
  have s : (D.add E q).showings γ = ((D.real ps).add E q).showings β := by
    rw [Hist.showings, f1]
    exact congrArg _ (List.flatMap_congr fun y m => by rw [g.look (f2 y m), show γ y.u = _ from if_pos (f2 y m)])
  refine ⟨γ, fun x m => ?_, fun x m => ?_, by rw [J2, s]; exact j.2.2.1, by
    rw [J3, f1]; intro y m; rw [g.look (f2 y m), show γ y.u = _ from if_pos (f2 y m)]; exact j.2.2.2 y m⟩ <;>
    rcases c x m with ⟨m, e⟩ | ⟨m, e⟩ <;> rw [e]
  exacts [j.1 x m, a x m, j.2.1 x m, b x m]
theorem Ghost.allows (g : Ghost ps D) {X} (hX : ∀ γ, X (D.real ps) q = X D (q.set γ))
    (al : (D.real ps).allows E vmax X q) : ∃ γ, D.allows E vmax X (q.set γ) := by
  simp only [Pub.allows, Bool.and_eq_true, ← hX] at al ⊢
  obtain ⟨⟨x, p⟩, c⟩ := al
  have p' : ∀ γ, D.P E (q.set γ) := fun γ => by
    have := Bool.and_eq_true_iff.1 p
    have h : ∀ y ∈ (D.real ps).vers false q, ∃ p ∈ (D.add E q).pays.lookup y.u, (p false).common = (p true).common :=
      fun y m => (of_decide_eq_true this.1 y m).imp fun p e => ⟨(g.look (List.mem_map.2 ⟨_, look_mem e.1, rfl⟩)).trans e.1, e.2⟩
    cases q <;> exact Bool.and_eq_true_iff.2 ⟨decide_eq_true h, this.2⟩
  cases q <;> try exact ⟨fun _ => id, ⟨x, p' _⟩, c⟩
  · obtain ⟨c, d | d⟩ := of_decide_eq_true c
    · exact ⟨fun _ => id, ⟨x, p' _⟩, decide_eq_true ⟨c, .inl d⟩⟩
    · exact (g.fits p d).imp fun γ d => ⟨⟨x, p' _⟩, decide_eq_true ⟨c, .inr d⟩⟩
  · rename_i k _ _
    cases k <;> exact (g.fits p (of_decide_eq_true c).2).imp fun γ d => ⟨⟨x, p' _⟩, decide_eq_true ⟨(of_decide_eq_true c).1, d⟩⟩
theorem Ghost.after (g : Ghost ps D) {X} (al : (D.real ps).allows E vmax X q) (a) :
    Ghost ((D.real ps).after E q a).pays (D.after E q a) := by
  simp only [Pub.allows, Bool.and_eq_true] at al
  obtain ⟨⟨-, p⟩, h⟩ := al
  have full : (∃ β, J0 (D.add E q) β ∧ J1 (D.add E q) β) → ∀ K, (∀ d, (K d).pays = (D.pre d q).pays) →
      Ghost ((D.real ps).add E q).pays ⟨D.add E q, D.t + 1, D.L, K, D.landed⟩ := fun j K e =>
    ⟨(g.add q).1, fun x m d => e d ▸ g.pre q x m d, (g.forms p).1 ▸ (g.forms p).2, j, add_nd (C := D.real ps) g.nd q, add_nd g.nd' q⟩
  have two : ∀ {β}, J ((D.real ps).add E q) β → ∃ β, J0 (D.add E q) β ∧ J1 (D.add E q) β := fun j =>
    (g.fits p j).imp fun _ j => ⟨j.1, j.2.1⟩
  cases q <;> cases a <;> try exact ⟨g.1, g.2, g.3, g.4, g.5, g.6⟩
  · exact ⟨g.1, fun x m d => look_app (g.bk x m d), g.3, g.4, g.5, g.6⟩
  · rename_i i β _ _ _ _
    refine full ((of_decide_eq_true h).2.elim (fun c => ?_) two) _ fun _ => rfl
    have : (D.add E (.seen i β)).pays = D.pays := by
      cases e : i false <;> simp [e, Ins.common] at c <;> simp [Pub.add, Pub.news, Pub.vers, e, Ins.ver]
    simp only [J0, J1, this]; exact g.j
  · refine ⟨g.1, fun x m d => ?_, g.3, g.4, g.5, g.6⟩
    simp only [Pub.after, Pub.book, Function.update_apply]
    split; exacts [by subst d; exact look_app (g.bk x m _), g.bk x m d]
  · exact full (two (of_decide_eq_true h).2) _ fun _ => rfl
/-- the real challenger answers and books alike -/
theorem Ghost.answer (g : Ghost ps D) (S : Scheme G) (ω b σ γ) : answer E S ω b (D.real ps) σ q = answer E S ω b D σ (q.set γ) ∧
    (D.after E q (answer E S ω b (D.real ps) σ q).1).real ((D.real ps).after E q (answer E S ω b (D.real ps) σ q).1).pays =
      (D.real ps).after E q (answer E S ω b (D.real ps) σ q).1 := by
  cases q with
  | block B =>
    simp only [PrivacyGame.answer, Query.set]
    split; swap; exact ⟨rfl, rfl⟩
    generalize hf : (fun u => σ.ups.find? _) = f
    have a : ∀ u x, f u = some x → x.1.u = u ∧ u ∈ ps.map (·.1) := fun u x e => by
      subst hf; have := List.find?_some e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1, this.1.1 ▸ g.fm _ this.1.2⟩
    have e : (((D.pays.map (·.1)).filter (· ∉ D.landed)).insertionSort (· ≤ ·)).filterMap f =
        (((ps.map (·.1)).filter (· ∉ D.landed)).insertionSort (· ≤ ·)).filterMap f := by
      rw [List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) (List.pairwise_insertionSort ..)
        ((List.pairwise_insertionSort _ ((D.pays.map (·.1)).filter (· ∉ D.landed))).filter (· ∈ ps.map (·.1)))
        (l₁ := ((ps.map (·.1)).filter (· ∉ D.landed)).insertionSort (· ≤ ·)) ?_, List.filterMap_filter]
      · exact List.filterMap_congr fun u _ => by
          cases c : f u; simp
          rw [if_pos (decide_eq_true (a _ _ c).2)]
      · refine (List.perm_ext_iff_of_nodup ((List.perm_insertionSort ..).nodup_iff.2 (g.nd.filter _))
          (((List.perm_insertionSort ..).nodup_iff.2 (g.nd'.filter _)).filter _)).2 fun u => ?_
        simp only [List.mem_insertionSort, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => ⟨⟨List.map_subset _ g.sub h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [e]
    have l : ∀ x ∈ (((ps.map (·.1)).filter (· ∉ D.landed)).insertionSort (· ≤ ·)).filterMap f,
        D.pays.lookup x.1.u = ps.lookup x.1.u := fun x m => by
      obtain ⟨u, -, c⟩ := List.mem_filterMap.1 m
      obtain ⟨p, e⟩ := look_some ((a _ _ c).1 ▸ (a _ _ c).2)
      exact (look_nd' g.nd' (g.sub (look_mem e))).trans e.symm
    refine ⟨congrArg _ (List.foldl_ext _ _ _ fun σ x m => by simp only [land, l x m]; rfl), ?_⟩
    simp only [Pub.after, Pub.book, Pub.real, List.flatMap_map]
    congr 1; funext d; congr 2 <;> exact List.flatMap_congr fun x m => by rw [l x m]
  | _ => exact ⟨rfl, by generalize Prod.fst _ = a; cases a <;> rfl⟩
theorem after_set (γ a) : D.after E (q.set γ) a = D.after E q a := by
  rcases q with _ | _ | _ | ⟨_ | _ | _, _⟩ | _ | _ <;> cases a <;> rfl
end PrivacyGame
namespace PrivacyGame.Recursive
open PrunedLedger Hide
variable {U : Nat} {P : Params} {R : Pubr} {C : Pub (sig U)} {ps : List (Nat × Pay (sig U))}
local notation "G" => sig U
theorem shape_iff {H : Hist G} {β u p} (j : J H β) (a : H.pays.lookup u = some p)
    (c : (p false).common = (p true).common) (d) : Shape P R (p d) ↔ Shape P R (p false) := by
  cases d; rfl
  simp only [Side.common, Prod.mk.injEq] at c
  obtain ⟨-, τ, k, e⟩ := j.1.perm (look_mem a)
  simp only [Shape, ← c]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i l => ?_, fun h i l => ?_⟩
  · rw [j.2.1 _ (look_mem a) i l]; exact h _ (e i l ▸ (k i).2 l)
  · have := h _ ((k.symm i).2 l)
    rwa [j.2.1 _ (look_mem a) _ ((k.symm i).2 l), ← e _ ((k.symm i).2 l), Equiv.apply_symm_apply] at this
theorem news_look {q x} (m : x ∈ C.news q) : (C.add P.E q).pays.lookup x.1 = some x.2 := by
  obtain ⟨y, e⟩ := look_some (List.mem_map_of_mem m)
  obtain ⟨u, p⟩ := x
  cases List.inj_on_of_nodup_map (news_nodup C q) (look_mem e) m rfl
  simp [Pub.add, List.lookup_append, (mem_news m).2.1, e]
theorem step_set {s t E rq h a q γ} : stepT P R s t E rq C h a (q.set γ) = stepT P R s t E rq C h a q := by
  rcases q with ⟨i, _⟩ | _ | _ | ⟨_ | _ | _, _⟩ | _ | _ <;> rfl
/-- if the plans of a Build have a served shape, they are named -/
def Named (P : Params) (R : Pubr) (C : Pub G) (q : Query G) : Prop := ∀ k x β, q = .build k x β → ∀ s,
  (∀ y ∈ C.vers false q, ∀ p ∈ (C.add P.E q).pays.lookup y.u, Shape P R (p s)) → ∀ y ∈ C.vers false q, y.u ∈ C.pays.map (·.1)
theorem early_spec (g : Ghost ps C) {q} (al : (C.real ps).allows P.E P.M (X P R) q) :
    Ghost ps (C.real (C.pays ++ early P R C q)) ∧ ((early P R C q).map (·.1)).Nodup ∧
    (∀ x ∈ early P R C q, C.pays.lookup x.1 = none ∧ ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ Shape P R (x.2 d) ∧
      (x.2 false).common = (x.2 d).common) ∧ (early P R C q = [] ∨ ∃ γ, J (C.real (C.pays ++ early P R C q)).toHist γ) ∧
    ∃ γ, (C.real (C.pays ++ early P R C q)).allows P.E P.M (X P R) (q.set γ) ∧
      Named P R (C.real (C.pays ++ early P R C q)) (q.set γ) := by
  have x : ∀ l γ, X P R ((C.real l).real ps) q = X P R (C.real l) (q.set γ) := fun _ _ => by cases q <;> rfl
  obtain ⟨γ, a⟩ := g.allows (x C.pays) al
  cases q <;> try (simp only [early, List.append_nil]; exact ⟨g, .nil, nofun, .inl trivial, γ, a, nofun⟩)
  rename_i k z β
  have a' := a
  simp only [Pub.allows, Query.set, Bool.and_eq_true, decide_eq_true_eq] at a'
  obtain ⟨⟨-, p⟩, -, j⟩ := a'
  have p := of_decide_eq_true (Bool.and_eq_true_iff.1 p).1
  have cm : ∀ x ∈ C.news (.build k z γ), ∃ y ∈ C.vers false (.build k z γ), y.u = x.1 ∧ (x.2 false).common = (x.2 true).common :=
    fun x m => by
      obtain ⟨y, b, e⟩ := List.mem_map.1 (mem_news m).1
      obtain ⟨_, c, d⟩ := p y b
      cases (news_look m).symm.trans (e ▸ c); exact ⟨y, b, e, d⟩
  simp only [early]; split
  · rename_i c
    have g' : Ghost ps (C.real (C.pays ++ C.news (.build k z β))) :=
      ⟨List.subset_append_of_subset_left _ g.1, g.pre _, g.3, ⟨γ, j.1, j.2.1⟩, g.5, add_nd g.nd' _⟩
    refine ⟨g', news_nodup .., fun x m => ⟨(mem_news m).2.1, fun d => ⟨(mem_news m).2.2 d, c x m d, by
      cases d; exacts [rfl, (cm x m).choose_spec.2.2]⟩⟩, .inr ?_, (g'.allows (x _) al).imp fun _ b => ⟨b, fun _ _ _ _ _ _ y m => ?_⟩⟩
    · obtain ⟨τ, b⟩ := adm_ex j
      exact (b.mono (H := ⟨_, C.forms, C.asks⟩) (H' := C.add P.E _) ⟨List.prefix_rfl, List.subset_append_left .., List.subset_append_left ..⟩).imp
        fun _ => And.left
    · obtain ⟨_, b, -⟩ := p y m; exact List.mem_map.2 ⟨_, look_mem b, rfl⟩
  · rename_i c
    simp only [List.append_nil]
    refine ⟨g, .nil, nofun, .inl trivial, γ, a, fun _ _ _ _ s sh => absurd (fun x m d => ?_) c⟩
    obtain ⟨y, b, e, f⟩ := cm x m
    exact (shape_iff j (news_look m) f d).2 ((shape_iff j (news_look m) f s).1 (sh y b _ (e ▸ news_look m)))
end PrivacyGame.Recursive
