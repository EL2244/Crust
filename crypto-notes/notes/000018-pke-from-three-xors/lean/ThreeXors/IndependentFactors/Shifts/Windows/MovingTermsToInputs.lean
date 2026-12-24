import ThreeXors.IndependentFactors.Shifts.Reduction.CombiningSelectors
import ThreeXors.IndependentFactors.Shifts.Reduction.TagsOfWires
import ThreeXors.IndependentFactors.Shifts.Windows.CriteriaForCancelling

/-! # Transfers are cancellable

Lemma 26.68. The final tables of the levels that rebuild the trees cannot be added to f_g. Their unknown is a product of
two vertices of selected trees, hence one of four known tables, and two juntas say which. So such a term is transferred
to the inputs, in the pass after the one that planted the trees (`transfers_cancellable`). Its new carrier is the merge
of the tags of the two vertices, with the old final content as a filter. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Noise Finset Classical MvPolynomial

/-- Lemma 24.12(d): merging does not increase the term width if no track has a list in both grids. -/
theorem Palette.Valid.merge_of_disjoint {p : Consts} {Nd : Type} {C : Codes} {L : Palette p Nd C} {c m ω}
    {x y : Grid p Nd C} (hx : L.Valid c m x) (hy : L.Valid c m y) (fx : L.Fits c ω x) (fy : L.Fits c ω y)
    (h : ∀ f, x.len f = 0 ∨ y.len f = 0) : L.Valid c m (x.merge y) :=
  have v := hx.merge hy fx fy (fun f => .inr (h f)) (.inr (h _))
  { v with
    fresh := fun f q => { v.fresh f q with
      card_le := by
        rw [Grid.term_merge]
        rcases h f with e | e
        · simpa [hx.term_eq_empty e] using (hy.fresh f q).card_le
        · simpa [hy.term_eq_empty e] using (hx.fresh f q).card_le } }

attribute [local irreducible] Symbols.Mon

namespace Shift

namespace Engine
variable {S : Engine} {j : Fin (S.R + 1)} {p : Bool} {e n : ℕ} {g : Bool → Option (Wire S.toSetting)}

variable (S) in
/-- The multidegrees of an expanded candidate on the side `a`: antichains of classes of leaves of the items of pass `j`,
whose step number `k` has a role of this side. -/
private structure LeafDegree (j k : ℕ) (a : Bool) (t : Multiset S.Cl) : Prop where
  ne : a = false → t ≠ 0
  antichain : Antichain t
  card : t.card ≤ 2 ^ S.d₀
  mem : ∀ c ∈ t, (∃ a', c.1 = .item j a') ∧ c.2.length = S.d₀ ∧
    ∃ ρ, c.2[k]? = some ρ ∧ (ρ = none ∧ a = false ∨ ∃ ty, ρ = some (ty, bif a then 1 else 0))

/-- The multidegrees of the two sides differ in that step, so together they are open for the next pass at the inputs. -/
private theorem LeafDegree.isOpen {k t t'} (h : S.LeafDegree j k false t) (h' : S.LeafDegree j k true t')
    (lt : max j.1 1 < S.R) : S.IsOpen .inp (max j.1 1 + 1) (t + t') := by
  have R := S.one_le_R
  refine ⟨by simp [h.ne], antichain_add.2 ⟨h.antichain, h'.antichain, fun c hc c' hc' r => ?_⟩, ?_, fun c hc => ?_⟩
  -- Comparable classes of equal depth are equal, but these have different roles at step k.
  · obtain ⟨-, len, ρ, e, side⟩ := h.mem c hc
    obtain ⟨-, len', ρ', e', side'⟩ := h'.mem c' hc'
    have eq : c.2 = c'.2 :=
      r.2.elim (·.eq_of_length (len.trans len'.symm)) (·.eq_of_length (len'.trans len.symm) |>.symm)
    obtain rfl : ρ = ρ' := Option.some.inj (e.symm.trans (eq ▸ e'))
    grind
  -- There are at most 2^(R+1) classes in all.
  · refine .trans ?_ (S.good.graded.sN_zero.trans (S.good.graded.sN_mono (Nat.zero_le _)))
    have : 2 ^ S.d₀ ≤ 2 ^ S.R := Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
    have := h.card
    have := h'.card
    rw [Multiset.card_add, pow_succ]
    omega
  -- The leaves of an item have the color of the pass after its own, by Lemma 26.6(b).
  · obtain ⟨⟨a, cls⟩, len, -⟩ : (∃ a', c.1 = .item j a') ∧ c.2.length = S.d₀ ∧ True :=
      (Multiset.mem_add.1 hc).elim (fun hc => ⟨(h.mem c hc).1, (h.mem c hc).2.1, trivial⟩)
        fun hc => ⟨(h'.mem c hc).1, (h'.mem c hc).2.1, trivial⟩
    refine Owner.holderColor_cls_eq_some.2 ⟨cls ▸ j.is_le, ?_⟩
    rw [classColor, cls, len, RC.run, getElem?_colorsFrom_append, getElem?_colorsFrom_eq_some,
      show S.d₀ - (S.R + 1 - 2) = 0 by simp [Setting.d₀]]
    exact .inr ⟨by simp [Setting.d₀], lt, rfl⟩

/-- The junta that selects a candidate is that of an item of pass `j`, so it reads at most 2^(j+2) bits. -/
private theorem isSel_candSel (hπ : S.IsPay (.tree j p) e n (.pair g)) (a) :
    S.IsSel (S.candSel (g a)) (2 ^ (j.1 + 2)) := by
  obtain ⟨⟨-, eq⟩ | ⟨g', i, β, c, eq, tree, pass, -⟩, wire⟩ := hπ a <;> simp only [candSel, eq, Option.bind]
  · exact ⟨Nat.zero_le _, fun _ => rfl⟩
  · rw [tree]
    exact pass ▸ (S.isItem_of_tree (wire _ eq).1 tree).1.sel

/-- A candidate is admitted at the inputs after the pass `j`, is blind to the tag of its wire, and consists of
leaves. -/
private theorem cand_mem (hπ : S.IsPay (.tree j p) e n (.pair g)) (a z) {u : Use S.toSetting} (chain : u.chain = .inp)
    (level : u.level = 0) (lt : j.1 < u.pass) :
    S.cand (g a) z ∈ S.admitted u ∧ S.cand (g a) z ∈
      S.F.symbols.Mon ((S.unknownTag (.pair g) a).set S.σ) univ {t | S.LeafDegree j (S.L₀ - e) a t} := by
  obtain ⟨⟨rfl, eq⟩ | ⟨g', i, β, c, eq, tree, pass, side⟩, wire⟩ := hπ a <;>
    simp only [cand, Ledger.unknownTag, eq, Option.bind, Option.elim]
  -- For the wire 1, the candidate is a constant.
  · split_ifs
    · exact ⟨S.C_mem_admitted u 1, Symbols.Mon_mono subset_rfl subset_rfl
        (by rintro _ rfl; exact ⟨nofun, antichain_zero, Nat.zero_le _, nofun⟩) (Symbols.C_mem_Mon one_mem_Bl)⟩
    · exact ⟨zero_mem _, zero_mem _⟩
  -- Otherwise it is the expansion of a vertex in the tree of an item of pass j, whose window contains the item's tag.
  obtain ⟨hi, tag, -, len, lev⟩ := S.isItem_of_tree (wire _ eq).1 tree
  have he := (wire _ eq).2
  rw [tree, tag]
  refine ⟨S.ex_mem_admitted (ν := (i.root z, _)) ((S.isBase_item hi z).before _)
      (Or.inl ⟨by rw [chain, level, hi.chain.1, hi.chain.2], pass ▸ lt⟩) _,
    Symbols.Mon_mono (S.itemTag_subset_win i z _) (subset_univ _ |>.trans subset_union_right) ?_ (S.ex_mem _ _)⟩
  -- The classes of the expansion have depth d₀, and they remember the last step of the wire's path.
  rintro t ⟨ne, anti, card, below⟩
  refine ⟨fun _ => ne, anti, card.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le ..)), fun c' hc' => ?_⟩
  obtain ⟨cls, ⟨γ, pre⟩, len'⟩ := below c' hc'
  simp only [Node.cl, List.length_map, List.map_append, List.length_append, List.length_singleton] at *
  refine ⟨⟨_, cls.trans (pass ▸ S.cls_item hi.chain.1 z)⟩, by omega, c.1, ?_, side⟩
  rw [← pre, show S.L₀ - e = (β.map Prod.fst).length by simp only [Setting.L₀, List.length_map] at *; omega]
  simp

/-- The two tags of an unknown on a track of trees merge to a tag of stage `j`. -/
private theorem tag_merge (hπ : S.IsPay (.tree j p) e n (.pair g)) {id dep} (tagged : S.Tagged id dep (.pair g)) :
    S.L.Tag S.me j ((S.unknownTag (.pair g) false).merge (S.unknownTag (.pair g) true)) ∧
      S.L.Valid S.me (S.wD .inp (max j.1 1 + 1))
        ((S.unknownTag (.pair g) false).merge (S.unknownTag (.pair g) true)) := by
  have wt := S.good.graded.tag j j.is_le
  have wt' := S.good.graded.wD_le_W .inp (i := max j.1 1 + 1) (by have := j.is_le; have := S.one_le_R; omega)
  -- The left tag is that of an item of pass j.
  obtain ⟨i, hi, pass, eq⟩ : ∃ i, S.IsItem i ∧ i.y.plane.pass = j ∧ S.unknownTag (.pair g) false = S.itemTag i := by
    obtain ⟨⟨⟨⟩, -⟩ | ⟨g', i, β, c, eq, tree, pass, -⟩, wire⟩ := hπ false
    have := S.isItem_of_tree (wire _ eq).1 tree
    exact ⟨i, this.1, pass, by simp only [Ledger.unknownTag, eq]; exact this.2.1⟩
  have tag := pass ▸ S.tag_itemTag hi
  have valid := pass ▸ S.valid_itemTag hi
  obtain ⟨fits, dep⟩ := tagged false
  obtain ⟨fits', dep'⟩ := tagged true
  -- The right tag is empty, or is another such tag with the same grades. Then Lemma 24.14(f) applies.
  obtain eq' | ⟨i', hi', pass', eq'⟩ := S.unknownTag_tree hπ true <;> rw [eq] at fits dep ⊢ <;> rw [eq'] at fits' dep' ⊢
  · rw [Grid.merge_empty]
    exact ⟨tag, valid.mono (by omega)⟩
  have tag' := pass' ▸ S.tag_itemTag hi'
  have valid' := pass' ▸ S.valid_itemTag hi'
  have same : (S.itemTag i).SameDep (S.itemTag i') := by grind [Grid.SameDep]
  exact ⟨tag.merge tag' valid valid' fits.2 fits'.2 same (by omega),
    (valid.merge valid' fits.2 fits'.2 (tag.content.joins tag'.content) same).mono (by omega)⟩

/-- The carrier of a transfer: the merge of the two tags and the final content. It lies inside both tags, and its filter
lies inside the final content. -/
private theorem exists_laterSite {fr x} (hφ : S.IsFinal ⟨.tree j p, e, .pair g, fr, x⟩) {s}
    (hs : S.IsSel s (2 ^ (max j.1 1 + 1 + 2))) :
    ∃ y, S.LaterSite ⟨.inp, 0, max j.1 1 + 1, fun _ => fr, .sel s⟩ y ∅ ∧
      y.set S.σ ⊆ (S.unknownTag (.pair g) false).set S.σ ∩ (S.unknownTag (.pair g) true).set S.σ ∧
      (y.drop .inp).set S.σ ⊆ x.set S.σ := by
  obtain ⟨-, pay, ⟨content, valid⟩, id, dep, fits, tagged⟩ := hφ
  dsimp only at pay content valid fits tagged
  obtain ⟨tag, valid'⟩ := tag_merge pay tagged
  have fits' := (tagged false).1.merge (tagged true).1
  have le : max j.1 1 + 1 ≤ S.R + 1 := by have := j.is_le; have := S.one_le_R; omega
  -- The final content has only the list of its own track, which is below the inputs at the new pass.
  have cut := content.contentLen.cutLen_inp (Nat.lt_succ_self _)
  -- The tags have no list of that track, so merging with them does not increase the term width.
  have merged := valid'.merge_of_disjoint (valid.mono ((S.good.graded.ride j p).trans
    (S.good.graded.wD_mono _ (by omega) le))) fits'.2 fits.2 fun f => if e : f = .tree j p then
      .inl (e ▸ Palette.TagOf.len_self (.inr ⟨j, p, rfl, tag⟩)) else .inr (content.len_eq_zero e Fam.not_below_tree)
  -- The result is a content of the inputs that fits the same reference label. It lies inside the grids that were
  -- merged, since they are aligned.
  refine ⟨_, ⟨rfl, rfl, ⟨rfl, hs⟩, merged.content (tag.content.contentLen.merge_cut cut) (S.good.graded.wD_le_W _ le),
    merged, ⟨id, 0, fits'.merge fits, fun _ => ⟨Ledger.fits_empty fits.lt, .inl rfl⟩, fun _ => Nat.zero_le _⟩,
    0, .inl rfl, .empty⟩, (Grid.set_merge_subset_left (tag.content.contentLen.joins_cut cut)).trans
      (Grid.set_merge_subset ((S.tagOf_unknownTag pay false).joins (S.tagOf_unknownTag pay true))), ?_⟩
  rw [Grid.drop_merge, ← Grid.set_drop_of_len_eq_zero cut.len_inp]
  exact (Grid.set_merge_subset (tag.content.contentLen.drop.full.joins fun f => by
    by_cases e : f = .inp
    exacts [.inl (e ▸ Grid.len_drop_self), by rw [Grid.len_drop_of_ne e]; exact cut.full f])).trans inter_subset_right

/-- A final table times one product of two candidates is cancellable, with the junta that selects this product. -/
private theorem mul_cand_mem_cancellable {fr x} (hφ : S.IsFinal ⟨.tree j p, e, .pair g, fr, x⟩) {T : S.Tb}
    (hT : T ∈ Bl (x.set S.σ)) (z z') : C T * (S.cand (g false) z * S.cand (g true) z') ∈ S.cancellable
      ⟨.inp, 0, max j.1 1 + 1, fun _ => fr, .sel ((S.candSel (g false)).both z (S.candSel (g true)) z')⟩ := by
  -- The junta that selects the product reads few enough bits to be an unknown of the new pass.
  obtain ⟨y, site, sub, sub'⟩ := exists_laterSite hφ
    (((isSel_candSel hφ.pay false).both (isSel_candSel hφ.pay true) z z').mono
    (by rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)))
  -- The candidates are blind to the two tags and T is blind to the final content, so Lemma 26.53 applies.
  have cand (a z) := cand_mem hφ.pay a z
    (u := Bin.use ⟨.inp, 0, max j.1 1 + 1, fun _ => fr, .sel ((S.candSel (g false)).both z (S.candSel (g true)) z')⟩)
    rfl rfl (Nat.lt_succ_of_le (le_max_left ..))
  have prod := Symbols.mul_mem_Mon (Symbols.C_mem_Mon (S := S.F.symbols) (F := x.set S.σ) (G := ∅) (by simpa))
    (Symbols.mul_mem_Mon (cand false z).2 (cand true z').2)
  refine cancellable_of_laterSite site
    (Symbols.Mon_mono (subset_inter (Grid.set_subset_drop.trans sub') sub) ?_ subset_rfl prod)
    (mul_mem_admitted (S.C_mem_admitted _ T) (mul_mem_admitted (cand false z).1 (cand true z').1)) ?_
  · have := Grid.set_subset_drop (x := y) (h := .inp) (σ := S.σ)
    grind
  · rintro lt _ ⟨_, rfl, _, ⟨t, ht, t', ht', rfl⟩, rfl⟩
    simpa using LeafDegree.isOpen ht ht' lt

end Engine

/-- **Lemma 26.68.** The transfer of a table that is blind to the content of its terminal is cancellable in every
category. -/
theorem Engine.transfers_cancellable (S : Engine) (φ : S.Fn) {T : S.Tb} (hT : T ∈ Bl (φ.1.x.set S.σ)) (b) :
    C T * S.rideAt φ.1 b ∈ S.cancellable b := by
  obtain ⟨⟨h, e, π, fr, x⟩, hφ⟩ := φ
  -- On a track of trees the transfer is a sum of such products, and elsewhere it is zero.
  unfold rideAt
  split
  next j p g chain pay =>
    cases chain
    cases pay
    simp only [mul_sum]
    refine sum_mem fun z _ => sum_mem fun z' _ => ?_
    split_ifs with eq
    exacts [eq ▸ mul_cand_mem_cancellable hφ hT z z', by simp]
  · simp

end Shift

end Pke.IndependentFactors
