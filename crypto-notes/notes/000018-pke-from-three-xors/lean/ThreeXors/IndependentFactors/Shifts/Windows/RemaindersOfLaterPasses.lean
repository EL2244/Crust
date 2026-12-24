import ThreeXors.IndependentFactors.Shifts.Reduction.TagsOfWires
import ThreeXors.IndependentFactors.Shifts.Windows.CriteriaForCancelling
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderLiteralsAndGrids

/-! # The remainders of the later passes

The case i ≥ 1 of Lemma 26.64. The next carrier is the remainder grid with the new term pushed onto it. It need not fit
the old reference label. But the new term has colors that neither the grid nor the tags of the unknown use, so all three
fit some other reference label. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable {S : Engine} {u : S.Us} {Z K : Finset S.X} {x : S.GridOf} {θ : S.LitSet} {g : ℕ} {π : Payee S.toSetting}

/-- The next term of a remainder grid gets the index of the present pass, or 1 at pass 0. -/
private theorem hull_next_eq (hx : S.Hull u.1 Z K x) : x.next u.1.chain = max u.1.pass 1 := by
  obtain le | lt := le_or_gt u.1.pass 1
  exacts [(hx.early le).next.trans (max_eq_right le).symm, (hx.late lt).1.next.trans (max_eq_left lt.le).symm]

/-- A remainder grid does not use the present color, nor in the passes 0 and 1 the colors of the tracks above. -/
private theorem hull_not_uses (hx : S.Hull u.1 Z K x) {f q}
    (h : f = u.1.chain ∧ q = max u.1.pass 1 ∨ u.1.pass ≤ 1 ∧ f.Above u.1.chain) : ¬x.Uses f q := by
  obtain le | lt := le_or_gt u.1.pass 1
  · exact (hx.early le).not_uses (h.imp And.left And.right) q
  · obtain ⟨rfl, rfl⟩ := h.resolve_right (by omega)
    exact (hx.late lt).1.not_uses (le_max_left ..)

/-- Remainder literals lie in the pool of the next term. -/
private theorem allowed_of_remainderLit (hg : g = 0 ∨ u.1.chain = .inp ∧ g < u.1.pass) :
    S.RemainderLit u.1 g ≤ S.L.Allowed S.me u.1.chain (max u.1.pass 1) g := by
  rintro l (⟨le, above⟩ | new | mark)
  · exact .inr (.inl ⟨max_eq_right le, above⟩)
  · exact .inl new.1
  · obtain ⟨inp, lt⟩ := hg.resolve_left fun e => not_markOf_zero (e ▸ mark)
    have col := litColor_of_markOf mark
    obtain ⟨i, hi, e, rfl⟩ := mark
    exact .inr (.inr ⟨by omega, inp, S.good.painted.mark i hi, col⟩)

/-- Some label fits both the pushed grid and the tags of the unknown. -/
private theorem exists_label_fits_push (hx : S.Hull u.1 Z K x) (hπ : S.NextUnknown u.1 π) {c}
    (hθ : Fresh (S.RemainderLit u.1 g) c θ) (hg : g = 0 ∨ u.1.chain = .inp ∧ g < u.1.pass) :
    ∃ ω, S.L.Fits S.me ω (x.push u.1.chain θ g) ∧ ∀ a, S.L.Fits S.me ω (S.unknownTag π a) := by
  -- The part τ of θ that the label must satisfy has the present color or, in the passes 0 and 1, colors of the tracks
  -- above.
  let τ := S.L.posOf S.me u.1.chain (max u.1.pass 1) θ
  have col (l) (hl : l ∈ τ) : (∃ ν, l = .node ν) ∨ ∃ f q, S.L.litColor l = some (S.me, f, q) ∧
      (f = u.1.chain ∧ q = max u.1.pass 1 ∨ u.1.pass ≤ 1 ∧ f.Above u.1.chain) := by
    obtain ⟨hl, pos⟩ := Palette.mem_posOf.1 hl
    refine (hθ.mem l hl).imp_right ?_
    rintro (⟨le, f, q, above, col⟩ | new | mark)
    · exact ⟨f, q, col, .inr ⟨le, above⟩⟩
    · exact ⟨_, _, new.1, .inl ⟨rfl, rfl⟩⟩
    · refine ⟨_, _, pos.resolve_left fun one => not_markOf_zero (l := l) ?_, .inl ⟨rfl, rfl⟩⟩
      rwa [show g = 0 by omega] at mark
  -- Neither x nor the tags use these colors.
  have fresh {y : S.GridOf} (h : ∀ f q, f = u.1.chain ∧ q = max u.1.pass 1 ∨ u.1.pass ≤ 1 ∧ f.Above u.1.chain →
      ¬y.Uses f q) : Fresh (S.L.Unused S.me y) c τ :=
    { hθ.subset Palette.posOf_subset with
      mem := fun l hl => (col l hl).imp_right fun ⟨f, q, e, hf⟩ => ⟨f, q, e, h f q hf⟩ }
  have tag (a) := S.tagOf_unknownTag hπ.pay a
  have fit (a) := (hπ.tagged a).1.2
  have old := noClash_union.1 (hx.valid.noClash_union hx.fits.2 (fresh fun _ _ => hull_not_uses hx))
  have tags (a) := noClash_union.1 ((tag a).valid.noClash_union (fit a)
    (fresh fun _ _ h => (tag a).not_uses_of_near (h.imp And.left And.right)))
  -- The three grids fit one label already, so some label satisfies τ as well.
  obtain ⟨ω, hω⟩ := noClash_iff_exists_label.1 (noClash_union.2 ⟨old.1,
    ((hx.fits.2.merge (fit false)).merge (fit true)).noClash, fun l hl l' hl' => by
      simp only [Palette.pos_merge, mem_union] at hl'
      exact hl'.elim (·.elim (old.2.2 l hl l') ((tags false).2.2 l hl l')) ((tags true).2.2 l hl l')⟩)
  obtain ⟨⟨fx, f₀⟩, f₁⟩ := (Palette.fits_merge.1 fun l hl => hω l (mem_union_right _ hl)).imp_left Palette.fits_merge.1
  exact ⟨ω, fx.push fun l hl => hω l (mem_union_left _ (by rwa [hull_next_eq hx] at hl)),
    fun a => by cases a <;> assumption⟩

/-- So the pushed grid is a content of the next pass that is compatible with the unknown. -/
private theorem laterSite_push (pos : u.1.pass ≠ 0) (hx : S.Hull u.1 Z K x) (hπ : S.NextUnknown u.1 π)
    (hθ : Fresh (S.RemainderLit u.1 g) (S.wB (u.1.pass + 1)) θ) (hg : g = 0 ∨ u.1.chain = .inp ∧ g < u.1.pass) {μ g'}
    (hg' : g' = 0 ∨ u.1.chain = .inp ∧ g' < max (u.1.pass + 1) 2) (hμ : Fresh (S.MarkOf g') (S.wB (u.1.pass + 1)) μ) :
    S.LaterSite (S.nextBin u π) (x.push u.1.chain θ g) μ := by
  have G := S.good.graded
  have pass := u.2.pass
  have next := hull_next_eq hx
  -- The pushed grid has the shape and the term width of the next pass.
  have len : (x.push u.1.chain θ g).ContentLen u.1.chain (u.1.pass + 1) := by
    obtain le | lt := le_or_gt u.1.pass 1
    exacts [(show u.1.pass + 1 = 2 by omega) ▸ (hx.early le).push (by omega), (hx.late lt).1.push]
  have valid : S.L.Valid S.me (S.wD u.1.chain (u.1.pass + 1)) (x.push u.1.chain θ g) :=
    hx.valid.push (by rw [Grid.next] at next; change _ ≤ S.R; omega)
      (next ▸ hθ.mono (allowed_of_remainderLit hg) (G.wB_le ..)) (hg.imp_right (.imp_right fun _ => by omega))
  -- It fits some label together with the two tags, and so some reference label.
  obtain ⟨ω, fx, tags⟩ := exists_label_fits_push hx hπ hθ hg
  obtain ⟨id, -, fits⟩ := Ledger.exists_fits G (G := {x.push u.1.chain θ g, S.unknownTag π false, S.unknownTag π true})
    (ω := ω) (card_le_three.trans (by decide))
    (by simp [valid.mono (G.wD_le_wt _ (Nat.succ_le_succ pass)), (S.tagOf_unknownTag hπ.pay _).valid])
    (by simp [fx, tags])
  exact ⟨u.2.stage, rfl, hπ.pay, valid.content len (G.wD_le_W _ (Nat.succ_le_succ pass)), valid,
    ⟨id, _, fits _ (by simp), fun a => ⟨fits _ (by cases a <;> simp [nextBin]), (hπ.tagged a).2⟩,
      fun q => (u.2.kind.dep q).2⟩,
    g', hg'.imp_right (.imp_right fun _ => by change _ < u.1.pass + 1; omega), hμ⟩

/-- The pushed grid lies inside the window of a remainder pair. -/
private theorem hull_push_subset (hx : S.Hull u.1 Z K x) : (x.push u.1.chain θ g).set S.σ ⊆ Z ∪ K ∩ S.σ.meet θ := by
  have cut := hx.cut
  obtain le | lt := le_or_gt u.1.pass 1
  · rw [Grid.set_push_of_len_le_two ((hx.early le).len_self.trans_le (Nat.zero_le _))]
    grind
  · have := (hx.late lt).2
    exact Grid.set_push_subset.trans (by grind)

/-- **Lemma 26.64 from pass 1 on.** An admitted polynomial on a reduced triple is cancellable at the next pass, by
Lemma 26.53. -/
theorem cancellable_after_later_pass (pos : u.1.pass ≠ 0) (hπ : S.NextUnknown u.1 π) {F G t}
    (h : S.ReducedTriple u.1 F G t) {f : S.P} (hf : f ∈ S.F.symbols.Mon F G {t}) (adm : f ∈ S.admitted u.1.next) :
    f ∈ S.cancellable (S.nextBin u π) := by
  obtain ⟨⟨Z, K, x, θ, g, μ, g', hx, hg, hθ, hg', hμ, hF, hG⟩, tidy⟩ := h
  -- The polynomial lies on the windows of the pushed grid and the mark term.
  have sub := (hull_push_subset hx (g := g)).trans hF
  have mem : f ∈ S.F.symbols.Mon ((x.push u.1.chain θ g).set S.σ)
      (((x.push u.1.chain θ g).drop u.1.chain).set S.σ ∩ S.σ.meet μ) {t} := by
    rw [Grid.drop_push]
    exact Symbols.Mon_mono sub (union_subset (sub.trans subset_union_left)
      ((inter_subset_inter_right hx.cut).trans hG)) subset_rfl hf
  -- Unless the passes are over, its multidegree is regular, and so it is open for the next pass.
  refine cancellable_of_laterSite (laterSite_push pos hx hπ hθ hg hg' hμ) mem (mem_admitted_congr adm rfl rfl rfl) ?_
  rintro le _ rfl
  have tidy := tidy le
  exact ⟨tidy.ne_zero, tidy.antichain, tidy.card_le, fun c hc => by
    rw [(tidy.next c hc).col le, max_eq_left (Nat.pos_of_ne_zero pos)]; rfl⟩

end Engine

end Pke.IndependentFactors.Shift
