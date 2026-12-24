import MappingClasses.Closed.Singular.Thurston.Limits
import MappingClasses.Closed.Singular.Tiling

/-!
# A leaf of the invariant lamination

We find a geodesic that crosses none of its images under the lifts of the powers of `f`. Let the curves `cₙ = fⁿ c` be
all different, and let a geodesic be a limit of their lifts. Take a second limit, of translates of that geodesic.
Arbitrarily many strands of some `cₙ` run beside the second geodesic. If it crossed its image under `fʳ`, then all those
strands would cross `cₙ₊ᵣ`. But `cₙ` and `cₙ₊ᵣ` cross only as often as `c₀` and `cᵣ` do.

The limits exist because the surface is compact. Having no metric, we say this as follows. There is a finite set of
points such that every chord has a *broad* translate, one with two of these points on each side. Broad chords cannot
shrink to a point.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {ι β : Type*} [LinearOrder β] {G : Subgroup (Perm β)} {Tile : β → β → β → Prop} {K : ℕ} {S : Set β}
  {p q w x y z : β}

/-- A member of `G` fixes `p`, and drives all points out of an arc that begins there. -/
def Repels (G : Subgroup (Perm β)) (p : β) : Prop := ∃ P ∈ G, P p = p ∧ ∃ b ≠ p, ∀ v, ∃ n : ℕ, ¬ Ccw p ((P ^ n) v) b

/-- The closed arc from `u` to `v` contains two points of `S`. -/
def Spans (S : Set β) (u v : β) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ Ccw v a u ∧ ¬ Ccw v b u

/-- Each side of the chord contains two points of `S`. If `S` is finite, these chords form a compact set. -/
def Broad (S : Set β) (u v : β) : Prop := u ≠ v ∧ Spans S u v ∧ Spans S v u

/-- The curve under the chord from `u n` to `v n` crosses its image under `g` at most `M` times, for some `M` that does
not depend on `n`. The set `R` lists the crossings along one lift of the image, up to the stabilizer of that lift. -/
def FewCrossings (G : Subgroup (Perm β)) (g : Perm β) (u v : ℕ → β) : Prop :=
  ∃ M, ∀ n, ∀ δ ∈ G, ∃ R : Finset β, R.card ≤ M ∧ ∀ γ ∈ G, Linked (γ (u n)) (γ (v n)) (g (δ (u n))) (g (δ (v n))) →
    ∃ ε ∈ G, ε (g (δ (u n))) = g (δ (u n)) ∧ ε (g (δ (v n))) = g (δ (v n)) ∧ ε (γ (u n)) ∈ R

variable [CompactCircle β]

/-- A limit of broad chords has two different ends. -/
theorem ne_of_broad {F : Filter ι} [F.NeBot] {u v : ι → β} (finite : S.Finite) (hu : Converges F u x)
    (hv : Converges F v y) (broad : ∀ i, Broad S (u i) (v i)) : x ≠ y := by
  rintro rfl
  obtain ⟨a, b, around, alone⟩ := exists_isolating x finite
  obtain ⟨i, near⟩ := ((hu a b around).and (hv a b around)).exists
  have narrow {u v : β} (near : Ccw a u b ∧ Ccw a v b) : Spans S u v → ¬ Ccw a u v :=
    fun ⟨c, hc, d, hd, ne, h, h'⟩ lt =>
    have eq {c : β} (hc : c ∈ S) (h : ¬ Ccw v c u) : c = x := (alone c hc).resolve_right (by by_picture [near, lt, h])
    ne ((eq hc h).trans (eq hd h').symm)
  by_picture [near, (broad i).1, narrow near (broad i).2.1, narrow near.symm (broad i).2.2]

/-- A chord that cuts off a corner of a tile becomes broad when we zoom in on that corner. -/
theorem Repels.exists_broad (h : Repels G p) (keeps : ∀ γ ∈ G, PreservesOrder γ) (ne : q ≠ w) :
    ∃ S : Set β, S.Finite ∧ p ∈ S ∧
      ∀ u v, u ≠ v → OnArc u v p → ¬ Ccw u q v → ¬ Ccw u w v → ∃ γ ∈ G, γ p = p ∧ Broad S (γ u) (γ v) := by
  obtain ⟨P, hP, fixed, b, bp, leaves⟩ := h
  obtain ⟨a, ha⟩ := CompactCircle.dense bp
  refine ⟨{p, q, w, a, b, P a, P b}, Set.toFinite _, by simp, fun u v uv hp hq hw => ?_⟩
  have outer : Spans {p, q, w, a, b, P a, P b} v u := ⟨q, by simp, w, by simp, ne, hq, hw⟩
  obtain ⟨n, out⟩ := leaves v
  clear hq hw
  induction n using Nat.strong_induction_on generalizing u v with | _ n ih
  by_cases both : Ccw v a u ∧ Ccw v b u
  · obtain _ | n := n
    · exact (out (show Ccw p v b by by_picture [hp, both.2])).elim
    obtain ⟨γ, hγ, fixed', broad⟩ := ih n n.lt_succ_self (P u) (P v) (P.injective.ne uv)
      (fixed ▸ hp.imp (congrArg P) (keeps P hP ·))
      ⟨P b, by simp, P a, by simp, P.injective.ne ha.ne₁₂, (keeps P hP both.2).rotate.rotate.asymm,
        (keeps P hP both.1).rotate.rotate.asymm⟩ (by rwa [pow_succ] at out)
    exact ⟨γ * P, G.mul_mem hγ hP, by rw [Perm.mul_apply, fixed, fixed'], broad⟩
  · refine ⟨1, G.one_mem, rfl, uv, ?_, outer⟩
    obtain h | h := not_and_or.1 both
    · exact ⟨a, by simp, p, by simp, ha.ne₂₃, h, show ¬ Ccw v p u by by_picture [hp]⟩
    · exact ⟨b, by simp, p, by simp, bp, h, show ¬ Ccw v p u by by_picture [hp]⟩

namespace IsTiling

variable (t : IsTiling G Tile K)
include t

/-- The surface is compact: a chord that cuts off a corner of a tile has a broad translate. -/
theorem exists_broad (repels : ∀ p, Corner Tile p → Repels G p) : ∃ S : Set β, S.Finite ∧
    ∀ {p q w}, Tile p q w → ∀ u v, u ≠ v ∧ OnArc u v p ∧ ¬ Ccw u q v ∧ ¬ Ccw u w v →
      ∃ γ ∈ G, γ p ∈ S ∧ Broad S (γ u) (γ v) := by
  obtain ⟨F, -, all⟩ := t.few
  choose! S finite mem zoom using fun (r : β × β × β) (h : Tile r.1 r.2.1 r.2.2) =>
    (repels _ ⟨_, _, h⟩).exists_broad t.preservesOrder (t.ccw h).ne₂₃
  refine ⟨⋃ r ∈ {r | r ∈ F ∧ Tile r.1 r.2.1 r.2.2}, S r,
    (F.finite_toSet.subset fun _ => And.left).biUnion fun r h => finite r h.2, fun {p q w} tile u v h => ?_⟩
  obtain ⟨γ, hγ, listed⟩ := all p q w tile
  have keeps := t.preservesOrder γ hγ
  have sub : S (γ p, γ q, γ w) ⊆ ⋃ r ∈ {r | r ∈ F ∧ Tile r.1 r.2.1 r.2.2}, S r := fun _ h =>
    Set.mem_biUnion (x := (γ p, γ q, γ w)) ⟨listed, t.map hγ tile⟩ h
  obtain ⟨δ, hδ, fixed, ne, ⟨a, ha, b, hb, inner⟩, c, hc, d, hd, outer⟩ :=
    zoom (γ p, γ q, γ w) (t.map hγ tile) (γ u) (γ v)
    (γ.injective.ne h.1) (h.2.1.imp (congrArg γ) (keeps ·)) (mt keeps.ccw_iff.1 h.2.2.1) (mt keeps.ccw_iff.1 h.2.2.2)
  exact ⟨δ * γ, G.mul_mem hδ hγ, by rw [Perm.mul_apply, fixed]; exact sub (mem _ (t.map hγ tile)), ne,
    ⟨a, sub ha, b, sub hb, inner⟩, c, sub hc, d, sub hd, outer⟩

/-- A point that is not a corner is cut off by arbitrarily small leaves. -/
theorem exists_small_tile (hx : ¬ Corner Tile x) (finite : S.Finite) :
    ∃ a b c, Tile a b c ∧ Ccw a x b ∧ ∀ s ∈ S, s = x ∨ Ccw b s a := by
  obtain ⟨p, q, around, alone⟩ := exists_isolating x finite
  obtain ⟨a, b, c, h⟩ := t.exists_median around
  have ne : b ≠ x := fun e => hx (e ▸ ⟨_, _, t.rotate h.tile⟩)
  exact ⟨a, b, c, h.tile, by by_picture [around, h.fst, h.snd, ne], fun s hs => by
    by_picture [around, h.fst, h.snd, alone s hs]⟩

/-- A geodesic that does not end at a corner keeps returning to a compact set. -/
theorem infinite_broad (repels : ∀ p, Corner Tile p → Repels G p) (hx : ¬ Corner Tile x) (ne : x ≠ y) :
    ∃ S : Set β, S.Finite ∧ {γ | γ ∈ G ∧ Broad S (γ x) (γ y)}.Infinite := by
  obtain ⟨S, finite, zoom⟩ := t.exists_broad repels
  refine ⟨S, finite, fun few => ?_⟩
  obtain ⟨a, b, c, tile, around, alone⟩ := t.exists_small_tile hx ((few.biUnion fun γ _ => finite.image ⇑γ⁻¹).insert y)
  have seen {γ : Perm β} {p : β} (hγ : γ ∈ G) (mem : γ p ∈ S) (broad : Broad S (γ x) (γ y)) : p = x ∨ Ccw b p a :=
    alone p (.inr (Set.mem_biUnion (x := γ) ⟨hγ, broad⟩ ⟨_, mem, by simp⟩))
  have hy := (alone y (.inl rfl)).resolve_left ne.symm
  by_cases turn : Ccw x c y
  · obtain ⟨γ, hγ, mem, broad⟩ := zoom tile y x (by by_picture [around, hy, turn])
    by_picture [around, seen hγ mem ⟨broad.1.symm, broad.2.symm⟩]
  · obtain ⟨γ, hγ, mem, broad⟩ := zoom (t.rotate tile) x y (by by_picture [around, hy, turn])
    by_picture [around, seen hγ mem broad]

/-- A small arc around `x` is disjoint from its image under every non-trivial deck transformation whose two fixed points
lie outside it. -/
theorem exists_wandering (hx : ¬ Corner Tile x) (hy : y ≠ x) (hz : z ≠ x) : ∃ a b, Ccw a x b ∧ Ccw b y a ∧ Ccw b z a ∧
    ∀ γ ∈ G, ∀ y z, y ≠ z → Ccw b y a → Ccw b z a → γ y = y → γ z = z → ∀ p, Ccw a p b → Ccw a (γ p) b → γ = 1 := by
  obtain ⟨a, b, c, tile, around, alone⟩ := t.exists_small_tile hx (Set.toFinite {y, z})
  refine ⟨a, b, around, (alone y (by simp)).resolve_left hy, (alone z (by simp)).resolve_left hz,
    fun γ hγ y z ne hy hz fy fz p hp hp' => by_contra fun nontrivial => ?_⟩
  have keeps := t.preservesOrder γ hγ
  have moves (w : β) (hw : ¬ Ccw b w a) : γ w ≠ w := fun fw => nontrivial <|
    (show Ccw y z w ∨ Ccw z y w by by_picture [ne, hy, hz, hw]).elim (t.eq_one_of_fixes hγ · fy fz fw)
      (t.eq_one_of_fixes hγ · fz fy fw)
  by_picture [hy, hp', fy ▸ keeps hy, keeps hp, ccw_apply_iff_of_not_fixed keeps fy hy.rotate moves,
    moves a not_ccw_self_right, moves b not_ccw_self_left, t.not_linked tile (t.map hγ tile)]

end IsTiling

/-- Let the chords from `u n` to `v n` lie over different curves. Then there is a geodesic that does not cross its image
under any `g` for which these curves cross their images boundedly often. The first hypothesis lets us change the tiling,
so that a given point is not a corner. -/
theorem exists_leaf {u v : ℕ → β}
    (tilings : ∀ x, ∃ Tile, IsTiling G Tile K ∧ (∀ p, Corner Tile p → Repels G p) ∧ ¬ Corner Tile x)
    (ne : ∀ n, u n ≠ v n) (distinct : ∀ γ ∈ G, ∀ m n, γ (u m) = u n → m = n) :
    ∃ x y : β, x ≠ y ∧ ∀ g : Perm β, PreservesOrder g → FewCrossings G g u v → ¬ Linked x y (g x) (g y) := by
  -- A limit of lifts of the curves.
  obtain ⟨_, t, repels, -⟩ := tilings (u 0)
  obtain ⟨S, finite, zoom⟩ := t.exists_broad repels
  have lifts (n : ℕ) : ∃ γ ∈ G, Broad S (γ (u n)) (γ (v n)) := by
    obtain ⟨z, hz⟩ := CompactCircle.dense (ne n).symm
    obtain ⟨a, b, c, h⟩ := t.exists_median hz.rotate.rotate
    exact (zoom h.tile (u n) (v n) (by by_picture [hz, h.fst, h.snd, h.trd])).imp fun _ h => ⟨h.1, h.2.2⟩
  choose σ hσ broad using lifts
  obtain ⟨F, le, _, p, q, hp, hq⟩ := exists_converges₂ cofinite (fun n => σ n (u n)) fun n => σ n (v n)
  have moved {γ : Perm β} (hγ : γ ∈ G) (nontrivial : γ ≠ 1) : ∀ᶠ n in F, γ (σ n (u n)) ≠ σ n (u n) := by
    refine le (eventually_cofinite.2 (by_contra fun infinite => nontrivial ?_))
    let e := Set.Infinite.natEmbedding _ infinite
    have fixed (i : ℕ) := not_not.1 (e i).2
    have apart {i j : ℕ} (ne : i ≠ j) : σ (e i) (u (e i)) ≠ σ (e j) (u (e j)) := fun eq => ne <| e.injective <|
      Subtype.ext (distinct _ (G.mul_mem (G.inv_mem (hσ (e j))) (hσ (e i))) _ _ (by simp [eq]))
    obtain o | o := ccw_or_ccw (apart (i := 0) (j := 1) (by omega)) (apart (j := 2) (by omega)) (apart (by omega)) <;>
      exact t.eq_one_of_fixes hγ o (fixed _) (fixed _) (fixed _)
  -- A limit of its translates.
  obtain ⟨_, t', repels', not_corner⟩ := tilings p
  obtain ⟨S', finite', infinite⟩ := t'.infinite_broad repels' not_corner (ne_of_broad finite hp hq broad)
  obtain ⟨γ, injective, hγ⟩ : ∃ γ : ℕ → Perm β, Function.Injective γ ∧ ∀ k, γ k ∈ G ∧ Broad S' (γ k p) (γ k q) :=
    ⟨fun k => infinite.natEmbedding _ k, Subtype.val_injective.comp (infinite.natEmbedding _).injective,
      fun k => (infinite.natEmbedding _ k).2⟩
  obtain ⟨F', le', _, x, y, hx, hy⟩ := exists_converges₂ cofinite (γ · p) (γ · q)
  refine ⟨x, y, ne_of_broad finite' hx hy fun k => (hγ k).2, fun g hg ⟨M, few⟩ linked => ?_⟩
  -- If it crosses its image, then many translates of the first limit cross the image of one of them.
  have keeps (k : ℕ) := t.preservesOrder _ (hγ k).1
  obtain ⟨j, linked⟩ := (converges_const.linked converges_const (hx.map hg) (hy.map hg) linked).exists
  obtain ⟨_, t'', -, not_corner⟩ := tilings x
  obtain ⟨a, b, around, far, far', wandering⟩ := t''.exists_wandering (y := g (γ j p)) (z := g (γ j q)) not_corner
    (by by_picture [linked]) (by by_picture [linked])
  obtain ⟨E, near, card⟩ := (frequently_cofinite_iff_infinite.1 (((hx a b around).and
    (hx.linked hy converges_const converges_const linked)).frequently.filter_mono le')).exists_subset_card_eq (M + 1)
  -- The same is then true of one of the curves.
  have hp' := (hp.map (keeps j)).map hg
  have hq' := (hq.map (keeps j)).map hg
  have strands := (eventually_all_finset E).2 fun k hk => (hp.map (keeps k) a b (near hk).1).and
    (((hp.map (keeps k)).linked (hq.map (keeps k)) hp' hq' (near hk).2).and <|
      (eventually_all_finset E).2 fun l _ => eventually_imp_distrib_left.2 fun ne : l ≠ k =>
        moved (G.mul_mem (G.inv_mem (hγ l).1) (hγ k).1) (mt inv_mul_eq_one.1 (injective.ne ne)))
  obtain ⟨n, far, far', strands⟩ := ((hp' b a far).and ((hq' b a far').and strands)).exists
  -- Two of these `M + 1` strands give the same crossing of the curves. But they end in an arc that is too small for
  -- this.
  obtain ⟨R, small, all⟩ := few n _ (G.mul_mem (hγ j).1 (hσ n))
  choose! ε hε fixes fixes' mem using fun k hk => all _ (G.mul_mem (hγ k).1 (hσ n)) (strands k hk).2.1
  obtain ⟨k, hk, l, hl, kl, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (show R.card < E.card by omega) mem
  have one := wandering _ (G.mul_mem (G.inv_mem (hε l hl)) (hε k hk)) _ _ (strands k hk).2.1.ne_right far far'
    (Perm.inv_eq_iff_eq.2 ((fixes k hk).trans (fixes l hl).symm))
    (Perm.inv_eq_iff_eq.2 ((fixes' k hk).trans (fixes' l hl).symm)) _ (strands k hk).1
    (by simp only [Perm.mul_apply] at same; simpa [same] using (strands l hl).1)
  rw [inv_mul_eq_one.1 one] at same
  exact (strands k hk).2.2 l hl kl.symm (Perm.inv_eq_iff_eq.2 ((ε k).injective same))

end MappingClasses.Singular
