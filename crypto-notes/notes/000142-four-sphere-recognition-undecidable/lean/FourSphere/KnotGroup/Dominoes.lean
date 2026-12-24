import FourSphere.KnotGroup.Presentation
import FourSphere.KnotGroup.Trefoils

/-!
# The blocks of `Π` stand like dominoes

This is the shape of Definition 4.2 that the topology uses (Proposition 7.2). Starting from `Z`, each coupled block is
joined by one relation, which kills its meridian once `Z` is gone. Finally the switch is joined by the long relation,
which kills the meridian of `Z` once the switch is gone, whatever the word `g` is.
-/
namespace FourSphere

open Monoid Monoid.Coprod Function

variable {G K : Type} [Group G] [Group K] {m : ℕ} (p : Parameters m)

theorem BlockGroup.hom_ext {n : ℕ} {φ ψ : BlockGroup n →* K} (hμ : φ (μ n) = ψ (μ n))
    (hy : φ (dial n 0) = ψ (dial n 0)) : φ = ψ :=
  MonoidHom.ext (generated (φ.eqLocus ψ) hμ hy)

namespace Blocks

/-- The homomorphism `φ` takes `r`, the dial `Z` and the dials of the list `l` to their namesakes. -/
def Maps (l : List (Block m)) (φ : G →* K) (c : Blocks m G) (c' : Blocks m K) : Prop :=
  φ c.r = c'.r ∧ ∀ J ∈ Block.Z :: l, ∀ i, φ (c.dial J i) = c'.dial J i

theorem Maps.meridian {l : List (Block m)} {φ : G →* K} {c : Blocks m G} {c' : Blocks m K} (h : Maps l φ c c')
    {J : Block m} (ne : J ≠ .V) : φ (c.meridian J) = c'.meridian J := by
  cases J <;> simp [Blocks.meridian, s, σ, x, letter, h.1, h.2 .Z] at ne ⊢

/-- The group `G` is presented by the block `Z` and the blocks of the list `l`, coupled to `Z`. -/
structure Presents (c : Blocks m G) (l : List (Block m)) : Prop where
  block : ∀ J ∈ Block.Z :: l, IsBlock (p.period J) (c.dial J) (c.meridian J)
  exists_hom : ∀ {K : Type} [Group K] (c' : Blocks m K),
    (∀ J ∈ Block.Z :: l, IsBlock (p.period J) (c'.dial J) (c'.meridian J)) → ∃ φ, Maps l φ c c'
  hom_ext : ∀ {K : Type} [Group K] (φ ψ : G →* K), Maps l φ c (c.map ψ) → φ = ψ

/-- Coupling one more block. -/
theorem Presents.cons {c : Blocks m G} {l : List (Block m)} (h : c.Presents p l) {J : Block m}
    (coupled : ∀ J' ∈ Block.Z :: J :: l, J' ≠ .V) (new : J ∉ Block.Z :: l) {f : G ∗ BlockGroup (p.period J) →* K}
    (quot : IsQuotientBy f {inr (BlockGroup.μ _) * (inl (c.meridian J))⁻¹}) :
    ∃ d : Blocks m K, f (inl c.r) = d.r ∧ d.Presents p (J :: l) := by
  classical
  obtain ⟨d, old, dial⟩ : ∃ d, Maps l (f.comp inl) c d ∧ d.dial J = fun i => f (inr (BlockGroup.dial _ i)) :=
    ⟨⟨update (fun J i => f (inl (c.dial J i))) J fun i => f (inr (BlockGroup.dial _ i)), f (inl c.r), 1⟩,
      ⟨rfl, fun J' mem i => by simp [update_of_ne (ne_of_mem_of_not_mem mem new)]⟩, by simp⟩
  have split {P : Block m → Prop} : (∀ J' ∈ Block.Z :: J :: l, P J') ↔ P J ∧ ∀ J' ∈ Block.Z :: l, P J' := by
    simp only [List.forall_mem_cons, and_left_comm]
  obtain ⟨ne, coupled⟩ := split.1 coupled
  have meridian : f (inr (BlockGroup.μ _)) = d.meridian J := by
    simpa [mul_inv_eq_one, ← old.meridian ne] using quot.eq_one rfl
  refine ⟨d, old.1, split.2 ⟨?_, fun J' mem => ?_⟩, fun c' blocks => ?_, fun φ ψ maps => ?_⟩
  · exact dial ▸ meridian ▸ (BlockGroup.isBlock _).map (f.comp inr)
  · exact funext (old.2 J' mem) ▸ old.meridian (coupled J' mem) ▸ (h.block J' mem).map _
  · obtain ⟨φ, maps⟩ := h.exists_hom c' (split.1 blocks).2
    obtain ⟨ψ, hμ, ha⟩ := (split.1 blocks).1.exists_hom
    obtain ⟨χ, eq⟩ := quot.exists_lift (Coprod.lift φ ψ) (by simp [hμ, maps.meridian ne])
    exact ⟨χ, by simp [← old.1, eq, maps.1],
      split.2 ⟨by simp [dial, eq, ha], fun J' mem i => by simp [← old.2 J' mem, eq, maps.2 J' mem]⟩⟩
  · obtain ⟨last, rest⟩ := split.1 maps.2
    refine (MonoidHom.cancel_right quot.surjective).1 (Coprod.hom_ext ?_ ?_)
    · exact h.hom_ext (φ.comp (f.comp inl)) (ψ.comp (f.comp inl))
        ⟨show φ _ = ψ _ from old.1 ▸ maps.1, fun J' mem i => show φ _ = ψ _ from old.2 J' mem i ▸ rest J' mem i⟩
    · exact BlockGroup.hom_ext (φ := φ.comp (f.comp inr)) (ψ := ψ.comp (f.comp inr))
        (by simp [meridian, maps.meridian ne, d.map_meridian ψ]) (by simpa [dial, map] using last 0)

end Blocks

/-- The coupled blocks form a row of dominoes, whose meridian is `r`. -/
theorem exists_coupled (l : List (Block m)) (coupled : ∀ J ∈ Block.Z :: l, J ≠ .V) :
    ∃ (G : Type) (_ : Group G) (c : Blocks m G), Dominoes G c.r ∧ c.Presents p l := by
  induction l with
  | nil =>
    refine ⟨_, _, ⟨fun _ => BlockGroup.dial (p.period .Z), BlockGroup.μ _, 1⟩, .block _,
      List.forall_mem_singleton.2 (BlockGroup.isBlock _), fun c' blocks => ?_,
      fun φ ψ maps => BlockGroup.hom_ext maps.1 (maps.2 .Z (by simp) 0)⟩
    exact (blocks .Z (by simp)).exists_hom.imp fun φ h => ⟨h.1, List.forall_mem_singleton.2 h.2⟩
  | cons J l ih =>
    obtain ⟨G, _, c, dominoes, presents⟩ := ih (by grind)
    by_cases mem : J ∈ Block.Z :: l
    · have same (J') : J' ∈ Block.Z :: J :: l ↔ J' ∈ Block.Z :: l := by grind
      refine ⟨G, _, c, dominoes, ?_, ?_, ?_⟩ <;> simp only [Blocks.Maps, same]
      exacts [presents.block, presents.exists_hom, presents.hom_ext]
    obtain ⟨d, eq, presents⟩ := presents.cons p coupled mem (.mk' _)
    exact ⟨_, _, d, eq ▸ dominoes.join (.block _) (by simp) (.mk' _), presents⟩

/-- **The group `Π` is a row of dominoes, and the switch is the first.** -/
theorem KnotGroup.dominoes : Dominoes (KnotGroup p) (blocks p).μV := by
  obtain ⟨l, mem⟩ : ∃ l : List (Block m), ∀ J, J ∈ Block.Z :: l ↔ J ≠ .V :=
    ⟨(Finset.univ.erase .V).toList, by simp⟩
  obtain ⟨G, _, c, dominoes, presents⟩ := exists_coupled p l fun J => (mem J).1
  have word {K : Type} [Group K] {φ : G →* K} {c'} (maps : Blocks.Maps l φ c c') : φ (c.g p) = c'.g p := by
    have := Blocks.MapsEncoding.P p ⟨maps.1, fun J ne _ => maps.2 J ((mem J).2 ne)⟩
    simp [Blocks.g, Blocks.y, this, maps.1, maps.2 .C ((mem _).2 nofun)]
  obtain ⟨φ, hμ, ha⟩ := ((relations p).block .V).exists_hom
  obtain ⟨ψ, maps⟩ := presents.exists_hom (blocks p) fun J _ => (relations p).block J
  let v : BlockGroup (p.period .V) ∗ G := inl (letter (BlockGroup.dial _))
  suffices quot : IsQuotientBy (Coprod.lift φ ψ) {inr c.r * (v * v ^ᶜ inr (c.g p))⁻¹} by
    have := (Dominoes.block _).join dominoes (by simp [v]) quot
    rwa [lift_apply_inl, hμ] at this
  refine .of_universal (generated p (MonoidHom.range _) (fun J i => ?_) ⟨inr c.r, by simp [maps.1]⟩
    ⟨inl (BlockGroup.μ _), (lift_apply_inl ..).trans hμ⟩) ?_ fun K _ f kills => ?_
  · obtain rfl | ne := eq_or_ne J .V
    exacts [⟨inl _, (lift_apply_inl ..).trans (ha i)⟩, ⟨inr _, (lift_apply_inr ..).trans (maps.2 J ((mem J).2 ne) i)⟩]
  · rintro _ rfl
    simp only [map_mul_inv, mul_inv_eq_one]
    simp only [map_mul, map_conjBy, v, lift_apply_inl, lift_apply_inr, word maps, maps.1, map_letter φ, ha]
    exact (relations p).long
  -- In any group where the last relator holds, all the relations of `Π` hold.
  let d : Blocks m K := ⟨fun | .V, i => f (inl (BlockGroup.dial _ i)) | J, i => f (inr (c.dial J i)),
    f (inr c.r), f (inl (BlockGroup.μ _))⟩
  have rest : Blocks.Maps l (f.comp inr) c d := ⟨rfl, fun J h => by cases J <;> simp [d, mem] at h ⊢⟩
  have R : d.Relations p := by
    refine ⟨fun J => ?_, ?_⟩
    · obtain rfl | ne := eq_or_ne J .V
      · exact (BlockGroup.isBlock _).map (f.comp inl)
      · exact funext (rest.2 J ((mem J).2 ne)) ▸ rest.meridian ne ▸ (presents.block J ((mem J).2 ne)).map _
    · have := kills _ rfl
      rwa [map_mul_inv, mul_inv_eq_one, map_mul, map_conjBy, show f (inr (c.g p)) = _ from word rest,
        show f v = d.x .V from map_letter (f.comp inl) _] at this
  obtain ⟨χ, eq⟩ := exists_hom p R
  have dial (J i) : χ ((blocks p).dial J i) = d.dial J i := congrArg (·.dial J i) eq
  refine ⟨χ, DFunLike.congr_fun (Coprod.hom_ext (f := χ.comp (Coprod.lift φ ψ)) ?_ ?_)⟩
  · exact BlockGroup.hom_ext (φ := χ.comp φ) (ψ := f.comp inl) ((congrArg χ hμ).trans (congrArg Blocks.μV eq))
      ((congrArg χ (ha 0)).trans (dial .V 0))
  · exact presents.hom_ext (χ.comp ψ) (f.comp inr) ⟨(congrArg χ maps.1).trans (congrArg Blocks.r eq),
      fun J h i => (congrArg χ (maps.2 J h i)).trans ((dial J i).trans (rest.2 J h i).symm)⟩

end FourSphere
