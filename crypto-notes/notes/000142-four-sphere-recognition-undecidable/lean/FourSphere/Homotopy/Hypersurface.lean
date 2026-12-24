import FourSphere.Homotopy.Equivalence
import FourSphere.Homotopy.Gluing

/-!
# The complement of the edge of a hypersurface

If a simply connected hypersurface lies flat in a simply connected space, then the complement of its edge has a cyclic group.
-/
noncomputable section

namespace FourSphere

open Set Filter Topology Holonomy

variable {E G : Type} [TopologicalSpace E] [Group G] {X B K : Set E}

/-- What holds of nearby points, and passes along chains, holds of all points of a connected set. -/
theorem _root_.IsPathConnected.eq_of_eventually {α : Type} {T : Set E} (h : IsPathConnected T) {f : E → α}
    (near : ∀ x ∈ T, ∀ᶠ y in 𝓝[T] x, f x = f y) {x y : E} (hx : x ∈ T) (hy : y ∈ T) : f x = f y :=
  h.isConnected.isPreconnected.induction₂' (fun x y => f x = f y)
    (fun x hx => (near x hx).mono fun _ e => ⟨e, e.symm⟩) (fun _ _ _ _ _ _ => Eq.trans) hx hy

/-- **Gluing germs.** The functions `a i` are seen from `O`, near the points of a simply connected set. If any two differ
there by a constant, then constants can be chosen that make them agree. -/
theorem exists_common_germ {ι : Type} {T O : Set E} {U : ι → Set E} (simple : IsSimplyConnected T)
    (isOpen : ∀ i, IsOpenIn (U i) T) (cover : ∀ z ∈ T, ∃ i, z ∈ U i) (connected : ∀ i, IsPathConnected (U i))
    (dense : ∀ z ∈ T, (𝓝[O] z).NeBot) {a : ι → E → G}
    (differ : ∀ i j, ∀ z ∈ U i ∩ U j, ∃ g, ∀ᶠ y in 𝓝[O] z, a i y = g * a j y) :
    ∃ s : ι → G, ∀ i j, ∀ z ∈ U i ∩ U j, ∀ᶠ y in 𝓝[O] z, s i * a i y = s j * a j y := by
  choose! g hg using differ
  have : Nonempty ι := simple.nonempty.elim fun z hz => (cover z hz).nonempty
  choose! index mem using cover
  have unique {i j z c} (hz : z ∈ U i ∩ U j) (h : ∀ᶠ y in 𝓝[O] z, a i y = c * a j y) : g i j z = c := by
    have := dense z ((isOpen i).subset hz.1)
    obtain ⟨y, e, e'⟩ := ((hg i j z hz).and h).exists
    exact mul_right_cancel (e.symm.trans e')
  have change {i j z} (hz : z ∈ U i ∩ U j) : g i (index z) z = g i j z * g j (index z) z := by
    have own := mem z ((isOpen i).subset hz.1)
    refine unique ⟨hz.1, own⟩ (((hg i j z hz).and (hg j _ z ⟨hz.2, own⟩)).mono fun y h => ?_)
    rw [h.1, h.2, mul_assoc]
  obtain ⟨m, hm⟩ := exists_of_potentials isOpen (fun z hz => ⟨_, mem z hz⟩) (fun i z => g i (index z) z) fun i j x hx => by
    obtain ⟨V, sub, hV, mem⟩ := mem_nhds_iff.1 (eventually_nhds_nhdsWithin.2 (hg i j x hx))
    exact ⟨V, hV, mem, fun y hy hy' => by simp [change hx, change hy', unique hy' (sub hy), mul_assoc]⟩
  obtain ⟨b, hb⟩ := simple.exists_potential m
  choose c hc using fun i => (connected i).nonempty
  have const {i z} (hz : z ∈ U i) : b (c i) * (g i (index (c i)) (c i))⁻¹ * g i (index z) z = b z := by
    let p := ((connected i).path ⟨_, hc i⟩ ⟨z, hz⟩).mono (isOpen i).subset
    rw [mul_assoc, ← hm i p fun t => ((connected i).path ⟨_, hc i⟩ ⟨z, hz⟩ t).2, hb, mul_inv_cancel_left]
  refine ⟨fun i => b (c i) * (g i (index (c i)) (c i))⁻¹, fun i j z hz => (hg i j z hz).mono fun y e => ?_⟩
  rw [e, ← mul_assoc]
  congr 1
  exact mul_right_cancel (b := g j (index z) z) (by rw [mul_assoc, ← change hz, const hz.1, const hz.2])

/-- A small neighbourhood `W` of a point `z` of `X`, in which the hypersurface `B` with the edge `K` looks flat. Away
from the edge it has two sides. -/
structure IsFlatNear (X B K : Set E) (z : E) (W : Set E) : Prop where
  isOpen : IsOpenIn W X
  mem : z ∈ W
  simple : IsSimplyConnected W
  off : z ∉ B → Disjoint W B
  edge : z ∈ K → IsSimplyConnected (W \ B) ∧ IsPathConnected (W ∩ (B \ K)) ∧ (𝓝[X \ B] z).NeBot
  inner : z ∈ B \ K → Disjoint W K ∧ IsPathConnected (W ∩ (B \ K)) ∧ ∃ s : E → ℤˣ,
    (∀ x ∈ W \ B, ∀ y ∈ W \ B, s x = s y ↔ JoinedIn (W \ B) x y) ∧ ∀ w ∈ W ∩ B, ∀ σ, ∃ᶠ y in 𝓝[X \ B] w, s y = σ

theorem IsOpenIn.eventually_mem {W S : Set E} {z : E} (hW : IsOpenIn W X) (hz : z ∈ W) (le : S ⊆ X) :
    ∀ᶠ y in 𝓝[S] z, y ∈ W := by
  obtain ⟨V, hV, rfl⟩ := hW
  exact inter_mem (nhdsWithin_le_nhds (hV.mem_nhds hz.1)) (mem_of_superset self_mem_nhdsWithin le)

theorem IsOpenIn.eventually_mem_diff {W : Set E} {z : E} (hW : IsOpenIn W X) (hz : z ∈ W) :
    ∀ᶠ y in 𝓝[X \ B] z, y ∈ W \ B :=
  (hW.eventually_mem hz sdiff_subset).and (mem_of_superset self_mem_nhdsWithin fun _ h => h.2)

namespace IsFlatNear

variable {z : E} {W : Set E} (h : IsFlatNear X B K z W)
include h

theorem subset (edge : K ⊆ B) (hz : z ∉ K) : W ⊆ X \ K := subset_sdiff.2 ⟨h.isOpen.subset, by
  by_cases hB : z ∈ B
  exacts [(h.inner ⟨hB, hz⟩).1, (h.off hB).mono_right edge]⟩

theorem isSimplyConnected_diff (hz : z ∉ B \ K) : IsSimplyConnected (W \ B) := by
  by_cases hK : z ∈ K
  exacts [(h.edge hK).1, (h.off fun hB => hz ⟨hB, hK⟩).sdiff_eq_left.symm ▸ h.simple]

theorem neBot : (𝓝[X \ B] z).NeBot := by
  by_cases hB : z ∈ B
  · by_cases hK : z ∈ K
    · exact (h.edge hK).2.2
    · obtain ⟨-, -, s, -, both⟩ := h.inner ⟨hB, hK⟩
      exact (frequently_true_iff_neBot _).1 ((both z ⟨h.mem, hB⟩ 1).mono fun _ _ => trivial)
  · exact nhdsWithin_neBot_of_mem ⟨h.isOpen.subset h.mem, hB⟩

end IsFlatNear

/-- The edge does not separate the space. -/
theorem isPathConnected_of_flat (hX : IsPathConnected X) (edge : K ⊆ B)
    (flat : ∀ z ∈ X, ∃ W, IsFlatNear X B K z W) : IsPathConnected (X \ K) := by
  let f (z : E) : Set E := {y | ∀ᶠ w in 𝓝[X \ B] z, JoinedIn (X \ K) w y}
  have near {z W} (h : IsFlatNear X B K z W) : ∃ w ∈ W \ B, (z ∉ K → JoinedIn (X \ K) w z) ∧
      ∀ z' ∈ W, f z' = {y | JoinedIn (X \ K) w y} := by
    have := h.neBot
    obtain ⟨w, hw⟩ := (h.isOpen.eventually_mem_diff (B := B) h.mem).exists
    have inside (hz : z ∉ K) {v} (hv : v ∈ W) := (h.simple.isPathConnected.joinedIn w hw.1 v hv).mono (h.subset edge hz)
    have joined {v} (hv : v ∈ W \ B) : JoinedIn (X \ K) w v := by
      by_cases hz : z ∈ K
      exacts [((h.edge hz).1.isPathConnected.joinedIn w hw v hv).mono (sdiff_subset_sdiff h.isOpen.subset edge), inside hz hv.1]
    refine ⟨w, hw, (inside · h.mem), fun z' hz' => Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · have := (flat z' (h.isOpen.subset hz')).choose_spec.neBot
      obtain ⟨v, hv, hy⟩ := ((h.isOpen.eventually_mem_diff hz').and hy).exists
      exact (joined hv).trans hy
    · exact (h.isOpen.eventually_mem_diff hz').mono fun v hv => (joined hv).symm.trans hy
  obtain ⟨z, hz⟩ := hX.nonempty
  obtain ⟨W, hW⟩ := flat z hz
  obtain ⟨w, hw, -, eq⟩ := near hW
  refine ⟨w, sdiff_subset_sdiff hW.isOpen.subset edge hw, fun y hy => ?_⟩
  obtain ⟨V, hV⟩ := flat y hy.1
  obtain ⟨v, -, joined, eq'⟩ := near hV
  refine ((eq z hW.mem).symm.trans ((hX.eq_of_eventually (f := f) (fun x hx => ?_) hz hy.1).trans (eq' y hV.mem))).superset
    (joined hy.2)
  obtain ⟨W, hW⟩ := flat x hx
  obtain ⟨w, -, -, eq⟩ := near hW
  exact (hW.isOpen.eventually_mem hW.mem Subset.rfl).mono fun y hy => (eq x hW.mem).trans (eq y hy).symm

/-- **The complement of the edge of a simply connected hypersurface has a cyclic group.** Cut along the hypersurface and
glue again with a twist that undoes the meridian. The result extends over the edge, so it is trivial. -/
theorem exists_zpowers_of_flat (hX : IsSimplyConnected X) (sub : B ⊆ X) (edge : K ⊆ B) (hK : IsPathConnected K)
    (hD : IsSimplyConnected (B \ K)) (flat : ∀ z ∈ X, ∀ N ∈ 𝓝 z, ∃ W ⊆ N, IsFlatNear X B K z W)
    (m : Holonomy (X \ K) G) : ∃ (h : G) (A : E → G), ∀ {x y : ↥(X \ K)} (p : Path x y),
      A x * m.hol p * (A y)⁻¹ ∈ Subgroup.zpowers h := by
  classical
  let Potential (a : E → G) (S : Set E) : Prop :=
    ∀ {x y : ↥(X \ K)} (p : Path x y), (∀ t, ↑(p t) ∈ S) → m.hol p = (a x)⁻¹ * a y
  have potential {S} (hS : IsSimplyConnected S) (le : S ⊆ X \ K) : ∃ a, Potential a S :=
    (hS.exists_potential (m.restrict le)).imp fun a ha x y p hp => ha _ _ (p.restrict hp)
  have ratio {a a' S S' T x y} (ha : Potential a S) (ha' : Potential a' S') (le : T ⊆ S ∩ S') (le' : T ⊆ X \ K)
      (joined : JoinedIn T x y) : a y = a x * (a' x)⁻¹ * a' y := by
    let p := joined.joined_subtype.somePath
    rw [mul_assoc, ← ha' (p.mono le') fun t => (le (p t).2).2, ha (p.mono le') fun t => (le (p t).2).1, mul_inv_cancel_left]
  have nhds := @IsOpenIn.eventually_mem E _ X
  have near := @IsOpenIn.eventually_mem_diff E _ X B
  have away {z W} (h : IsFlatNear X B K z W) := h.subset edge
  have whole := @IsFlatNear.isSimplyConnected_diff E _ X B K
  have small {W W' z} (hW : IsOpenIn W X) (hW' : IsOpenIn W' X) (hz : z ∈ W ∩ W') :
      ∃ V ⊆ W ∩ W', IsFlatNear X B K z V := by
    obtain ⟨O, hO, eq⟩ := hW.inter hW'
    obtain ⟨V, le, hV⟩ := flat z (hW.subset hz.1) O (hO.mem_nhds (eq.subset hz).1)
    exact ⟨V, eq ▸ subset_inter le hV.isOpen.subset, hV⟩
  choose! U _ hU using fun z hz => flat z hz univ univ_mem
  have cut {W} (hW : IsOpenIn W X) : W \ B ⊆ X \ K := sdiff_subset_sdiff hW.subset edge
  have dense (z) (hz : z ∈ X) := (hU z hz).neBot
  -- Along the hypersurface, potentials and sides can be chosen that fit together.
  obtain ⟨b, ε, hb, sides, both, fit⟩ : ∃ (b : ↥(B \ K) → E → G) (ε : ↥(B \ K) → E → ℤˣ), (∀ i, Potential (b i) (U i)) ∧
      (∀ i : ↥(B \ K), ∀ x ∈ U i \ B, ∀ y ∈ U i \ B, JoinedIn (U i \ B) x y → ε i x = ε i y) ∧
      (∀ i : ↥(B \ K), ∀ w ∈ U i ∩ B, ∀ σ, ∃ᶠ y in 𝓝[X \ B] w, ε i y = σ) ∧
      ∀ i j : ↥(B \ K), ∀ z ∈ U i ∩ U j ∩ B, ∀ᶠ y in 𝓝[X \ B] z, b i y = b j y ∧ ε i y = ε j y := by
    have hU (i : ↥(B \ K)) := hU i (sub i.2.1)
    choose b hb using fun i => potential (hU i).simple (away (hU i) i.2.2)
    choose ε sides both using fun i => ((hU i).inner i.2).2.2
    obtain ⟨s, hs⟩ := exists_common_germ (a := fun i y => (b i y, ε i y)) (O := X \ B) hD
      (fun i => (hU i).isOpen.restrict (sdiff_subset.trans sub)) (fun z hz => ⟨⟨z, hz⟩, (hU ⟨z, hz⟩).mem, hz⟩)
      (fun i => ((hU i).inner i.2).2.1) (fun z hz => dense z (sub hz.1)) fun i j z hz => by
        obtain ⟨V, le, hV⟩ := small (hU i).isOpen (hU j).isOpen ⟨hz.1.1, hz.2.1⟩
        obtain ⟨-, -, s, joined, -⟩ := hV.inner hz.1.2
        have compare (k : ↥(B \ K)) (le : V ⊆ U k) : ∃ σ, ∀ y ∈ V \ B, ε k y = σ * s y := by
          have same {x y} (hx : x ∈ V \ B) (hy : y ∈ V \ B) (e : s x = s y) : ε k x = ε k y :=
            (sides k x ⟨le hx.1, hx.2⟩ y ⟨le hy.1, hy.2⟩).2 (((joined x hx y hy).1 e).mono (sdiff_subset_sdiff_left le))
          obtain ⟨x, ex, hx⟩ := ((both k z ⟨le hV.mem, hz.1.2.1⟩ 1).and_eventually (near hV.isOpen hV.mem)).exists
          obtain ⟨x', ex', hx'⟩ := ((both k z ⟨le hV.mem, hz.1.2.1⟩ (-1)).and_eventually (near hV.isOpen hV.mem)).exists
          have signs : ∀ a a' b e : ℤˣ, (a = b → 1 = e) → (a' = b → -1 = e) → (a = a' → (1 : ℤˣ) = -1) → e = a * b := by decide
          exact ⟨s x, fun y hy => signs _ _ _ _ (fun e => ex.symm.trans (same hx hy e)) (fun e => ex'.symm.trans (same hx' hy e))
            fun e => ex.symm.trans ((same hx hx' e).trans ex')⟩
        obtain ⟨σ, hσ⟩ := compare i (le.trans inter_subset_left)
        obtain ⟨τ, hτ⟩ := compare j (le.trans inter_subset_right)
        refine ⟨(b i z * (b j z)⁻¹, σ * τ⁻¹), (near hV.isOpen hV.mem).mono fun y hy => Prod.ext ?_ ?_⟩
        · exact ratio (hb i) (hb j) le (away hV hz.1.2.2) (hV.simple.isPathConnected.joinedIn z hV.mem y hy.1)
        · exact (hσ y hy).trans (by rw [Prod.snd_mul, hτ y hy, mul_assoc, inv_mul_cancel_left])
    refine ⟨fun i y => (s i).1 * b i y, fun i y => (s i).2 * ε i y, fun i x y p hp => by rw [hb i p hp]; group,
      fun i x hx y hy h => by simp only [(sides i x hx y hy).2 h], fun i w hw σ =>
        (both i w hw ((s i).2⁻¹ * σ)).mono fun y e => by simp only [e, mul_inv_cancel_left], fun i j z hz => ?_⟩
    have hz' : z ∈ B \ K := ⟨hz.2, (away (hU i) i.2.2 hz.1.1).2⟩
    exact (hs i j z ⟨⟨hz.1.1, hz'⟩, hz.1.2, hz'⟩).mono fun y e => Prod.ext_iff.1 e
  have hU' (i : ↥(B \ K)) := hU i (sub i.2.1)
  -- A potential on the complement of the hypersurface jumps across it.
  let Jumps (c : E → G) (i : ↥(B \ K)) (k : ℤˣ → G) : Prop := ∀ᶠ y in 𝓝[X \ B] i, c y = k (ε i y) * b i y
  have unique {c i k k'} (h : Jumps c i k) (h' : Jumps c i k') : k = k' := funext fun σ => by
    obtain ⟨y, rfl, e, e'⟩ := ((both i i ⟨(hU' i).mem, i.2.1⟩ σ).and_eventually (h.and h')).exists
    exact mul_right_cancel (e.symm.trans e')
  have persists {c i k} (h : Jumps c i k) : ∀ᶠ z in 𝓝[X] (i : E), ∀ hz : z ∈ B \ K, Jumps c ⟨z, hz⟩ k := by
    filter_upwards [nhdsWithin_le_nhds (eventually_nhds_nhdsWithin.2 h), nhds (hU' i).isOpen (hU' i).mem Subset.rfl]
      with z h mem hz
    exact (h.and (fit i ⟨z, hz⟩ z ⟨⟨mem, (hU' ⟨z, hz⟩).mem⟩, hz.1⟩)).mono fun y e => by rw [e.1, e.2.1, e.2.2]
  have constant {c T} (hT : IsPathConnected T) (le : T ⊆ B \ K) (h : ∀ i : ↥(B \ K), ↑i ∈ T → ∃ k, Jumps c i k) :
      ∃ k, ∀ i : ↥(B \ K), ↑i ∈ T → Jumps c i k := by
    choose! k hk using fun z (hz : z ∈ T) => h ⟨z, le hz⟩ hz
    obtain ⟨z₀, h₀⟩ := hT.nonempty
    refine ⟨k z₀, fun i hi => hT.eq_of_eventually (f := k) (fun z hz => ?_) hi h₀ ▸ hk i hi⟩
    filter_upwards [nhdsWithin_mono _ (le.trans (sdiff_subset.trans sub)) (persists (hk z hz)), self_mem_nhdsWithin]
      with y h hy using unique (h (le hy)) (hk y hy)
  have jumps {c W} (hW : IsOpenIn W X) (hc : Potential c (W \ B)) (i : ↥(B \ K)) (hi : ↑i ∈ W) : ∃ k, Jumps c i k := by
    obtain ⟨V, le, hV⟩ := small hW (hU' i).isOpen ⟨hi, (hU' i).mem⟩
    obtain ⟨-, -, s, joined, -⟩ := hV.inner i.2
    choose x ex hx using fun σ => ((both i i ⟨(hU' i).mem, i.2.1⟩ σ).and_eventually (near hV.isOpen hV.mem)).exists
    have same {x y} (hx : x ∈ V \ B) (hy : y ∈ V \ B) (e : s x = s y) : ε i x = ε i y :=
      sides i x ⟨(le hx.1).2, hx.2⟩ y ⟨(le hy.1).2, hy.2⟩
        (((joined x hx y hy).1 e).mono (sdiff_subset_sdiff_left (le.trans inter_subset_right)))
    refine ⟨fun σ => c (x σ) * (b i (x σ))⁻¹, (near hV.isOpen hV.mem).mono fun y hy =>
      ratio hc (hb i) (fun w hw => ⟨⟨(le hw.1).1, hw.2⟩, (le hw.1).2⟩) (cut hV.isOpen) ((joined _ (hx _) y hy).1 ?_)⟩
    have signs : ∀ (f : ℤˣ → ℤˣ) (a e : ℤˣ), (∀ σ, f σ = a → σ = e) → (f 1 = f (-1) → (1 : ℤˣ) = -1) → f e = a := by decide
    exact signs (fun σ => s (x σ)) _ _ (fun σ e => (ex σ).symm.trans (same (hx σ) hy e)) fun e =>
      (ex 1).symm.trans ((same (hx 1) (hx (-1)) e).trans (ex (-1)))
  -- Off the hypersurface and at its edge, two potentials differ by a constant.
  choose! c hc using fun z (hz : z ∈ X) (h : z ∉ B \ K) => potential (whole (hU z hz) h) (cut (hU z hz).isOpen)
  have differ {a a' W W' z} (hW : IsOpenIn W X) (hW' : IsOpenIn W' X) (ha : Potential a (W \ B))
      (ha' : Potential a' (W' \ B)) (hz : z ∈ W ∩ W') (h : z ∉ B \ K) :
      ∃ V g, V ⊆ W ∩ W' ∧ IsFlatNear X B K z V ∧ ∀ y ∈ V \ B, a y = g * a' y := by
    obtain ⟨V, le, hV⟩ := small hW hW' hz
    obtain ⟨x, hx⟩ := (whole hV h).nonempty
    exact ⟨V, _, le, hV, fun y hy => ratio ha ha' (fun w hw => ⟨⟨(le hw.1).1, hw.2⟩, (le hw.1).2, hw.2⟩) (cut hV.isOpen)
      ((whole hV h).isPathConnected.joinedIn x hx y hy)⟩
  -- The meridian.
  have inX {v} (hv : v ∈ K) := sub (edge hv)
  choose! k hk using fun v (hv : v ∈ K) => constant ((hU v (inX hv)).edge hv).2.1 inter_subset_right fun i hi =>
    jumps (hU v (inX hv)).isOpen (hc v (inX hv) fun h => h.2 hv) i hi.1
  obtain ⟨h, meridian⟩ : ∃ h, ∀ v ∈ K, (k v 1)⁻¹ * k v (-1) = h := by
    obtain ⟨v₀, h₀⟩ := hK.nonempty
    refine ⟨_, fun v hv => hK.eq_of_eventually (f := fun v => (k v 1)⁻¹ * k v (-1)) (fun v hv => ?_) hv h₀⟩
    filter_upwards [nhds (hU v (inX hv)).isOpen (hU v (inX hv)).mem (edge.trans sub), self_mem_nhdsWithin] with w mem hw
    obtain ⟨V, g, le, hV, eq⟩ := differ (hU v (inX hv)).isOpen (hU w (inX hw)).isOpen (hc v (inX hv) fun h => h.2 hv)
      (hc w (inX hw) fun h => h.2 hw) ⟨mem, (hU w (inX hw)).mem⟩ fun h => h.2 hw
    obtain ⟨z, hz, inD⟩ := (hV.edge hw).2.1.nonempty
    have : k v = fun σ => g * k w σ := unique (hk v hv ⟨z, inD⟩ ⟨(le hz).1, inD⟩) <|
      ((hk w hw ⟨z, inD⟩ ⟨(le hz).2, inD⟩).and (near hV.isOpen hz)).mono fun y e => by rw [eq y e.2, e.1, mul_assoc]
    simp [this, mul_assoc]
  let κ (σ : ℤˣ) : G := if σ = 1 then 1 else h
  -- The twisted potentials.
  let t (z y : E) : G := if hz : z ∈ B \ K then κ (ε ⟨z, hz⟩ y) * b ⟨z, hz⟩ y else c z y
  have ht (z) (hz : z ∈ X) : Potential (t z) (U z \ B) := fun {x y} p hp => by
    unfold t
    split_ifs with h
    · rw [hb ⟨z, h⟩ p fun s => (hp s).1, sides ⟨z, h⟩ _ (p.source_mem hp) _ (p.target_mem hp)
        ((joinedIn_iff_joined _ _).2 ⟨p.restrict hp⟩)]
      group
    · exact hc z hz h p hp
  have twisted (z) (hz : z ∈ X) (i : ↥(B \ K)) (hi : ↑i ∈ U z) : ∃ g, Jumps (t z) i fun σ => g * κ σ := by
    unfold t
    split_ifs with h
    · exact ⟨1, (fit ⟨z, h⟩ i i ⟨⟨hi, (hU' i).mem⟩, i.2.1⟩).mono fun y e => by simp [e.1, e.2]⟩
    · have hK : z ∈ K := by_contra fun no => disjoint_left.1 ((hU z hz).off fun hB => h ⟨hB, no⟩) hi i.2.1
      refine ⟨k z 1, (hk z hK i ⟨hi, i.2⟩).mono fun y e => e.trans (congrArg (· * _) ?_)⟩
      rcases Int.units_eq_one_or (ε i y) with e | e <;> simp [e, κ, ← meridian z hK]
  obtain ⟨s, hs⟩ := exists_common_germ (U := fun z : X => U z) (a := fun z => t z) (O := X \ B) hX
    (fun z => (hU z z.2).isOpen) (fun z hz => ⟨⟨z, hz⟩, (hU z hz).mem⟩) (fun z => (hU z z.2).simple.isPathConnected) dense
    fun i j z hz => by
      by_cases h : z ∈ B \ K
      · obtain ⟨g, hg⟩ := twisted i i.2 ⟨z, h⟩ hz.1
        obtain ⟨g', hg'⟩ := twisted j j.2 ⟨z, h⟩ hz.2
        exact ⟨g * g'⁻¹, (hg.and hg').mono fun y e => by rw [e.1, e.2]; group⟩
      · obtain ⟨V, g, -, hV, eq⟩ := differ (hU i i.2).isOpen (hU j j.2).isOpen (ht i i.2) (ht j j.2) hz h
        exact ⟨g, (near hV.isOpen hV.mem).mono eq⟩
  -- One potential for the whole complement, with the same jump everywhere.
  let a (y : E) : G := if hy : y ∈ X then s ⟨y, hy⟩ * t y y else 1
  have ha (z : X) {y} (hy : y ∈ U z \ B) : a y = s z * t z y := by
    have mem := (hU z z.2).isOpen.subset hy.1
    exact (dite_eq_left mem).trans ((hs ⟨y, mem⟩ z y ⟨(hU y mem).mem, hy.1⟩).self_of_nhdsWithin ⟨mem, hy.2⟩)
  have own (i : ↥(B \ K)) {y} (hy : y ∈ U i \ B) : a y = s ⟨i, sub i.2.1⟩ * κ (ε i y) * b i y := by
    rw [ha ⟨i, sub i.2.1⟩ hy, mul_assoc]
    exact congrArg _ (dite_eq_left i.2)
  have jump (i : ↥(B \ K)) : Jumps a i fun σ => s ⟨i, sub i.2.1⟩ * κ σ :=
    (near (hU' i).isOpen (hU' i).mem).mono fun y hy => own i hy
  obtain ⟨k₀, hk₀⟩ := constant (c := a) hD.isPathConnected Subset.rfl fun i _ =>
    ⟨fun σ => s ⟨i, sub i.2.1⟩ * κ σ, jump i⟩
  have same (i : ↥(B \ K)) : s ⟨i, sub i.2.1⟩ = k₀ 1 := by
    simpa [κ] using congrFun (unique (k := fun σ => s ⟨i, sub i.2.1⟩ * κ σ) (jump i) (hk₀ i i.2)) 1
  let A (y : E) : G := if hy : y ∈ B \ K then b ⟨y, hy⟩ y else (k₀ 1)⁻¹ * a y
  have hA (i : ↥(B \ K)) {y} (hy : y ∈ U i) : A y * (b i y)⁻¹ ∈ Subgroup.zpowers h := by
    unfold A
    split_ifs with hD
    · obtain ⟨V, le, hV⟩ := small (hU' i).isOpen (hU' ⟨y, hD⟩).isOpen ⟨hy, (hU' ⟨y, hD⟩).mem⟩
      have := dense y (sub hD.1)
      obtain ⟨x, e, hx⟩ := ((fit i ⟨y, hD⟩ y ⟨le hV.mem, hD.1⟩).and (near hV.isOpen hV.mem)).exists
      rw [ratio (hb i) (hb ⟨y, hD⟩) le (away hV hD.2) (hV.simple.isPathConnected.joinedIn x hx.1 y hV.mem), e.1]
      simp
    · rw [own i ⟨hy, fun hB => hD ⟨hB, (away (hU' i) i.2.2 hy).2⟩⟩, same]
      unfold κ
      split_ifs <;> simp [mul_assoc]
  refine ⟨h, A, Path.induction_on_cover (U := fun z : ↥(X \ K) => U z)
    (P := fun {x y} p => A x * m.hol p * (A y)⁻¹ ∈ Subgroup.zpowers h)
    (fun z => ?_) (fun z hz => ⟨⟨z, hz⟩, (hU z hz.1).mem⟩) (fun z x y p hp => ?_) (fun p q hp hq => ?_)
    fun k hp => m.hol_homotopic k ▸ hp⟩
  · exact inter_eq_left.2 (away (hU z z.2.1) z.2.2) ▸ (hU z z.2.1).isOpen.restrict sdiff_subset
  · by_cases hB : ↑z ∈ B
    · convert mul_mem (hA ⟨z, hB, z.2.2⟩ (p.source_mem hp)) (inv_mem (hA ⟨z, hB, z.2.2⟩ (p.target_mem hp))) using 1
      rw [hb ⟨z, hB, z.2.2⟩ p hp]
      group
    · have hp' (t) : ↑(p t) ∈ U z \ B := ⟨hp t, disjoint_left.1 ((hU z z.2.1).off hB) (hp t)⟩
      have eq {y} (hy : y ∈ U z \ B) : A y = (k₀ 1)⁻¹ * (s ⟨z, z.2.1⟩ * t z y) :=
        (dite_eq_right fun h => hy.2 h.1).trans (congrArg _ (ha ⟨z, z.2.1⟩ hy))
      rw [ht z z.2.1 p hp', eq (p.source_mem hp'), eq (p.target_mem hp')]
      simp [mul_assoc]
  · convert mul_mem hp hq using 1
    rw [m.hol_trans]
    group

/-! ## Flat charts -/

open Metric

/-- The half `{y₂ ≥ c}` of the hyperplane `{y₃ = 0}` is flat, and so is its image in a chart. -/
theorem IsOpenEmb.exists_isFlatNear {χ : R 4 → E} {c : ℝ} (h : IsOpenEmb χ (ball 0 1) X)
    (half : ∀ y ∈ ball 0 1, (χ y ∈ B ↔ c ≤ y 2 ∧ y 3 = 0) ∧ (χ y ∈ K ↔ y 2 = c ∧ y 3 = 0)) {N : Set E} (hN : N ∈ 𝓝 (χ 0)) :
    ∃ W ⊆ N, IsFlatNear X B K (χ 0) W := by
  have origin := half 0 (mem_ball_self one_pos)
  obtain ⟨r, pos, small⟩ : ∃ r > 0, ∀ y ∈ ball (0 : R 4) r, y ∈ ball 0 1 ∧ χ y ∈ N ∧ (c ≠ 0 → |y 2| < |c|) := by
    have near := ball_mem_nhds (0 : R 4) one_pos
    have : ∀ᶠ y : R 4 in 𝓝 0, c ≠ 0 → |y 2| < |c| := eventually_imp_distrib_left.2 fun ne =>
      (continuous_apply 2).abs.continuousAt.eventually_lt_const (by simpa)
    exact Metric.mem_nhds_iff.1 (inter_mem near (inter_mem (h.continuousOn.continuousAt near hN) this))
  have sub : ball (0 : R 4) r ⊆ ball 0 1 := fun y hy => (small y hy).1
  have part {S : Set E} {A : Set (R 4)} (iff : ∀ y ∈ ball 0 r, χ y ∈ S ↔ y ∈ A) :
      χ '' ball 0 r ∩ S = χ '' (ball 0 r ∩ A) := by
    ext; simp only [mem_inter_iff, mem_image]; grind
  have linear (i : Fin 4) : IsLinearMap ℝ fun y : R 4 => y i := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have connected {A : Set (R 4)} (convex : Convex ℝ A) (ne : (ball 0 r ∩ A).Nonempty) :
      IsPathConnected (χ '' (ball 0 r ∩ A)) :=
    (((convex_ball 0 r).inter convex).isPathConnected ne).image' (h.continuousOn.mono (inter_subset_left.trans sub))
  have simple {A : Set (R 4)} (le : A ⊆ ball 0 r) (hA : IsSimplyConnected A) : IsSimplyConnected (χ '' A) :=
    (h.isPiOneIso (le.trans sub) hA.isPathConnected).isSimplyConnected_iff.1 hA
  have approach {w : R 4} (hw : w ∈ ball 0 1) (zero : w 3 = 0) {σ : ℝ} (ne : σ ≠ 0) {P : E → Prop}
      (hP : ∀ᶠ y in 𝓝 w, 0 < σ * y 3 → P (χ y)) : ∃ᶠ y in 𝓝[X \ B] (χ w), P y := by
    let γ (t : ℝ) : R 4 := w + (σ * t) • Pi.single 3 1
    have lim : Tendsto γ (𝓝[>] 0) (𝓝 w) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by unfold γ; fun_prop) _ _ (by simp [γ]))
    have up : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < σ * γ t 3 := mem_of_superset self_mem_nhdsWithin fun t (ht : 0 < t) => by
      simpa [γ, zero, ← mul_assoc] using mul_pos (mul_self_pos.2 ne) ht
    have near := isOpen_ball.mem_nhds hw
    refine Tendsto.frequently (f := χ ∘ γ) (tendsto_nhdsWithin_iff.2 ⟨(h.continuousOn.continuousAt near).tendsto.comp lim,
      ((lim.eventually near).and up).mono fun t ht => ⟨h.mapsTo ht.1, fun mem => ?_⟩⟩)
      (((lim.eventually hP).and up).mono fun t ht => ht.1 ht.2).frequently
    simpa [((half _ ht.1).1.1 mem).2] using ht.2
  refine ⟨χ '' ball 0 r, image_subset_iff.2 fun y hy => (small y hy).2.1, h.isOpenIn _ (.of_isOpen isOpen_ball sub),
    ⟨0, mem_ball_self pos, rfl⟩, simple Subset.rfl ((convex_ball 0 r).isSimplyConnected ⟨0, mem_ball_self pos⟩),
    fun no => ?_, fun mem => ?_, fun mem => ?_⟩
  · have lt : 0 < c := by simpa [origin.1] using no
    rintro _ sub' sub'' _ hx
    obtain ⟨y, hy, rfl⟩ := sub' hx
    have := abs_lt.1 ((small y hy).2.2 lt.ne')
    exact absurd ((half y (sub hy)).1.1 (sub'' hx)).1 (by rw [abs_of_pos lt] at this; linarith)
  · obtain rfl : 0 = c := (origin.2.1 mem).1
    have inside (s : ℝ) (hs : |s| < r) : Pi.single 2 s ∈ ball (0 : R 4) r := by simpa [Pi.norm_single]
    refine ⟨?_, ?_, (frequently_true_iff_neBot _).1 (approach (mem_ball_self one_pos) rfl one_ne_zero (by simp))⟩
    · rw [sdiff_eq, part (A := {y | 0 ≤ y 2 ∧ y 3 = 0}ᶜ) fun y hy => (half y (sub hy)).1.not]
      have centre := inside (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos pos)]; linarith)
      refine simple inter_subset_left (StarConvex.isSimplyConnected (c := Pi.single 2 (-(r / 2)))
        (fun y hy s t hs ht one => ⟨convex_ball 0 r centre hy.1 hs ht one, fun ⟨up, zero⟩ => hy.2 ?_⟩)
        ⟨_, centre, by simp [pos]⟩)
      simp at up zero
      have : 0 ≤ s * (r / 2) := by positivity
      obtain rfl | ne := ht.eq_or_lt
      · nlinarith
      · exact ⟨by nlinarith, zero.resolve_left ne.ne'⟩
    · rw [part (A := {y | 0 < y 2} ∩ {y | y 3 = 0}) fun y hy => by
        simp only [Set.mem_sdiff, half y (sub hy), mem_inter_iff, mem_ofPred_eq]; grind]
      exact connected ((convex_halfSpace_gt (linear 2) 0).inter (convex_hyperplane (linear 3) 0))
        ⟨_, inside (r / 2) (by rw [abs_of_pos (half_pos pos)]; linarith), by simp [pos]⟩
  · have lt : c < 0 := (origin.1.1 mem.1).1.lt_of_ne fun e => mem.2 (origin.2.2 ⟨e.symm, rfl⟩)
    have above {y} (hy : y ∈ ball (0 : R 4) r) : c < y 2 := by
      have := abs_lt.1 ((small y hy).2.2 lt.ne)
      rw [abs_of_neg lt] at this
      linarith
    have inB {y} (hy : y ∈ ball (0 : R 4) r) : χ y ∈ B ↔ y 3 = 0 := by simp [half y (sub hy), (above hy).le]
    have inK {y} (hy : y ∈ ball (0 : R 4) r) : χ y ∉ K := by simp [half y (sub hy), (above hy).ne']
    let upper : Set E := χ '' (ball 0 r ∩ {y | 0 < y 3})
    let lower : Set E := χ '' (ball 0 r ∩ {y | y 3 < 0})
    have mem_upper {y} (hy : y ∈ ball (0 : R 4) r) : χ y ∈ upper ↔ 0 < y 3 :=
      (h.mem_image_iff (inter_subset_left.trans sub) (sub hy)).trans (and_iff_right hy)
    have split : χ '' ball 0 r \ B = upper ∪ lower := by
      rw [sdiff_eq, part (A := {y | 0 < y 3} ∪ {y | y 3 < 0}) fun y hy => by
        simp only [mem_compl_iff, inB hy, mem_union, mem_ofPred_eq]; grind, inter_union_distrib_left, image_union]
    have apart {x} (hx : x ∈ lower) : x ∉ upper := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact fun up => ((mem_upper hy.1).1 up).not_gt hy.2
    classical
    refine ⟨disjoint_left.2 (forall_mem_image.2 fun y => inK), ?_, fun x => if x ∈ upper then 1 else -1,
      fun x hx y hy => ⟨fun e => ?_, fun joined => ?_⟩, ?_⟩
    · rw [part (A := {y | y 3 = 0}) fun y hy => (and_iff_left (inK hy)).trans (inB hy)]
      exact connected (convex_hyperplane (linear 3) 0) ⟨0, mem_ball_self pos, rfl⟩
    · rw [split] at hx hy ⊢
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact ((connected (convex_halfSpace_gt (linear 3) 0) (.of_image ⟨x, hx⟩)).joinedIn x hx y hy).mono subset_union_left
      · simp [hx, apart hy] at e
      · simp [hy, apart hx] at e
      · exact ((connected (convex_halfSpace_lt (linear 3) 0) (.of_image ⟨x, hx⟩)).joinedIn x hx y hy).mono subset_union_right
    · have isOpen {A : Set (R 4)} (hA : IsOpen A) : IsOpenIn (χ '' (ball 0 r ∩ A)) X :=
        h.isOpenIn _ (.of_isOpen (isOpen_ball.inter hA) (inter_subset_left.trans sub))
      obtain ⟨V, hV, up : upper = _⟩ := isOpen (isOpen_lt continuous_const (continuous_apply 3) : IsOpen {y : R 4 | 0 < y 3})
      obtain ⟨V', hV', down : lower = _⟩ :=
        isOpen (isOpen_lt (continuous_apply 3) continuous_const : IsOpen {y : R 4 | y 3 < 0})
      have cross {x y} (joined : JoinedIn (upper ∪ lower) x y) (hx : x ∈ upper) : y ∈ upper := by_contra fun no => by
        obtain ⟨p, hp⟩ := joined
        have inX (t) : p t ∈ X := (hp t).elim (fun h => (up.subset h).2) fun h => (down.subset h).2
        obtain ⟨_, ⟨t, rfl⟩, both⟩ := isPreconnected_range p.continuous V V' hV hV'
          (range_subset_iff.2 fun t => (hp t).imp (fun h => (up.subset h).1) fun h => (down.subset h).1)
          ⟨x, p.source_mem_range, (up.subset hx).1⟩
          ⟨y, p.target_mem_range, (down.subset ((p.target ▸ hp 1).resolve_left no)).1⟩
        exact apart (down.superset ⟨both.2, inX t⟩) (up.superset ⟨both.1, inX t⟩)
      rw [split] at joined
      simp only [show x ∈ upper ↔ y ∈ upper from ⟨cross joined, cross joined.symm⟩]
    · rintro _ ⟨⟨w, hw, rfl⟩, mem⟩ σ
      refine approach (sub hw) ((inB hw).1 mem) (σ := (σ : ℤ)) (by simp) (mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy up => ?_)
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact ite_eq_left ((mem_upper hy).2 (by simpa using up))
      · exact ite_eq_right fun h => by simp at up; linarith [(mem_upper hy).1 h]

end FourSphere
