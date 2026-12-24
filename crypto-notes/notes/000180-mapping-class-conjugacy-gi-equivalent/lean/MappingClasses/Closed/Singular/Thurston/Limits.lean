import MappingClasses.Closed.Singular.Basins

/-!
# Limits on a compact circle

To show that a singular point exists we have to take limits. This file has the little topology that we need, in terms of
the cyclic order: every net has a convergent subnet, the infimum of an invariant set is fixed, and all points of an arc
without fixed points move in the same direction.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {ι β : Type*} [order : LinearOrder β] {F : Filter ι} {u v w u' v' : ι → β} {a b c x y z x' y' : β} {ψ : Perm β}

/-- Along `F`, the points `u i` enter every arc around `x`. -/
def Converges (F : Filter ι) (u : ι → β) (x : β) : Prop := ∀ a b, Ccw a x b → ∀ᶠ i in F, Ccw a (u i) b

/-- The circle has neither jumps nor holes: every arc contains a point, and every net has a cluster point. -/
class CompactCircle (β : Type*) [LinearOrder β] : Prop extends Nontrivial β where
  dense : ∀ {x y : β}, x ≠ y → ∃ z, Ccw x z y
  cluster : ∀ F : Filter β, F.NeBot → ∃ x, ∀ a b, Ccw a x b → ∃ᶠ z in F, Ccw a z b

theorem converges_const : Converges F (fun _ => x) x := fun _ _ h => .of_forall fun _ => h

theorem Converges.mono {F' : Filter ι} (h : Converges F u x) (le : F' ≤ F) : Converges F' u x :=
  fun a b c => le (h a b c)

theorem Converges.map (h : Converges F u x) (hψ : PreservesOrder ψ) : Converges F (fun i => ψ (u i)) (ψ x) :=
  fun a b c => (h (ψ⁻¹ a) (ψ⁻¹ b) (by simpa using hψ.inv c)).mono fun _ c => by simpa using hψ c

/-- A totally ordered set carries a filter that runs to its lower end. -/
theorem exists_filter_of_total {S : Set ι} (r : ι → ι → Prop) (ne : S.Nonempty)
    (total : ∀ i ∈ S, ∀ j ∈ S, r i j ∨ r j i) (trans : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, r i j → r j k → r i k) :
    ∃ F : Filter ι, F.NeBot ∧ ∀ j ∈ S, ∀ᶠ i in F, i ∈ S ∧ r i j := by
  have basis := hasBasis_biInf_principal' (p := (· ∈ S)) (s := fun j => {i ∈ S | r i j})
    (fun j hj k hk => (total j hj k hk).elim
      (fun le => ⟨j, hj, subset_rfl, fun i h => ⟨h.1, trans i h.1 j hj k hk h.2 le⟩⟩)
      fun le => ⟨k, hk, fun i h => ⟨h.1, trans i h.1 k hk j hj h.2 le⟩, subset_rfl⟩) ne
  exact ⟨_, basis.neBot_iff.2 fun {j} hj => ⟨j, hj, or_self_iff.1 (total j hj j hj)⟩, fun _ => basis.mem_of_mem⟩

/-- The circle can be opened at any of its points. -/
theorem exists_linearOrder_at (a : β) : ∃ o : LinearOrder β, @Ccw β o = @Ccw β order ∧ ∀ x, ¬ o.lt x a := by
  let r (x y : β) : Prop := x = a ∧ y ≠ a ∨ Ccw a x y
  have : IsStrictTotalOrder β r :=
    { trichotomous := fun x y => by by_picture []
      irrefl := fun x => by by_picture []
      trans := fun x y z => by by_picture [] }
  have same (x y z : β) : r x y ∧ r y z ∨ r y z ∧ r z x ∨ r z x ∧ r x y ↔ Ccw x y z := by by_picture []
  exact ⟨@linearOrderOfSTO β r this fun _ _ => Classical.dec _, by funext x y z; exact propext (same x y z),
    fun x => show ¬ r x a by by_picture []⟩

theorem strictMono_of_fixes (least : ∀ x, ¬ x < a) (hψ : PreservesOrder ψ) (fixed : ψ a = a) : StrictMono ψ := by
  intro x y lt
  by_picture [lt, least x, least (ψ x), least (ψ y), fixed, ψ.injective.ne lt.ne, congrArg (a₁ := x) (a₂ := a) ψ,
    @hψ a x y]

variable [CompactCircle β]

open CompactCircle

theorem CompactCircle.reopen {o : LinearOrder β} (same : @Ccw β o = @Ccw β order) : @CompactCircle β o :=
  @CompactCircle.mk β o (@toNontrivial β order _) (fun ne => same ▸ @dense β order _ _ _ ne) (same ▸ @cluster β order _)

/-- A small arc around `x` avoids the other points of a finite set. -/
theorem exists_isolating (x : β) {S : Set β} (finite : S.Finite) : ∃ a b, Ccw a x b ∧ ∀ s ∈ S, s = x ∨ Ccw b s a := by
  induction S, finite using Set.Finite.induction_on with
  | empty =>
    obtain ⟨b, ne⟩ := exists_ne x
    obtain ⟨a, h⟩ := dense ne
    exact ⟨a, b, h.rotate, fun _ => False.elim⟩
  | @insert s S _ _ ih =>
    obtain ⟨a, b, h, avoids⟩ := ih
    obtain old | before | after : (s = x ∨ Ccw b s a) ∨ (s = a ∨ Ccw a s x) ∨ s = b ∨ Ccw x s b := by by_picture [h]
    · exact ⟨a, b, h, Set.forall_mem_insert.2 ⟨old, avoids⟩⟩
    · obtain ⟨c, hc⟩ := dense (show s ≠ x by by_picture [h, before])
      exact ⟨c, b, by by_picture [h, before, hc],
        Set.forall_mem_insert.2 ⟨by by_picture [h, before, hc], fun t ht => by by_picture [h, before, hc, avoids t ht]⟩⟩
    · obtain ⟨c, hc⟩ := dense (show x ≠ s by by_picture [h, after])
      exact ⟨a, c, by by_picture [h, after, hc],
        Set.forall_mem_insert.2 ⟨by by_picture [h, after, hc], fun t ht => by by_picture [h, after, hc, avoids t ht]⟩⟩

/-- Every net has a convergent subnet. -/
theorem exists_converges (F : Filter ι) [F.NeBot] (u : ι → β) : ∃ F' ≤ F, F'.NeBot ∧ ∃ x, Converges F' u x := by
  obtain ⟨U, le⟩ := F.exists_ultrafilter_le
  obtain ⟨x, often⟩ := cluster (map u U) inferInstance
  exact ⟨U, le, U.neBot, x, fun a b c => (frequently_map.1 (often a b c)).eventually⟩

theorem exists_converges₂ (F : Filter ι) [F.NeBot] (u v : ι → β) :
    ∃ F' ≤ F, F'.NeBot ∧ ∃ x y, Converges F' u x ∧ Converges F' v y :=
  let ⟨F₁, le₁, _, x, hx⟩ := exists_converges F u
  let ⟨F₂, le₂, ne, y, hy⟩ := exists_converges F₁ v
  ⟨F₂, le₂.trans le₁, ne, x, y, hx.mono le₂, hy⟩

/-- Being in cyclic order is an open condition. -/
theorem Converges.ccw (hu : Converges F u x) (hv : Converges F v y) (hw : Converges F w z) (h : Ccw x y z) :
    ∀ᶠ i in F, Ccw (u i) (v i) (w i) := by
  obtain ⟨a, ha⟩ := dense h.ne₁₂
  obtain ⟨b, hb⟩ := dense h.ne₂₃
  obtain ⟨c, hc⟩ := dense h.ne₁₃.symm
  obtain ⟨abc, h₁, h₂, h₃⟩ : Ccw a b c ∧ Ccw c x a ∧ Ccw a y b ∧ Ccw b z c := by by_picture [h, ha, hb, hc]
  exact ((hu _ _ h₁).and ((hv _ _ h₂).and (hw _ _ h₃))).mono fun i hi => by by_picture [abc, hi]

theorem Converges.not_ccw (hu : Converges F u x) (hv : Converges F v y) (hw : Converges F w z)
    (h : ∃ᶠ i in F, ¬ Ccw (u i) (v i) (w i)) : ¬ Ccw x y z := fun c => not_eventually.2 h (hu.ccw hv hw c)

theorem Converges.linked (hu : Converges F u x) (hv : Converges F v y) (hu' : Converges F u' x')
    (hv' : Converges F v' y') (h : Linked x y x' y') : ∀ᶠ i in F, Linked (u i) (v i) (u' i) (v' i) :=
  h.elim (fun h => ((hu.ccw hu' hv h.1).and (hv.ccw hv' hu h.2)).mono fun _ => .inl)
    fun h => ((hu.ccw hv' hv h.1).and (hv.ccw hu' hu h.2)).mono fun _ => .inr

/-- In the order that begins at `a`, a set has an infimum `c`, to which a net in the set descends. It may be `a`
itself. -/
theorem exists_infimum {S : Set β} (ne : S.Nonempty) (ha : a ∉ S) : ∃ (F : Filter β) (c : β),
    F.NeBot ∧ Converges F id c ∧ (∀ᶠ z in F, z ∈ S) ∧ ∀ s ∈ S, ¬ Ccw a s c ∧ ∀ᶠ z in F, ¬ Ccw a s z := by
  obtain ⟨F, _, low⟩ := exists_filter_of_total (fun x y => ¬ Ccw a y x) ne (fun x _ y _ => by by_picture [])
    fun x _ y hy z _ => by by_picture [show y ≠ a from fun e => ha (e ▸ hy)]
  obtain ⟨F', le, _, c, hc⟩ := exists_converges F id
  refine ⟨F', c, ‹_›, hc, le ((low _ ne.choose_spec).mono fun _ => And.left), fun s hs => ?_⟩
  have : ∀ᶠ z in F', ¬ Ccw a s z := le ((low s hs).mono fun _ => And.right)
  exact ⟨converges_const.not_ccw converges_const hc this.frequently, this⟩

/-- The infimum of an invariant set is fixed. -/
theorem apply_infimum {S : Set β} {F : Filter β} [F.NeBot] (hψ : PreservesOrder ψ) (fixed : ψ a = a)
    (invariant : ∀ z, ψ z ∈ S ↔ z ∈ S) (hc : Converges F id c) (mem : ∀ᶠ z in F, z ∈ S) (low : ∀ s ∈ S, ¬ Ccw a s c) :
    ψ c = c := by
  have h₁ : ¬ Ccw a (ψ c) c := converges_const.not_ccw (hc.map hψ) converges_const
    (mem.mono fun z hz => low _ ((invariant z).2 hz)).frequently
  have h₂ : ¬ Ccw a (ψ⁻¹ c) c := converges_const.not_ccw (hc.map hψ.inv) converges_const
    (mem.mono fun z hz => low _ ((invariant _).1 (by simpa using hz))).frequently
  replace h₂ : ¬ Ccw a c (ψ c) := by simpa [fixed] using mt hψ.ccw_iff.1 h₂
  by_picture [fixed, h₁, h₂, ψ.injective.eq_iff (a := c) (b := a)]

/-- Two points lie in one basin unless a fixed point separates them. -/
theorem mem_basin_of_not_fixed (least : ∀ x, ¬ x < a) (hψ : StrictMono ψ) (fixed : ψ a = a) (le : x ≤ y)
    (moves : ∀ z, x ≤ z → z ≤ y → ψ z ≠ z) : y ∈ basin ψ x := by
  by_contra out
  have hy : ∀ z ∈ basin ψ x, z < y := fun z hz => by by_picture [le, basin_side mem_basin_self hz out]
  obtain ⟨F, c, _, hc, mem, low⟩ := exists_infimum (S := {s | ∀ z ∈ basin ψ x, z < s}) (a := a) ⟨y, hy⟩
    fun h => least x (h x mem_basin_self)
  have ax : a < x := (not_lt.1 (least x)).lt_of_ne fun e => moves x le_rfl le (e ▸ fixed)
  have inside : ¬ Ccw y c x := converges_const.not_ccw hc converges_const <| Eventually.frequently <|
    (mem.and (low y hy).2).mono fun z hz => show ¬ Ccw y z x by by_picture [ax, le, hz.1 x mem_basin_self, hz.2]
  obtain ⟨xc, cy⟩ : x ≤ c ∧ c ≤ y := by by_picture [hy x mem_basin_self, inside]
  refine moves c xc cy (apply_infimum (S := {s | ∀ z ∈ basin ψ x, z < s})
    (by simpa using preservesOrder_zpow hψ 1) fixed
    (fun s => ⟨fun h z hz => ?_, fun h z hz => ?_⟩) hc mem fun s hs => (low s hs).1)
  · exact hψ.lt_iff_lt.1 (h _ (by simpa using pow_mem_basin hψ hz 1))
  · simpa using hψ (h _ (zpow_mem_basin hψ hz (-1)))

theorem descends_iff (least : ∀ x, ¬ x < a) (hψ : StrictMono ψ) (fixed : ψ a = a) (le : x ≤ y)
    (moves : ∀ z, x ≤ z → z ≤ y → ψ z ≠ z) : ψ x < x ↔ ψ y < y :=
  have mem := mem_basin_of_not_fixed least hψ fixed le moves
  ⟨(descends_of_mem hψ · mem), (descends_of_mem hψ · (basin_symm hψ mem))⟩

/-- Both ends of an arc without fixed points move in the same direction. -/
theorem ccw_apply_iff_of_not_fixed (hψ : PreservesOrder ψ) (fixed : ψ a = a) (h : Ccw a x y)
    (moves : ∀ z, ¬ Ccw y z x → ψ z ≠ z) : Ccw a (ψ x) x ↔ Ccw a (ψ y) y := by
  have compact := @CompactCircle.reopen β order _
  obtain ⟨o, same, least⟩ := exists_linearOrder_at a
  have := compact same
  simp only [PreservesOrder, ← same] at hψ h moves ⊢
  have mono := strictMono_of_fixes least hψ fixed
  obtain ⟨ax, xy⟩ : a < x ∧ x < y := by by_picture [h, least x, least y]
  by_picture [ax, xy, fixed ▸ mono ax, mono xy,
    descends_iff least mono fixed xy.le fun z h₁ h₂ => moves z (by by_picture [h₁, h₂])]

end MappingClasses.Singular
