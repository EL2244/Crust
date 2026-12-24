import ThresholdCircuits.Regions.Potential

/-!
# Two levels of the tower

For each colour, two consecutive graphs of a tower have the coordinates that a stage needs. We fix such coordinates, and
a constant that bounds everything about a stage that does not depend on the level.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset Filter Stage

variable (𝒯 : Tower) (n : ℕ) (i : 𝒯.Colour)

/-- The generator `g` has the colour `i`. -/
abbrev Keeps (g : 𝒯.Gen) : Prop := 𝒯.colour g = some i

/-- The old clusters that one new vertex hosts. -/
abbrev Sheet : Type := Fin (Fintype.card 𝒯.Fiber / Fintype.card (𝒯.Cluster i))

/-- The old clusters above a new cluster are dealt evenly to its vertices. -/
def deal : 𝒯.Cluster i × 𝒯.Sheet i ≃ 𝒯.Fiber :=
  Fintype.equivOfCardEq (by simp [Nat.mul_div_cancel' (𝒯.card_cluster_dvd i)])

/-- Coordinates on `V n` and `V (n + 1)` for a stage that keeps the colour `i`. -/
structure Chart where
  /-- The clusters of `V n`. -/
  O : Type
  [fintype : Fintype O] [decidableEq : DecidableEq O]
  covering : Covering (𝒯.Keeps i) (𝒯.step i) O (𝒯.Sheet i)
  down : 𝒯.Cluster i × O ≃ 𝒯.V n
  up : Old (𝒯.Cluster i) O (𝒯.Sheet i) ≃ 𝒯.V (n + 1)
  act_down : ∀ g v, 𝒯.act g (down v) = down (covering.act g v)
  act_up : ∀ g w, 𝒯.act g (up w) = up (covering.above g w)

attribute [instance] Chart.fintype Chart.decidableEq

/-- The coordinates come from the splitting of the tower into clusters. -/
theorem nonempty_chart : Nonempty (𝒯.Chart n i) := by
  obtain ⟨O, _, down, up₀, lies_above, rest⟩ := 𝒯.split n i
  have := Classical.decEq O
  let up := (((Equiv.refl _).prodCongr (𝒯.deal i)).trans (Equiv.prodAssoc ..)).trans up₀
  have lies_above (w) : 𝒯.cover (up w) = down w.1 := lies_above ..
  have edge (g w) : 𝒯.act g (up w) = up (down.symm (𝒯.act g (down w.1)), (up.symm (𝒯.act g (up w))).2) := by
    have below := lies_above (up.symm (𝒯.act g (up w)))
    rw [up.apply_symm_apply, 𝒯.cover_act, lies_above] at below
    rw [below, down.symm_apply_apply]
    exact (up.apply_symm_apply _).symm
  have injective (v g) : Function.Injective fun f => (up.symm (𝒯.act g (up (v, f)))).2 := fun f f' e => by
    have : 𝒯.act g (up (v, f)) = 𝒯.act g (up (v, f')) :=
      (edge ..).trans ((congrArg (fun f => up (_, f)) e).trans (edge g (v, f')).symm)
    simpa [𝒯.act_act] using congrArg (𝒯.act g) this
  let covering : Covering (𝒯.Keeps i) (𝒯.step i) O (𝒯.Sheet i) :=
    { act g v := down.symm (𝒯.act g (down v))
      twist v g f := (up.symm (𝒯.act g (up (v, f)))).2
      act_act g v := by simp [𝒯.act_act]
      bijective v g := Finite.injective_iff_bijective.1 (injective v g)
      act_rest g v := down.symm_apply_eq.2 (rest g g.2 _ _).1
      twist_rest g v f := congrArg Prod.snd ((up.symm_apply_eq (y := ((_, _), f))).2 ((rest g g.2 _ _).2 _)) }
  exact ⟨⟨O, covering, down, up, fun _ _ => (down.apply_symm_apply _).symm, edge⟩⟩

/-- The coordinates that we use. -/
def chart : 𝒯.Chart n i := (𝒯.nonempty_chart n i).some

instance : Nonempty (𝒯.Cluster i) := ⟨((𝒯.chart 0 i).down.symm (Classical.arbitrary _)).1⟩

/-- The vertex `v` hosts the old vertices `host (v, c)`. -/
def host : 𝒯.V n × 𝒯.Fiber ≃ 𝒯.V (n + 1) :=
  (((𝒯.chart n i).down.prodCongr (𝒯.deal i)).symm.trans hosted).trans (𝒯.chart n i).up

theorem host_down (v c) : 𝒯.host n i ((𝒯.chart n i).down v, 𝒯.deal i c) = (𝒯.chart n i).up (hosted (v, c)) := by
  simp [host]

/-- What a vertex needs to know about its place in a stage: where it is in its cluster, and how the edges at it permute
the fibre. There are only finitely many possibilities, whatever the level. -/
abbrev SpotFor : Type :=
  𝒯.Cluster i × {twist : 𝒯.Gen → 𝒯.Cluster i × 𝒯.Sheet i → 𝒯.Cluster i × 𝒯.Sheet i // ∀ g, (twist g).Bijective}

/-- The same, for any colour. -/
abbrev Spot : Type := Σ i, 𝒯.SpotFor i

/-- The place of the vertex with the coordinates `v`. -/
def spotAt (v : 𝒯.Cluster i × (𝒯.chart n i).O) : 𝒯.SpotFor i :=
  let 𝒞 := (𝒯.chart n i).covering
  (v.1, ⟨fun g => 𝒞.twist (𝒞.act g v) g, fun g => 𝒞.bijective _ g⟩)

open Classical in
/-- The place of a vertex, with one bit for each possibility. -/
def spot (v : 𝒯.V n) (s : 𝒯.Spot) : Bool := s = ⟨i, 𝒯.spotAt n i ((𝒯.chart n i).down.symm v)⟩

/-! ## The constant -/

/-- The constant `c` is large in terms of the tower, and of the constant `C` of the routers. -/
structure IsLarge (C c : ℕ) : Prop where
  absolute : 4096 ≤ c
  vertex : ∀ i, Bounds (𝒯.Cluster i) (𝒯.Sheet i) (𝒯.Keeps i) c
  bundle : ∀ i, 2 * Fintype.card (𝒯.Sheet i × Kept (𝒯.Keeps i)) ≤ c
  fiber : Fintype.card 𝒯.Fiber ≤ c
  spot : Fintype.card 𝒯.Spot ≤ c
  colour : Fintype.card 𝒯.Colour < c
  overhead : Stats.overhead 𝒯.Fiber 𝒯.Gen C ≤ c

theorem exists_isLarge (C : ℕ) : ∃ c, 𝒯.IsLarge C c := by
  have ge := eventually_ge_atTop (α := ℕ)
  have vertex (i : 𝒯.Colour) : ∀ᶠ c in atTop, Bounds (𝒯.Cluster i) (𝒯.Sheet i) (𝒯.Keeps i) c :=
    ((ge _).and <| (ge _).and <| (ge _).and <| (ge _).and (ge _)).mono
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  obtain ⟨c, vertex, bundle, rest⟩ := ((eventually_all.2 vertex).and <|
    (eventually_all.2 fun i => ge (2 * Fintype.card (𝒯.Sheet i × Kept (𝒯.Keeps i)))).and <|
    ge (4096 + Fintype.card 𝒯.Fiber + Fintype.card 𝒯.Spot + Fintype.card 𝒯.Colour +
      Stats.overhead 𝒯.Fiber 𝒯.Gen C)).exists
  exact ⟨c, by omega, vertex, bundle, by omega, by omega, by omega, by omega⟩

namespace IsLarge

variable {𝒯} {C c B N : ℕ} (large : 𝒯.IsLarge C c)

include large

theorem pos : 0 < c := lt_of_lt_of_le (by norm_num) large.absolute

theorem router : 2 * C ≤ c := by have := large.overhead; unfold Stats.overhead at this; omega

theorem gen : 16 * Fintype.card (𝒯.Gen × Bool) ≤ c := by have := large.overhead; unfold Stats.overhead at this; omega

theorem edges : Fintype.card (𝒯.Fiber × 𝒯.Gen × Bool) ≤ c := by
  have := large.overhead; unfold Stats.overhead at this; omega

theorem spotFor : Fintype.card (𝒯.SpotFor i) ≤ c :=
  (Fintype.card_le_of_injective (Sigma.mk i) sigma_mk_injective).trans large.spot

/-- Each power of `c` dwarfs the one before. -/
theorem dwarfs (k x : ℕ) : 4096 * (c ^ k * x) ≤ c * (c ^ k * x) := Nat.mul_le_mul_right _ large.absolute

/-- The volume of a router for bundles of `c B` tokens. -/
theorem volume_le (pos : 0 < B) : C * (c * B + 1) ≤ c ^ 2 * B := by
  linarith only [Nat.mul_le_mul_right (c * B) large.router, Nat.le_mul_of_pos_right C (Nat.mul_pos large.pos pos)]

/-- In a stage, we let the bound on the strings grow by the factor `c ^ 5`. -/
theorem room (pos : 0 < B) (hB : B < N) : Room (𝒯.Cluster i) (𝒯.Sheet i) (𝒯.Keeps i) C N B (c * B) (c ^ 5 * B) := by
  have le : c ^ 2 * B ≤ c ^ 5 * B := Nat.mul_le_mul_right B (Nat.pow_le_pow_right large.pos (by norm_num))
  have double : B + 1 ≤ 2 * B := by omega
  refine ⟨hB, ?_, (large.volume_le pos).trans le, (Nat.mul_le_mul (large.vertex i).hosted double).trans ?_⟩
  · exact (Nat.mul_le_mul_left _ double).trans (by linarith only [Nat.mul_le_mul_right B (large.bundle i)])
  · linarith only [le, large.dwarfs 1 B, Nat.zero_le (c * B)]

/-- The strings that a new vertex handles are at most `c ^ 3` times as long as the old ones. -/
theorem span_le {old : 𝒯.Fiber → Stats 𝒯.Gen} {volume : ℕ} (pos : 0 < B) (short : ∀ a k, (old a).length k ≤ B)
    (h : volume ≤ C * (c * B + 1)) : Stats.span old volume ≤ c ^ 3 * B := by
  linarith only [Stats.span_le old volume large.edges short, h, large.volume_le pos, large.dwarfs 1 B,
    large.dwarfs 2 B, Nat.le_mul_of_pos_right c pos, large.pos]

end IsLarge

end ThresholdCircuits.Tower
