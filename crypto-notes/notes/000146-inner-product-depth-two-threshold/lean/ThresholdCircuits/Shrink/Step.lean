import ThresholdCircuits.Shrink.Tiling
import ThresholdCircuits.Shrink.Regions
import ThresholdCircuits.Shrink.Collect

/-!
# From small formulas to far larger ones

We turn a large formula into a tiling, divide the tiling into regions, shrink each region, and collect the resulting
mosaic into formulas. The regions need only be polynomial in the gain that we want. So if formulas of that small degree
shrink, then the large ones do too, and we lose only factors that are polynomial in the logarithm of their degree. This
is the inductive step of the paper's section "Partitioning a region".
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset Filter Shared Magnitude

variable {𝒯 : Tower}

/-! ## The regions of a tiling with inputs -/

namespace WithInputs

variable {Ω ι : Type} {n t N : ℕ} (T : 𝒯.WithInputs t N ι)

/-- All vertices can use the same entries, if each is told its name as well as its input. -/
def template (w : 𝒯.V t × Fin (2 ^ N)) : Bits N → (𝒯.Gen → Bits N) → ℤ := T.entry w.1 w.2

/-- The two cells that hold the name and the input of a vertex. -/
def nameAndInput (w : 𝒯.V t × Fin (2 ^ N)) : Bool → ℕ
  | true => Fintype.equivFin _ w.1
  | false => w.2

/-- The template reads a constant number `r` of cells, so it is a table. -/
theorem isTemplate {r : ℕ} (hr : Fintype.card (Bool ⊕ Option 𝒯.Gen × Fin 1) = r)
    (names : Fintype.card (𝒯.V t) ≤ 2 ^ N) :
    IsTemplate (wordCode N) nameAndInput ((2 ^ N) ^ r * (r * 2 ^ N + 2 ^ N + 2) + 1) (r + 2) T.template := by
  subst hr
  refine ⟨fun _ _ _ => (T.abs_le ..).trans (pow_le_pow_right₀ one_le_two (by omega)),
    Cheap.table (κ := Bool ⊕ Option 𝒯.Gen × Fin 1) id ?_ (fun _ => by exact_mod_cast T.abs_le ..) fun x x' e => ?_⟩
  · rintro x ((_ | _) | _)
    exacts [Fin.isLt _, (Fin.isLt _).trans_le names, Fin.isLt _]
  have inputs : x.1 = x'.1 :=
    Prod.ext ((Fintype.equivFin _).injective (Fin.ext (e (.inl true)))) (Fin.ext (e (.inl false)))
  have tokens : x.2 = x'.2 :=
    funext fun g => (wordCode N).equiv.injective (funext fun k => Fin.ext (e (.inr (g, k))))
  rw [inputs, tokens]

variable (𝓡 : Regions 𝒯 n (𝒯.V t) (Bits N) (𝒯.V t × Fin (2 ^ N))) {cells : Ω → ι → ℕ} (small : ∀ ω i, cells ω i < 2 ^ N)

/-- Each region has its own formulas. They have the names built in, and read a cell only for those children that have an
input. -/
def reading : 𝓡.Reading nameAndInput fun ω u => (u, ⟨T.read (cells ω) u, T.read_lt (small ω) u⟩) where
  Kind := 𝓡.Branch × 𝒯.V n
  View := Ω
  Cell k := {c // (T.input (𝓡.child k.1 (k.2, c))).isSome}
  kind b v := (b, v)
  view _ _ ω := ω
  cells k ω c := T.read (cells ω) (𝓡.child k.1 (k.2, c))
  branch k := k.1
  input k ω := (fun c => (𝓡.child k.1 (k.2, c), ⟨_, T.read_lt (small ω) (𝓡.child k.1 (k.2, c))⟩), 𝓡.place k.1 k.2)
  branch_kind _ _ := rfl
  input_view _ _ _ := rfl
  stored k := by
    rintro (⟨c, _ | _⟩ | p)
    · by_cases h : (T.input (𝓡.child k.1 (k.2, c))).isSome
      · exact .inl ⟨⟨c, h⟩, fun _ => rfl⟩
      · exact .inr ⟨0, fun ω => congrArg (Option.elim · 0 (cells ω)) (Option.not_isSome_iff_eq_none.1 h)⟩
    · exact .inr ⟨Fintype.equivFin _ (𝓡.child k.1 (k.2, c)), fun _ => rfl⟩
    · exact .inr ⟨(𝓡.place k.1 k.2 p).toNat, fun _ => rfl⟩

theorem isCell_read (cells : Ω → ι → ℕ) (v : 𝒯.V t) : IsCell cells fun ω => T.read (cells ω) v := by
  unfold read
  obtain _ | i := T.input v
  exacts [.inr ⟨0, fun _ => rfl⟩, .inl ⟨i, fun _ => rfl⟩]

/-- Each input is read by only one region. -/
theorem sum_card_cell [Fintype ι] (b : 𝓡.Branch) :
    ∑ v, Fintype.card {c // (T.input (𝓡.child b (v, c))).isSome} ≤ Fintype.card ι := by
  refine le_trans (le_of_eq ?_) T.card_inputs
  simp only [Fintype.card_subtype, card_filter]
  rw [← (𝓡.child b).sum_comp, Fintype.sum_prod_type]

end WithInputs

/-! ## Arithmetic -/

/-- Regions of `2 ^ e` tables, each on `r` cells, are small enough to shrink. -/
private theorem eventually_suffice (r C c : ℕ) {few : ℕ → ℕ} (hfew : QuasiPolyBounded few) : ∀ᶠ u in atTop,
    ∀ {p : Rates} {δ e : ℕ}, r + 2 + C + c + 1 + e ≤ p.degree → p.degree ≤ 2 ^ u → p.rounds + u ≤ δ →
      p.Suffice (wordCode (2 ^ (2 * δ))) c (δ + u) (δ + u + p.rounds)
        ((mag (2 * δ) ^ r * (r * mag (2 * δ) + mag (2 * δ) + 2) + 1) * 2 ^ (C * 2 ^ (2 * δ))) (r + 2 + C) (2 ^ e)
        (2 ^ e) (few (2 ^ (2 * δ))) := by
  obtain ⟨δ₀, hfew⟩ := eventually_atTop.1 (eventually_le_mag hfew 2)
  have poly : PolyBounded fun Y => ((Y ^ r * (r * Y + Y + 2) + 1) * Y ^ C + Y + 2) ^ c := by fun_prop
  filter_upwards [eventually_le_mag_add poly, eventually_ge_atTop (δ₀ + 2)] with u size hu p δ e region degree large
  have E : 2 ^ e ≤ mag u := two_pow_le_mag (x := u) (by omega)
  exact
    { base := two_pow_le_mag le_rfl
      token := (le_two_pow le_rfl).trans (mul_one _).ge
      size := le_mag (le_trans (by rw [pow_mul' 2 C, ← mag]; gcongr; exact le_mag E) (size (2 * δ)))
      degree := le_of_eq_of_le (by simp only [wordCode]; ring) (mul_le_two_pow Nat.lt_two_pow_self.le le_rfl region)
      few := add_le_mag (add_le_mag (z := δ + 1) (hfew δ (by omega) _ le_rfl) E) (four_pow_le_mag δ)
      rounds := le_rfl
      wide := le_two_pow le_rfl }

private theorem price_le {R₀ R₁ : Rounds} {c u b o x : ℕ} (hc : c < u) (h₀ : R₀.total ≤ 1 / (2 ^ x : ℕ))
    (h₁ : R₁.total * 2 ^ x ≤ 2 ^ o) :
    (((R₀.scale (2 ^ u / 2 ^ b) (by positivity)).append R₁).scale c c.cast_nonneg).total * 2 ^ x ≤ 2 ^ (o + 2 * u) := by
  rw [le_div_iff₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat] at h₀
  calc _ = c * (2 ^ u / 2 ^ b * (R₀.total * 2 ^ x) + R₁.total * 2 ^ x) := by
        simp only [Rounds.scale_total, Rounds.append_total]; ring
    _ ≤ c * (2 ^ u + 2 ^ o) := by
        gcongr _ * (?_ + ?_)
        exact (mul_le_of_le_one_right (by positivity) h₀).trans (div_le_self (by positivity) (one_le_pow₀ one_le_two))
    _ ≤ _ := mod_cast mul_le_two_pow (z := o + 2 * u) c.lt_two_pow_self.le
        (add_le_two_pow (x := u) (y := o) (z := o + u + 1) le_rfl le_rfl)

private theorem target_le {c C J u b o x top : ℕ} (hc : c * (C + 1) ≤ 2 ^ u) (hJ : J + 1 ≤ 2 ^ u) :
    (c * (2 ^ u / 2 ^ b * ((C * (J + 1) ^ 2 + 1) * top : ℕ) + 2 ^ o * x) : ℝ) ≤
      2 ^ (4 * u) * top / 2 ^ b + 2 ^ (o + u) * x := by
  have stages : c * (C * (J + 1) ^ 2 + 1) ≤ 2 ^ u * (2 ^ u) ^ 2 :=
    calc _ ≤ c * (C * (J + 1) ^ 2 + (J + 1) ^ 2) := by gcongr c * (_ + ?_); exact Nat.one_le_pow _ _ J.succ_pos
      _ = c * (C + 1) * (J + 1) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have := (Nat.le_mul_of_pos_right c C.succ_pos).trans hc
  calc _ = ((c * (C * (J + 1) ^ 2 + 1) : ℕ) * 2 ^ u * top / 2 ^ b + 2 ^ o * c * x : ℝ) := by push_cast; ring
    _ ≤ (2 ^ u * (2 ^ u) ^ 2 : ℕ) * 2 ^ u * top / 2 ^ b + 2 ^ o * (2 ^ u : ℕ) * x := by
      gcongr ((?_ : ℕ) : ℝ) * _ * _ / _ + _ * ((?_ : ℕ) : ℝ) * _
    _ = _ := by push_cast; ring

/-! ## The step -/

/-- **If small formulas shrink, then large tilings do.** We take so many stages that the overhead for the strings of a
region is no more than what is left of its degree. -/
theorem DividesIntoRegions.tilingsSimplify (regions : 𝒯.DividesIntoRegions) : ∀ᶠ c in atTop, ∀ᶠ u in atTop,
    ∀ {p : Rates} {J δ : ℕ} (_shrinks : Shrinks p) (_stages : p.gain + p.overhead = J)
      (_region : c * (J + 1) ≤ p.degree) (_degree : p.degree ≤ 2 ^ u)
      (_large : 2 * p.rounds + p.degree + p.blowup + 4 * u ≤ δ),
      ∃ R : Rounds, R.count ≤ 2 ^ (p.rounds + u + 1) ∧ R.total * 2 ^ (2 * δ) ≤ 2 ^ (p.overhead + 2 * u) ∧
        ∀ n, n + J ≤ 2 ^ u → 𝒯.TilingsSimplify R (n + J) δ (δ + 2 * p.rounds + 4 * u) (2 * (δ + p.growth + 2 * u))
          (2 ^ (p.blowup + p.degree + u) * Fintype.card (𝒯.V (n + J)))
          fun x => 2 ^ (4 * u) * Fintype.card (𝒯.V (n + J)) / 2 ^ p.gain + 2 ^ (p.overhead + u) * x := by
  obtain ⟨C₁, C, few, hfew, regions⟩ := regions.2
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card (Bool ⊕ Option 𝒯.Gen × Fin 1) = r := ⟨_, rfl⟩
  obtain ⟨c₁, mosaic⟩ := (Regions.eventually_exists_mosaic 𝒯).exists
  obtain ⟨c₂, collect⟩ := (Mosaic.eventually_simplifies 𝒯.Gen).exists
  filter_upwards [eventually_ge_atTop (r + 2 + C₁ + c₁ + 1 + C)] with c hc
  filter_upwards [eventually_suffice r C₁ c₁ hfew, 𝒯.eventually_card_le, eventually_ge_atTop (c₂ * (C + 1)),
    eventually_ge_atTop (c + c₂ + 6)] with u suffice vertices hu' hu p J δ shrinks stages region degree large
  specialize vertices u
  have hJ := (Nat.le_mul_of_pos_left _ (by omega)).trans (region.trans degree)
  replace region : r + 2 + C₁ + c₁ + 1 + C * (J + 1) ≤ p.degree := by
    linarith only [region, Nat.mul_le_mul_right (J + 1) hc, Nat.zero_le ((r + 2 + C₁ + c₁ + 1) * J)]
  have E : 2 ^ (C * (J + 1)) ≤ mag u := two_pow_le_mag (x := u) (by omega)
  obtain ⟨R₀, count₀, price₀, regions⟩ := regions J (2 ^ (2 * δ)) (le_two_pow le_rfl)
  obtain ⟨R₁, shrink⟩ := shrinks (δ + u) (by omega)
  have count : R₀.count + R₁.count ≤ 2 ^ (p.rounds + u + 1) :=
    add_le_two_pow (x := u) (by rw [mul_add_one] at region; omega) shrink.count_le
  have room := suffice (p := p) (δ := δ) region degree (by omega)
  refine ⟨((R₀.scale (2 ^ u / 2 ^ p.gain) (by positivity)).append R₁).scale c₂ c₂.cast_nonneg, count,
    price_le (by omega) price₀ ((R₁.total_mul_le (by omega)).trans shrink.total_le),
    fun n level Ω ι _ cells T small => ?_⟩
  -- Divide the tiling into regions, shrink them, and collect.
  obtain ⟨𝓡, cost, D⟩ := regions n _ _ _ _ _ _ (T.isTemplate hr (le_mag (vertices _ level)))
  have branches := (D.cards (Fintype.card 𝓡.Branch) (by simp)).trans E
  have rate : ((r + 2 + C₁ : ℕ) / 2 ^ p.gain + c₁ * 2 ^ p.overhead * (1 : ℕ) / 2 ^ J : ℝ) ≤ 2 ^ u / 2 ^ p.gain :=
    calc _ = ((r + 2 + C₁ + c₁ : ℕ) / 2 ^ p.gain : ℝ) := by rw [← stages, pow_add]; push_cast; field_simp
      _ ≤ _ := by gcongr; exact_mod_cast le_two_pow_of_le
  obtain ⟨M, represents⟩ := mosaic D (T.reading 𝓡 small) shrink room
    (fun _ ω _ => (T.read_lt (small ω) _).trans_le room.base)
    (fun _ => (Fintype.card_subtype_le _).trans (D.cards _ (by simp))) (T.sum_card_cell 𝓡)
    ((Fintype.card_prod ..).trans_le (mul_le_mag branches (vertices n (by omega)))) (by positivity) rate
  have dimension : Fintype.card 𝓡.Check + (R₀.count + R₁.count) * 3 + 1 ≤ 2 ^ (p.rounds + u + 4) := by
    have := D.checks.trans (le_two_pow (x := u) (z := p.rounds + u + 1) (by omega))
    have := (p.rounds + u).two_pow_pos
    rw [pow_add _ _ 4]
    omega
  refine (collect represents (fun _ _ _ => T.isCell_read cells _) (le_mag branches) (vertices n (by omega))
    (le_mag_of_le_two_pow le_rfl) dimension (le_two_pow le_rfl) (by omega)).mono (by omega) (by omega) ?_
    (target_le (le_two_pow_of_le hu') hJ)
  rw [mul_comm (Fintype.card _), ← mul_assoc]
  exact Nat.mul_le_mul (mul_le_two_pow c₂.lt_two_pow_self.le le_rfl)
    ((Nat.le_mul_of_pos_right _ J.two_pow_pos).trans (𝒯.card_mul_le n J))

/-- The lowest level from `J` on that has room for `m` is not much larger than it must be. -/
theorem exists_level (𝒯 : Tower) {J U m : ℕ} (hJ : J ≤ U) (hm : m ≤ 2 ^ (𝒯.growth * U)) :
    ∃ n, n + J ≤ U ∧ m ≤ 2 ^ (𝒯.growth * (n + J)) ∧
      2 ^ (𝒯.growth * (n + J)) ≤ 2 ^ 𝒯.growth * m + 2 ^ (𝒯.growth * J) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  induction n with
  | zero => exact ⟨0, le_rfl, hm, by simp⟩
  | succ n ih =>
    obtain le | lt := le_or_gt m (2 ^ (𝒯.growth * (n + J)))
    · exact (ih le_add_self le).imp fun _ h => ⟨by omega, h.2⟩
    · exact ⟨n + 1, le_rfl, hm, le_add_right (le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ lt.le))⟩

/-- **The step of the recursion.** -/
theorem DividesIntoRegions.step (regions : 𝒯.DividesIntoRegions) : ∃ c > 0, ∀ᶠ u in atTop,
    ∀ {p : Rates} (gain : ℕ), Shrinks p → p.gain = gain + 5 * u → c * (p.gain + p.overhead + 1) ≤ p.degree →
      p.degree ≤ 2 ^ u →
      Shrinks { degree := 2 ^ u, gain, growth := p.growth + 7 * u, blowup := p.blowup + 2 * p.degree + 3 * u,
                overhead := p.degree + 2 * u, rounds := 2 * p.rounds + p.degree + p.blowup + 9 * u } := by
  obtain ⟨c, tilings, hc⟩ := (regions.tilingsSimplify.and (eventually_gt_atTop 𝒯.growth)).exists
  refine ⟨c, by omega, ?_⟩
  filter_upwards [tilings, 𝒯.eventually_simplifies, eventually_ge_atTop (Fintype.card (𝒯.V 0) + 𝒯.growth + 2)]
    with u tilings embed hu p gain shrinks hgain region degree δ hδ
  dsimp only at hδ
  generalize stages : p.gain + p.overhead = J at region
  have hJ := (Nat.le_mul_of_pos_left _ (by omega)).trans region
  obtain ⟨R, count, price, tilings⟩ := tilings (δ := δ + 5 * u) shrinks stages region degree (by omega)
  refine ⟨(Rounds.free 1).append R, ?_, ?_, fun {Ω ι _ cells m f} small cheap fits => ?_⟩ <;> dsimp only
  · exact add_le_two_pow (x := 0) le_rfl count
  · rw [Rounds.append_total, Rounds.free_total, zero_add]
    exact (R.total_mul_le (by omega)).trans (price.trans (pow_le_pow_right₀ one_le_two (by omega)))
  obtain ⟨n, level, fits, tight⟩ :=
    𝒯.exists_level (J := J) (U := 2 ^ u) (by omega) (le_two_pow fits (Nat.le_mul_of_pos_left _ 𝒯.growth_pos))
  have vertices : Fintype.card (𝒯.V (n + J)) ≤ 2 ^ u * (m + Fintype.card ι + 2 ^ p.degree) :=
    calc _ ≤ Fintype.card (𝒯.V 0) * (2 ^ 𝒯.growth * (m + Fintype.card ι + 2 ^ p.degree)) := by
          rw [𝒯.card_vertex, mul_add _ _ (2 ^ p.degree), ← pow_add]
          have := Nat.mul_le_mul hc.le (J.le_add_right 1)
          exact Nat.mul_le_mul_left _ (tight.trans (Nat.add_le_add_left (le_two_pow le_rfl) _))
      _ ≤ _ := (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (mul_le_two_pow Nat.lt_two_pow_self.le le_rfl))
  have m1 := cheap.one_le.2
  refine (embed (tilings n level) level (by omega) small cheap fits).mono (by omega) (by omega) ?_ ?_ <;>
    generalize Fintype.card ι = x at vertices ⊢
  · have : m + x + 2 ^ p.degree ≤ 2 ^ (p.degree + u) * (m + x) :=
      calc _ ≤ (1 + 2 ^ p.degree) * (m + x) := by
            linarith only [Nat.mul_le_mul_left (2 ^ p.degree) (le_add_right (c := x) m1)]
        _ ≤ _ := Nat.mul_le_mul_right _ (add_le_two_pow (x := 0) le_rfl le_rfl)
    exact (Nat.mul_le_mul_left _ (vertices.trans (Nat.mul_le_mul_left _ this))).trans_eq (by ring)
  have overhead : x + 2 ^ p.degree + 2 ^ (p.overhead + u) * x ≤ 2 ^ (p.degree + 2 * u) * (x + 1) := by
    have h₁ : 1 + 2 ^ (p.overhead + u) ≤ 2 ^ (p.degree + 2 * u) := add_le_two_pow (x := 0) le_rfl le_rfl
    have h₂ : 2 ^ p.degree ≤ 2 ^ (p.degree + 2 * u) := le_two_pow le_rfl
    linarith only [Nat.mul_le_mul_right x h₁, h₂]
  calc _ ≤ (2 ^ (4 * u) * (2 ^ u * (m + x + 2 ^ p.degree) : ℕ) / 2 ^ p.gain + 2 ^ (p.overhead + u) * x : ℝ) := by gcongr
    _ = m / 2 ^ gain + ((x + 2 ^ p.degree) / 2 ^ gain + 2 ^ (p.overhead + u) * x) := by
        rw [hgain]; push_cast; field_simp; ring
    _ ≤ m / 2 ^ gain + (x + 2 ^ p.degree + 2 ^ (p.overhead + u) * x) := by
        gcongr _ + (?_ + _); exact div_le_self (by positivity) (one_le_pow₀ one_le_two)
    _ ≤ _ := add_le_add le_rfl (mod_cast overhead)

end ThresholdCircuits.Tower
