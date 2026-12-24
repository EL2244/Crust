import PowerBound
/-! The leaf, written out: columns read through a key, seeds from one bit string, one response over `K`,
`ζ` refused in `K`, the second polynomial over `B`, both tests packed and merged on powers of `γ`. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels

/-- `ζ^(2^64) ≠ ζ` makes `ζ` a generator of a field of degree 8 over the field with `2^16` elements. -/
theorem generator_off {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
    (h8 : finrank B F = 8) {ζ : F} (h : ζ ^ Fintype.card B ^ 4 ≠ ζ) : IsGenerator B ζ := by
  by_contra hn
  set E := IntermediateField.adjoin B {ζ} with hE
  have h1 := finrank_mul_finrank B E F
  have h2 : finrank E F ≠ 1 := fun e => hn (IntermediateField.finrank_eq_one_iff_eq_top.1 e)
  have : Fintype E := Fintype.ofFinite _
  obtain ⟨c, hc⟩ : finrank B E ∣ 4 := by
    rw [h8] at h1
    have a : finrank B E ≤ 8 := Nat.le_of_dvd (by norm_num) ⟨_, h1.symm⟩
    generalize finrank B E = d at *
    interval_cases d <;> omega
  have h3 := FiniteField.pow_card_pow c (⟨ζ, IntermediateField.mem_adjoin_simple_self B ζ⟩ : E)
  rw [card_eq_pow_finrank (K := B), ← pow_mul, ← hc] at h3
  exact h (by simpa using congrArg Subtype.val h3)

variable {B K F Pos Col O St : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra K F]
  [Algebra B F] [IsScalarTower B K F] [Algebra (ZMod 2) K] [Fintype B] [Fintype F] [CharP F 2]
  [Fintype Pos] {Dom : Finset B}

/-- Parameters: `w` rows of degree below `k = 16 H`, seeds of 64 bits, `t` strata, `v ∉ K`. -/
structure Leaf (B K F Pos : Type) [Field B] [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    (Dom : Finset B) (w H r t : ℕ) where
  bit : Fin 64 → K
  bit_indep : LinearIndependent (ZMod 2) bit
  pos : Fin (r + 1) × Bool × Fin 64 → Pos
  pos_inj : pos.Injective
  σ : Split B B (Fin 4 → Bool) (2 ^ 4)
  σ_eq : σ.sg = tower B 4
  basis_eq : ∀ u, (σ.b u : B[X]) = ∏ j, bif u j then tower B j else 1
  v : F
  v_out : v ∉ Set.range (algebraMap K F)
  str : Fin t → Finset Dom
  disjoint : Pairwise fun q q' => Disjoint (str q) (str q')

variable {w H r t : ℕ} (Λ : Leaf B K F Pos Dom w H r t)

/-- `z_i = ∑_j ξ_j α_j^i X_j`. -/
noncomputable def Leaf.z (ans : Pos → ZMod 2) (i : Fin w) : K[X] :=
  ∑ j : Fin (r + 1), C ((∑ a, ans (Λ.pos (j, false, a)) • Λ.bit a) *
    (∑ a, ans (Λ.pos (j, true, a)) • Λ.bit a) ^ (i : ℕ)) * (cantor B j).map (algebraMap B K)

/-- The end of `Π₀`: weights `y'_i y''_u` and the set of `h` that pass the check on `v`. -/
structure End (F : Type) [Field F] (w : ℕ) where
  y : Fin w → F
  y' : (Fin 4 → Bool) → F
  adm : Set F[X]

/-- All messages and coins up to the points. -/
structure Leaf.View (O : Type) where
  U₀ : Dom → K
  U : Fin w → Dom → B
  ans : Pos → ZMod 2
  g : K[X]
  o : O
  h : F[X]
  ζ : F
  g₂ : B[X]
  x : ∀ q, Λ.str q
  γ : F

variable {Λ} (p : Λ.View O) (c : End F w)
/-- `𝖲(x) = [∑_u y''_u X*_u(x) · ∑_i y'_i U_i(x)](σ₄(x))`. -/
noncomputable def Leaf.View.target (x : Dom) : B :=
  (rep B p.ζ ((∑ u, c.y' u * algebraMap B F (ev (∏ j, bif u j then 1 else 1 + tower B j) x)) *
    ∑ i, c.y i * algebraMap B F (p.U i x))).eval (ev Λ.σ.sg x)

/-- Clear checks: `v` on `h`; `ζ ∉ K`; `Ψ(g₂) = h(ζ)`. -/
def Leaf.View.clear : Prop := p.h ∈ c.adm ∧ p.ζ ^ Fintype.card B ^ 4 ≠ p.ζ ∧
  aeval p.ζ (Λ.σ.cmp p.g₂ fun _ => true) = p.h.eval p.ζ

/-- The merged claim. -/
def Leaf.View.merged : Prop := ∑ q : Fin t, p.γ ^ ((q : ℕ) + 1) *
  (algebraMap K F (p.U₀ (p.x q) + ev p.g (p.x q).1 +
      ∑ i, ev (Λ.z p.ans i) (p.x q).1 * algebraMap B K (p.U i (p.x q))) +
    Λ.v * algebraMap B F (p.target c (p.x q) + ev p.g₂ (p.x q).1)) = 0

variable (Λ)
/-- The leaf. `st` holds statement and column key; `off`, `row` read a stored column through it. -/
noncomputable def Leaf.proto (off : St → Col → K) (row : St → Col → Fin w → B) (π : St → Proto O)
    (cl : O → End F w) (ε₁ εζ εq : ℝ≥0) (later : St → Λ.View O → Proto Prop)
    (A : Solver (2 ^ 4 * H) r Dom (Fin w) Unit) (pr : Projection B H) :
    Proto (Outcome St (Table B ((Fin w × Unit) × (Fin 4 → Bool)) H)) :=
  .send St fun st =>
  .send (Dom → Col) fun col =>
  .coin ε₁ (Pos → ZMod 2) fun ans =>
  .send (degreeLT K (2 ^ 4 * H + r)) fun g =>
  (π st).bind fun o =>
  .send (degreeLT F H) fun h =>
  .coin εζ F fun ζ =>
  .send (degreeLT B (2 ^ 4 * H + 127)) fun g₂ =>
  .coin εq ((∀ q, Λ.str q) × F) fun c =>
  let p : Λ.View O := ⟨fun x => off st (col x), fun i x => row st (col x) i, ans, g, o, h, ζ, g₂, c.1, c.2⟩
  (later st p).bind fun acc => .done ⟨st, p.clear (cl o) ∧ acc,
    some fun j => pr.pr (Λ.σ.cmpRat (A.fracs (fun i _ => p.U i) (agree (s := 1) (fun _ (_ : Unit) => p.U₀)
      (fun i _ => p.U i) (fun _ => Λ.z ans) fun _ _ => g) j.1) j.2)⟩

lemma Leaf.top (f : B[X]) : Λ.σ.lam LinearMap.id f = Λ.σ.cmp f fun _ => true := by
  have := Λ.σ.lamOf_asm (LinearMap.id.comp ((lcoeff B (2 ^ 4 - 1)).restrictScalars B))
    (∏ j : Fin 4, bif true then 1 else 1 + tower B j) (Λ.σ.cmp f)
  simp only [← Λ.σ.lam_eq, (tower_dual Λ.σ_eq Λ.basis_eq).2 fun _ => true] at this
  simpa [Λ.σ.asm_cmp] using this

lemma Leaf.point (p : Λ.View O) (hζ : IsGenerator B p.ζ) (x : Dom) :
    ∑ i : Fin w × Unit, ev (Λ.σ.multiplier (fun u => ∏ j, bif u j then 1 else 1 + tower B j)
      (fun j => c.y j.1.1 * c.y' j.2) p.ζ i) x * p.U i.1 x = p.target c x := by
  have := rep_unique hζ (q := ∑ i, ∑ u : Fin 4 → Bool, C (ev (∏ j, bif u j then 1 else 1 + tower B j) x
      * p.U i x) * rep B p.ζ (c.y i * c.y' u)) (deg_sum_lt _ fun i _ =>
    deg_sum_lt _ fun v _ => deg_mul_lt (natDegree_C _).le (rep_spec hζ _).1 le_rfl)
  rw [Leaf.View.target, show (∑ u, c.y' u * algebraMap B F (ev (∏ j, bif u j then 1 else 1 + tower B j) x)) *
    ∑ i, c.y i * algebraMap B F (p.U i x) = _ from ?_, this]
  · simp only [Fintype.sum_prod_type, Fintype.sum_unique, Split.multiplier, ev_sum, ev_mul, sum_mul,
      eval_finsetSum, eval_mul, eval_C, ← comp_eq_aeval]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by rw [ev, ev, ev, eval_comp]; ring
  · simp only [map_sum, map_mul, aeval_C, (rep_spec hζ _).2]
    rw [sum_mul_sum, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

/-- **The leaf is knowledge sound**, given `Π₀` sound for fixed tables (`s1`) and last rounds that
prove the merged claim (`hl`). -/
theorem Leaf.knowledge (h8 : finrank B F = 8) (hw : 1 ≤ w) (hH : 0 < H) {As : ℕ}
    (hA : max (2 ^ 4 * H + 3 * r) (2 ^ 4 * H + 1) ≤ As) {ε₁ εζ εq : ℝ≥0}
    (h₁ : (w / 2 ^ 64) ^ (r + 1) * bin #Dom As (2 ^ 4 * H + r) (r + 1) ≤ ε₁)
    (hζ : (H + r - 1 : ℕ) / (Fintype.card F : ℝ) ≤ εζ)
    (hq : ((max As (2 ^ 4 * H + 127 + r) - 1 : ℕ) / t) ^ t / ∏ q, (#(Λ.str q) : ℝ) +
      t / Fintype.card F ≤ εq)
    (off : St → Col → K) (row : St → Col → Fin w → B) {π : St → Proto O} {cl : O → End F w}
    {Rel : St → Table B ((Fin w × Unit) × (Fin 4 → Bool)) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => (cl o).y j.1.1 * (cl o).y' j.2) fun o => (cl o).adm)
    {later : St → Λ.View O → Proto Prop} (hl : ∀ st (p : Λ.View O), p.g.degree < (2 ^ 4 * H + r : ℕ) →
      p.g₂.degree < (2 ^ 4 * H + 127 : ℕ) → ¬ p.merged (cl p.o) → (later st p).RBR Not)
    (A : Solver (2 ^ 4 * H) r Dom (Fin w) Unit) (pr : Projection B H) :
    (Λ.proto off row π cl ε₁ εζ εq later A pr).Knowledge Rel := by
  have hd := tower_dual Λ.σ_eq Λ.basis_eq
  have hZ : ∀ ζ ∈ ({ζ | ζ ^ Fintype.card B ^ 4 ≠ ζ} : Finset F), IsGenerator B ζ := fun ζ h =>
    generator_off h8 (mem_filter.1 h).2
  have h1 : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun ans (_ : Fin 1) => Λ.z ans) _ As
      (CommonDenom (2 ^ 4 * H) r) ε₁ := fun U₀ _ U => by
    have := basic_powers_bits U₀ hw (Nat.mul_pos Λ.σ.pos hH) Λ.bit_indep
      (pos := fun q => Λ.pos (q.1.2, q.2)) (fun a b e => by
        have := Prod.mk.inj (Λ.pos_inj e)
        exact Prod.ext (Prod.ext (Subsingleton.elim _ _) this.1) this.2) cantor_deg U hA
    simp only [one_mul] at this
    refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) (this.trans h₁)
    exact (q g hg S hS hA).1
  intro st col
  obtain ⟨bad, b1, b2⟩ := commit_state (St := Unit) (L := B) A h1 (fun _ _ => second_polynomial_sound Λ.σ hH
    pr (Φ := fun o ζ p => aeval ζ (Λ.σ.lam LinearMap.id p)) (d := 127)
    (fun o ζ h => (show finrank B F * 2 ^ 4 - 1 = 127 by rw [h8]; rfl) ▸ realisation_dual Λ.σ (hZ ζ h) hd _)
    (s1 st))
    (⟨fun _ _ x => off st (col x), trivial⟩, fun i _ x => row st (col x) i)
  refine ⟨bad, b1, fun ans hχ g => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    ((Proto.rbr_bind _ _).1 (b2 ans hχ (fun _ _ => g) ()))).mono fun o ho h => ?_)⟩
  obtain ⟨bz, c1, c2⟩ := ho h
  refine refuse hζ (bad := bz) (by
    simpa only [finrank_self, one_mul, NNReal.coe_div, NNReal.coe_natCast] using c1) (fun ζ hz g₂ => ?_) fun ζ hz g₂ =>
    Proto.rbr_coin_of_forall fun c => (Proto.rbr_bind _ _).2
      (Proto.rbr_of_forall (fun _ q => (hz (mem_filter.2 ⟨mem_univ _, q.1.2.1⟩)).elim) _)
  have h5 := c2 ζ hz g₂
  rw [Proto.RBR] at h5
  let V : (∀ q, Λ.str q) → F → Λ.View O := fun x γ =>
    ⟨fun x => off st (col x), fun i x => row st (col x) i, ans, g, o, h, ζ, g₂, x, γ⟩
  refine merged_tail hq (by positivity) h5 (fun T hT => points_strata _ Λ.disjoint _ T (by omega))
    (merged := fun x γ => (V x γ).clear (cl o) ∧ (V x γ).merged (cl o)) (fun x hx => ?_) fun c hc =>
    (Proto.rbr_bind _ _).2 ?_
  · by_cases hc : (V x 0).clear (cl o)
    swap
    · exact (Pr_false fun γ q => hc q.1).trans_le (by positivity)
    refine (Pr_mono fun γ q => (zero_add _).trans q.2).trans (Pr_powers (e := fun q =>
      algebraMap K F ((V x 0).U₀ (x q) + ev (V x 0).g (x q).1 +
        ∑ i, ev (Λ.z ans i) (x q).1 * algebraMap B K ((V x 0).U i (x q))) +
      Λ.v * algebraMap B F ((V x 0).target (cl o) (x q) + ev (V x 0).g₂ (x q).1))
      fun e => hx ⟨⟨hc.1, by simp only [Λ.top]; exact hc.2.2⟩, ?_⟩)
    have c2 : CharP K 2 := (algebraMap K F).charP (algebraMap K F).injective 2
    have c3 : CharP B 2 := (algebraMap B F).charP (algebraMap B F).injective 2
    have key : ∀ (e₁ : K) (e₂ : B), algebraMap K F e₁ + Λ.v * algebraMap B F e₂ = 0 → e₁ = 0 ∧ e₂ = 0 :=
      fun e₁ e₂ h => by
        have : e₂ = 0 := by_contra fun h2 => Λ.v_out ⟨-e₁ / algebraMap B K e₂, by
          rw [map_div₀, map_neg, ← IsScalarTower.algebraMap_apply, div_eq_iff (by simpa using h2)]
          linear_combination -h⟩
        simpa [this] using h
    rintro _ ⟨q, rfl⟩
    obtain ⟨k1, k2⟩ := key _ _ (e.2 q)
    refine ⟨?_, fun E hE => ?_⟩
    · rw [add_right_comm, CharTwo.add_eq_zero] at k1
      simpa [agree] using k1.symm
    · rw [Set.mem_singleton_iff.1 hE, linEq_at_point]
      exact (CharTwo.add_eq_zero.1 k2).symm.trans (Λ.point (cl o) (V x 0) (hZ ζ ζ.2) (x q)).symm
  · rcases hc with ⟨_, ⟨⟩, hc⟩ | hc
    · exact Proto.rbr_of_forall (fun _ _ => ⟨_, rfl, hc⟩) _
    · rcases not_and_or.1 hc with hc | hc
      · exact Proto.rbr_of_forall (fun _ q => (hc q.1).elim) _
      · exact (hl st _ (mem_degreeLT.1 g.2) (mem_degreeLT.1 g₂.2) hc).mono fun _ hn q => (hn q.2).elim
end TowerLevels
