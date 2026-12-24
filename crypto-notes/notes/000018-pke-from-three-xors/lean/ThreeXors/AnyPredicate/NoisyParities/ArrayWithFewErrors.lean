import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.AnyPredicate.NoisyParities.CoordinatesAndErrorCounts
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Pads.TwoPartDecomposition.TwoPartFormCriterion

/-! # A pseudorandom array with few errors

A table in two parts up to rare errors (`NoisyTwoPart`) gives a pseudorandom array of tables. Each is a two-part form,
as in Definition 18.24, plus a table of errors that has few ones on every subcube in given directions.

This belongs to step 5 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.BiasedNoise.Node Pke.WeakPrfs.Lin Classical

/-- The table has at most J ones on each subcube in the directions G. -/
def FewOnesPerSubcube {n : ℕ} (G : Finset (Fin n)) (J : ℕ) (T : Table (Fin n)) : Prop :=
  ∀ (o : V n) (S : Finset (V n)), (∀ x ∈ S, (∀ c ∉ G, x c = o c) ∧ T x = 1) → #S ≤ J

/-- For all rules D and Z and directions G on suitably disjoint sets, a key of `lam` bits generates 2^n jointly
pseudorandom tables. Each is a two-part form with exponents (La₁, La₂), plus at most J errors on each subcube in the
directions G. There are at most P players, their blocks lie in a set of f coordinates, and G has z coordinates. -/
def HasArrayWithFewErrors (n z f P La₁ La₂ J lam s : ℕ) (ε : ℝ) : Prop :=
  ∃ (Pl : Type) (_ : Fintype Pl), Fintype.card Pl ≤ P ∧
    ∀ (R Q R' Q' G : Finset (Fin n)) (D : Pl → V n → Finset (Fin n)) (Z : Fin 2 → V n → Finset (Fin n)),
      IsRule R Q D → IsRule R' Q' Z →
      Disjoint R Q → Disjoint R Q' → Disjoint Q R' → Disjoint Q Q' → Disjoint R' Q' →
      Disjoint G R → Disjoint G Q → Disjoint G R' → Disjoint G Q' → #G = z → #Q = f →
      ∃ T Er : V n → V lam → Table (Fin n),
        (∀ r k, LocalGenerators.TwoForm D Z La₁ La₂ (T r k)) ∧ (∀ r k, FewOnesPerSubcube G J (Er r k)) ∧
        Pseudorandom s ε fun k r x => T r k x + Er r k x

/-- Read each point as an address, blocks and a row. In the unlikely event that some subcube has more than J errors,
leave out all errors. The last term of the advantage pays for drawing the coins from a string of bits. -/
theorem hasArrayWithFewErrors_of_noisyTwoPart {n z f P La₁ La₂ s : ℕ} {ε : ℝ} (J T₀ : ℕ)
    (twoPart : NoisyTwoPart n (f + 1) P La₁ La₂ (z + 1) s (2 * n) ε) :
    ∃ lam₀, ∀ lam ≥ lam₀,
      HasArrayWithFewErrors n z f P La₁ La₂ J lam s (ε + 2 ^ (2 * n) * (1 / 2 ^ J) + 1 / 2 ^ T₀) := by
  obtain ⟨Pl, _, _, W, _, _, Sec, _, _, J₁, _, J₂, _, F, h, E, Wt, cP, c₁, c₂, prf, bh, rare⟩ := twoPart
  have cO : Fintype.card (V n × V n) = 2 ^ (2 * n) := by simp [two_mul, pow_add]
  -- Draw the shared string and the secrets of all rows from one long key.
  obtain ⟨lam₀, rd⟩ := NoisyTools.exists_round (W × (V n × V n → Sec)) T₀
  refine ⟨lam₀, fun lam hl => ⟨Pl, inferInstance, cP, fun R Q R' Q' G D Z hD hZ d1 d2 d3 d4 d5 g1 g2 g3 g4 hz hf => ?_⟩⟩
  obtain ⟨κ, close⟩ := rd lam hl
  subst hz hf
  -- Lay the table F over the points. `U` holds its entries, and `T` what the two parts predict for them.
  obtain ⟨φ, inj, m₁, m₂, m₃, m₄⟩ := exists_address_blocks_row hD hZ d1 d2 d3 d4 d5 g1 g2 g3 g4
  let two (w : W) (σ : Sec) (x : V n) (y : Pl → V (#Q + 1)) : F2 :=
    ∑ j, ∏ l, h w σ j l x y + ∑ j, E w j x y * Wt w σ j y
  let T (ω : W × (V n × V n → Sec)) (r : V n) : Table (Fin n) := fun x => two ω.1 (ω.2 (r, (φ x).2.2)) (φ x).1 (φ x).2.1
  let U (ω : W × (V n × V n → Sec)) (r : V n) : Table (Fin n) := fun x => F ω.1 (ω.2 (r, (φ x).2.2)) (φ x).1 (φ x).2.1
  -- The points of a subcube differ only in their rows, which err independently. So many errors are unlikely.
  let bad (ω : W × (V n × V n → Sec)) : Prop :=
    ∃ p : V n × V n, J < #((univ.filter fun x : V n => ∀ c ∉ G, x c = p.2 c).filter fun x =>
      F ω.1 (ω.2 (p.1, (φ x).2.2)) (φ p.2).1 (φ p.2).2.1 ≠ two ω.1 (ω.2 (p.1, (φ x).2.2)) (φ p.2).1 (φ p.2).2.1)
  have pb : (unif _).pr bad ≤ 2 ^ (2 * n) * (1 / 2 ^ J) := by
    refine (Law.pr_exists_le_card_mul_const _ fun p =>
      (pr_unif_prod _).trans_le (Law.ex_le_const _ fun w => ?_)).trans_eq (by rw [cO]; push_cast; rfl)
    have := pd_over (univ.filter fun x : V n => ∀ c ∉ G, x c = p.2 c) (fun x => (p.1, (φ x).2.2))
      (fun x hx y hy q => ?_) (fun σ => F w σ (φ p.2).1 (φ p.2).2.1 ≠ two w σ (φ p.2).1 (φ p.2).2.1) (rare w _ _)
      (pd_cube G p.2) J
    · refine le_trans
        (Law.pr_mono _ fun ω q => q.trans_le (card_le_card fun x hx => by simpa only [mem_filter] using hx)) this
    · obtain ⟨a, b⟩ :=
        m₄ x y fun c hc => ((mem_filter.1 (mem_coe.1 hx)).2 c hc).trans ((mem_filter.1 (mem_coe.1 hy)).2 c hc).symm
      exact inj (Prod.ext a (Prod.ext b (Prod.ext_iff.1 q).2))
  -- Different points read different entries of F, so `U` is pseudorandom.
  have pU : Pseudorandom s ε U := by
    have i2 : Function.Injective fun q : V n × V n => ((φ q.2).1, (φ q.2).2.1, q.1, (φ q.2).2.2) := fun q q' e => by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.2.2.1 (inj (Prod.ext e.1 (Prod.ext e.2.1 e.2.2.2)))
    exact ((prf (V n × V n) cO.le).restrict i2).curry
  -- The errors are the difference between `U` and `T`, unless there are too many of them.
  let Er (ω : W × (V n × V n → Sec)) (r : V n) : Table (Fin n) := fun x => if bad ω then 0 else U ω r x + T ω r x
  refine ⟨fun r k => T (κ k) r, fun r k => Er (κ k) r, fun r k => ?_, fun r k o S hS => ?_,
    NoisyTools.pseudorandom_of_close (G := fun ω r x => T ω r x + Er ω r x)
      (NoisyTools.pseudorandom_of_bad pU pb fun ω hω => ?_) close⟩
  -- `T` is a two-part form, since each factor ignores a block, the row or the address.
  · beta_reduce
    generalize κ k = ω
    refine LocalGenerators.twoForm_mk c₁ c₂ (fun j l x => h ω.1 (ω.2 (r, (φ x).2.2)) j l (φ x).1 (φ x).2.1)
      (fun j x => E ω.1 j (φ x).1 (φ x).2.1) (fun j x => Wt ω.1 (ω.2 (r, (φ x).2.2)) j (φ x).2.1) (fun j l x x' q => ?_)
      (fun j x x' q => ?_) (fun j x x' q => ?_) (funext fun x => ?_)
    · obtain ⟨a, b, c⟩ := m₁ l x x' q
      beta_reduce
      rw [← a, ← b]
      exact bh _ _ j l _ _ _ c
    · obtain ⟨a, b⟩ := m₂ x x' q
      beta_reduce
      rw [a, b]
    · obtain ⟨a, b⟩ := m₃ x x' q
      beta_reduce
      rw [a, b]
    · simp only [Pi.add_apply, Finset.sum_apply, Finset.prod_apply, Pi.mul_apply]
      rfl
  -- Each subcube has few errors.
  · beta_reduce at hS
    generalize κ k = ω at hS
    by_cases hb : bad ω
    · refine le_trans (card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_)).le (Nat.zero_le _)
      exact zero_ne_one ((ite_eq_left hb).symm.trans (hS x hx).2)
    refine le_trans (card_le_card fun x hx => ?_) (not_lt.1 fun q => hb ⟨(r, o), q⟩)
    obtain ⟨a, b⟩ := m₄ x o (hS x hx).1
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (hS x hx).1⟩, ?_⟩
    have e : U ω r x + T ω r x = 1 := (ite_eq_right hb).symm.trans (hS x hx).2
    dsimp only
    rw [← a, ← b]
    exact (by decide : ∀ p q : F2, p + q = 1 → p ≠ q) _ _ e
  -- Outside the bad event, the form and the errors add up to `U`.
  · funext r x
    show T ω r x + (if bad ω then 0 else U ω r x + T ω r x) = U ω r x
    rw [ite_eq_right hω]
    exact (by decide : ∀ p q : F2, p + (q + p) = q) _ _

/-- Finitely many properties that each hold for all long enough keys hold together for all long enough keys. -/
theorem exists_common_key_length {N : ℕ} {A : ℕ → ℕ → Prop} (h : ∀ z ≤ N, ∃ l₀, ∀ l ≥ l₀, A z l) :
    ∃ l₀, ∀ l ≥ l₀, ∀ z ≤ N, A z l :=
  Filter.eventually_atTop.1
    ((Filter.eventually_all_finite (Set.finite_Iic N)).2 fun z hz => Filter.eventually_atTop.2 (h z hz))

end NoisyParity
