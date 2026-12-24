import Superquadratic.PolynomialTime.Tseitin
import Superquadratic.Definitions.Tautologies
/-!
# The tautologies can be written down in polynomial time

The definition of the constraints is already a program. Its loops run over O(μ) values, over the sites, or over the N
addresses, and N is polynomial in n. The codes given here to sites and variables are internal to that program.
-/
noncomputable section
namespace Superquadratic
open ProofSystems.Frege Complexity

instance : Coded Part := .comap Part.ctorIdx (by rintro (_ | _ | _) (_ | _ | _) <;> decide)
instance : Coded Corner := .comap Corner.ctorIdx (by rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> decide)

instance [Parameters] : Coded Site := .comap (fun x => (x.column, x.height)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance [Parameters] : Coded Bucket :=
  .comap (fun B => (B.site, B.stage, B.address)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

instance [Parameters] : Coded Variable where
  enc
    | .table t j k => tagged 0 (enc (t, j, k))
    | .occupied B p => tagged 1 (enc (B, p))
    | .tile B p c part k => tagged 2 (enc (B, p, c, part, k))
  enc_injective := by rintro (_ | _ | _) (_ | _ | _) <;> simp [enc_injective.eq_iff]

section
variable {α : Type} {e : α → Tree} {P : α → Parameters} {B : ∀ a, @Bucket (P a)} {p : ∀ a, @Position (P a)}
  {k : ∀ a, Fin (21 * @μ (P a))}

@[ptime] theorem ptime_table {t : α → Fin 7} {j : ∀ a, @Index (P a)} (ht : PTime e t) (hj : PTime e j) (hk : PTime e k) :
    PTime e fun a => @Variable.table (P a) (t a) (j a) (k a) := (ht.pair (hj.pair hk)).tagged 0

@[ptime] theorem ptime_occupied (hB : PTime e B) (hp : PTime e p) :
    PTime e fun a => @Variable.occupied (P a) (B a) (p a) := (hB.pair hp).tagged 1

@[ptime] theorem ptime_tile {c : α → Corner} {part : α → Part} (hB : PTime e B) (hp : PTime e p) (hc : PTime e c)
    (hpart : PTime e part) (hk : PTime e k) : PTime e fun a => @Variable.tile (P a) (B a) (p a) (c a) (part a) (k a) :=
  (hB.pair (hp.pair (hc.pair (hpart.pair hk)))).tagged 2

variable {x : ∀ a, @Site (P a)} {i : ∀ a, @Address (P a)}

@[ptime] theorem ptime_site {c : ∀ a, ZMod (@width (P a))} {h : ∀ a, Fin (@H (P a) + 1)} (hc : PTime e c) (hh : PTime e h) :
    PTime e fun a => @Site.mk (P a) (c a) (h a) := hc.pair hh

@[ptime] theorem ptime_column (hx : PTime e x) : PTime e fun a => @Site.column (P a) (x a) := PTree.fst hx
@[ptime] theorem ptime_height (hx : PTime e x) : PTime e fun a => @Site.height (P a) (x a) := PTree.snd hx

@[ptime] theorem ptime_bucket {ℓ : α → ℕ} (hx : PTime e x) (hℓ : PTime e ℓ) (hi : PTime e i) :
    PTime e fun a => @Bucket.mk (P a) (x a) (ℓ a) (i a) := hx.pair (hℓ.pair hi)

theorem ptime_strings {n : α → ℕ} (hn : PTime e n) (many : PTime e fun a => 2 ^ n a) : PTime e fun a => strings (n a) :=
  many.range.map (f := fun a i (k : Fin (n a)) => ((i / 2 ^ k.val : ℕ) : Bit)) (by polytime [PTime.div_pow])

variable (hμ : PTime e fun a => @μ (P a)) (hw : PTime e fun a => @w (P a)) (hH : PTime e fun a => @H (P a))
  (hx : PTime e x) (hi : PTime e i)

include hμ

theorem ptime_tablesConstraint {j : ∀ a, Fin 7 → @Index (P a)} (hj : PTime e j) :
    PTime e fun a => @tablesConstraint (P a) (j a) := by
  simp only [tablesConstraint, equal, constants]
  polytime [ptime_sum]

section
include hx hi

theorem ptime_routing : PTime e fun a => @Condition.routing (P a) (x a) (i a) := by
  simp only [Condition.routing, liesIn, everyIn, someIn, sameLabel, equal, address, tileAt, constants]
  polytime

include hH in
theorem ptime_up : PTime e fun a => @Condition.up (P a) (x a) (i a) := by
  simp only [Condition.up, everyIn, someIn, sameLabel, equal, tileAt, Site.up, Fin.clamp]
  polytime

include hw in
theorem ptime_side : PTime e fun a => @Condition.side (P a) (x a) (i a) := by
  have : PTime e fun a => @width (P a) := by polytime
  have : PTime e fun a => @Site.right (P a) (x a) := by polytime
  simp only [Condition.side, everyIn, sameLabel, equal, tileAt]
  polytime

theorem ptime_sumCondition : PTime e fun a => @Condition.sum (P a) (x a) (i a) := by
  simp only [Condition.sum, everyIn, equal, tileAt, plus]
  polytime

include hw hH in
theorem ptime_top : PTime e fun a => @Condition.top (P a) (x a) (i a) := by
  have : PTime e fun a => @width (P a) := by polytime
  have : PTime e fun a => @Site.zone (P a) (x a) := by polytime
  have : PTime e fun a => @topMiddle (P a) (@Site.zone (P a) (x a)) := by polytime
  simp only [Condition.top, everyIn, equal, tileAt, ite_apply, entryAt, constants, Pi.zero_apply]
  polytime [Fin.take]

omit hi in
theorem ptime_bottom : PTime e fun a => @Condition.bottom (P a) (x a) := by
  simp only [Condition.bottom, someIn, sameLabel, equal, tileAt, constants, Pi.zero_apply]
  polytime

include hw hH in
theorem ptime_siteConstraint : PTime e fun a => @siteConstraint (P a) (x a) (i a) :=
  have height := (ptime_height hx).finVal
  ptime_and (ptime_routing hμ hx hi) <| ptime_and (ptime_up hμ hH hx hi) <| ptime_and (ptime_side hμ hw hx hi) <|
    ptime_and (ptime_sumCondition hμ hx hi) <|
    ptime_and (.ite (.eq height hH) (ptime_top hμ hw hH hx hi) (ptime_const (.const _)))
      (.ite (.eq height (.const 0)) (ptime_bottom hμ hx) (ptime_const (.const _)))

end

include hw hH in
/-- The constraints can be written down in time polynomial in the dimensions of the cylinder, in μ and in N. -/
theorem ptime_constraints (hN : PTime e fun a => 2 ^ (7 * @μ (P a))) : PTime e fun a => @constraints (P a) := by
  have addresses : PTime e fun a => strings (7 * @μ (P a)) := ptime_strings (by polytime) hN
  have : PTime e fun a => @width (P a) := by polytime
  have : PTime e fun a => @sites (P a) := by polytime
  have : PTime e fun a => @indexTuples (P a) := by polytime
  unfold constraints
  ptime [ptime_siteConstraint, ptime_tablesConstraint]

end

/-- For a fixed κ, the formula τ can be written down in time polynomial in 2^b. -/
theorem ptime_τ (κ : ℕ) {b : ℕ → ℕ} (hb : PTime enc b) (hr : PTime enc fun n => 2 ^ b n) :
    PTime enc fun n => @τ ⟨κ, b n⟩ := by
  have hμ : PTime enc fun n => 2 * b n * κ := by polytime
  have hN : PTime enc fun n => 2 ^ (7 * (2 * b n * κ)) := (hr.two_pow_mul (14 * κ)).congr fun n => by congr 1; ring
  unfold τ
  exact ptime_tseitin (V := fun n => @Variable ⟨κ, b n⟩) <| ptime_constraints (P := fun n => ⟨κ, b n⟩) hμ
    ((PTime.const (@w ⟨κ, 0⟩)).congr fun _ => rfl) ((PTime.const (@H ⟨κ, 0⟩)).congr fun _ => rfl) hN

theorem polyTime_family (κ : ℕ) : PolyTime (family κ) := by
  have hb : PTime enc fun n => max 1 (Nat.log 2 n / (14 * κ + 1)) := by polytime
  have hr : PTime enc fun n => 2 ^ max 1 (Nat.log 2 n / (14 * κ + 1)) :=
    (PTime.const 2).powNat hb <| PBound.two_pow_of_le_log (n := (· + 2)) (PTime.pbound (by polytime)) 1 fun n => by
      rw [one_mul, Nat.log2_eq_log_two]
      exact max_le (Nat.log_pos one_lt_two (by omega)) ((Nat.div_le_self _ _).trans (Nat.log_mono_right (by omega)))
  unfold family
  exact (ptime_τ κ hb hr).polyTime

end Superquadratic
