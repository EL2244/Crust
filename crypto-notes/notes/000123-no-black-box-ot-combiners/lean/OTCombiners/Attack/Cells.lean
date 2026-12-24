import OTCombiners.Candidates.Oracle
import OTCombiners.Conversation.Execution
import Shared.Probability.Birthday
import Shared.Probability.Part
/-!
# Cells and their ideal values (Section 6.1, Lemma 6.2)

The injections are replaced by random functions, whose values are independent. The real oracle keeps each of these
functions that happens to be injective, and draws the others afresh. If all lengths are large, then an item that is seen
has the same value in both, and a valid word is found only by producing it.
-/
noncomputable section
namespace OTCombiners
open Cryptography Function

variable {ι K : Type} {len : ι → ℕ}

/-- What a party can touch. A word has no value; touching it only records that the party has handled it. -/
inductive Item (len : ι → ℕ) (K : Type)
  | cell (i : ι) (τ : Option (Word (len i))) (x : Input (len i))
  | word (i : ι) (τ : Option (Word (len i))) (y : Word (len i))
  | hash (v : K)

/-- A world in which the functions need not be injective. -/
abbrev Functions (len : ι → ℕ) := ∀ i, Option (Word (len i)) → Input (len i) → Word (len i)

def idealValues (f : Functions len × (K → Bool)) : Item len K → Bitstring
  | .cell i τ x => List.ofFn (f.1 i τ x)
  | .word .. => []
  | .hash v => [f.2 v]

def realValues (w : World len × (K → Bool)) : Item len K → Bitstring := idealValues (fun i τ => w.1 i τ, w.2)

/-- Conditions (a) and (b) of Lemma 6.2, for the oracle `w`, the ideal values `ω` and the items `S` seen so far. -/
structure Typical (w : World len × (K → Bool)) (ω : Item len K → Bitstring) (S : Set (Item len K)) : Prop where
  same : ∀ q ∈ S, ω q = realValues w q
  produced : ∀ i τ x, .word i τ (w.1 i τ x) ∈ S → .cell i τ x ∈ S

/-! ## The coupling -/

open Classical in
/-- Keep `f` if it is injective, and otherwise use the spare injection. -/
def repair {X Y : Type} (f : X → Y) (spare : X ↪ Y) : X ↪ Y := if h : Injective f then ⟨f, h⟩ else spare

theorem law_repair {X Y : Type} [Finite X] [Finite Y] [Nonempty Y] [Nonempty (X ↪ Y)] :
    (law fun p : (X → Y) × (X ↪ Y) => repair p.1 p.2) = unif (X ↪ Y) := by
  have mass (π : X ↪ Y) : (law fun p : (X → Y) × (X ↪ Y) => repair p.1 p.2).mass π =
      (unif (X → Y)).mass π + (unif (X → Y)).pr (¬ Injective ·) * (unif (X ↪ Y)).mass π := by
    rw [Law.mass_def, Law.mass_def, Law.mass_def, ← Law.pr_prod_and, unif_prod_unif, pr_law,
      ← pr_unif_fst (Ξ := X ↪ Y) (· = ⇑π), ← Law.pr_or_of_disjoint _ fun p e h => h.1 (e ▸ π.injective)]
    refine Law.pr_congr _ fun p => ?_
    unfold repair
    split_ifs with h
    · exact ⟨fun e => .inl (e ▸ rfl), fun e => DFunLike.coe_injective (e.resolve_right (·.1 h))⟩
    · exact ⟨fun e => .inr ⟨h, e⟩, fun e => (e.resolve_left fun e => h (e ▸ π.injective)).2⟩
  exact Law.eq_unif_of_mass_eq fun π π' => by simp only [mass, mass_unif']

/-- An operation that keeps samples uniform does so when it is applied coordinate by coordinate. -/
theorem law_pointwise {I : Type} [Finite I] {X Y : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] (g : ∀ i, X i → Y i → Y i)
    (h : ∀ i, (law fun p : X i × Y i => g i p.1 p.2) = unif (Y i)) :
    (law fun (p : (∀ i, X i) × ∀ i, Y i) i => g i (p.1 i) (p.2 i)) = unif (∀ i, Y i) := by
  rw [unif_pi Y, ← funext h, ← law_pi_eq_pi]
  exact law_equiv (Equiv.arrowProdEquivProdArrow I X Y).symm fun p i => g i (p i).1 (p i).2

/-- The oracle that goes with the ideal values of `f`. -/
def couple (f : Functions len × (K → Bool)) (spare : World len) : World len × (K → Bool) :=
  (fun i τ => repair (f.1 i τ) (spare i τ), f.2)

/-- Nothing unusual happens at an item: its function is injective, and if it is a valid word then its cell is in `S`. -/
def Item.Ordinary (ω : Item len K → Bitstring) (S : Set (Item len K)) : Item len K → Prop
  | .cell i τ _ => Injective fun x => ω (.cell i τ x)
  | .word i τ y => (Injective fun x => ω (.cell i τ x)) ∧ ∀ x, ω (.cell i τ x) = List.ofFn y → .cell i τ x ∈ S
  | .hash _ => True

/-- This makes a run typical, and speaks of the ideal values alone. -/
def AllOrdinary (ω : Item len K → Bitstring) (S : Set (Item len K)) : Prop := ∀ q ∈ S, q.Ordinary ω S

theorem AllOrdinary.typical {f : Functions len × (K → Bool)} {S : Set (Item len K)} (h : AllOrdinary (idealValues f) S)
    (spare : World len) : Typical (couple f spare) (idealValues f) S := by
  have kept {i τ} (inj : Injective fun x => idealValues f (.cell i τ x)) (x) :
      (couple f spare).1 i τ x = f.1 i τ x := by
    have : Injective (f.1 i τ) := Injective.of_comp (f := List.ofFn) inj
    simp only [couple, repair, dite_eq_left this]
    rfl
  refine ⟨fun q hq => ?_, fun i τ x hx => (h _ hx).2 x (congrArg List.ofFn (kept (h _ hx).1 x).symm)⟩
  cases q with
  | cell i τ x => exact congrArg List.ofFn (kept (h _ hq) x).symm
  | _ => rfl

theorem AllOrdinary.insert {ω : Item len K → Bitstring} {S : Set (Item len K)} {q : Item len K} (h : AllOrdinary ω S)
    (hq : q.Ordinary ω S) : AllOrdinary ω (insert q S) := by
  intro q' mem
  have : q'.Ordinary ω S := mem.elim (· ▸ hq) (h q')
  cases q' with
  | word i τ y => exact ⟨this.1, fun x e => .inr (this.2 x e)⟩
  | _ => exact this

/-- A random function with long values rarely has a collision, and rarely takes a given value. -/
theorem pr_collision_or_hit_le {n : ℕ} (y : Word n) :
    ((unif (Input n → Word n)).pr fun f => ¬ Injective f ∨ ∃ x, f x = y) ≤ 1 / 2 ^ n := by
  have hit := (unif (Input n → Word n)).pr_exists_le_card_mul_const (E := fun x f => f x = y)
    fun x => (pr_eq_of_unif (law_apply (K := fun _ => Word n) x) y).le
  refine (Law.pr_or_le _ _ _).trans ((add_le_add pr_not_injective hit).trans ?_)
  rw [card_input, card_word, pow_add]
  push_cast
  have one : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ n = M at one
  have pos : 0 < M := by linarith
  rw [mul_one_div, ← add_div, div_le_div_iff₀ (by positivity) pos]
  nlinarith [mul_le_mul_of_nonneg_left one (sq_nonneg M), sq_nonneg M]

variable [Finite ι] [Finite K]

/-- The oracle has the right distribution. -/
theorem law_couple :
    (law fun p : (Functions len × (K → Bool)) × World len => couple p.1 p.2) = unif (World len × (K → Bool)) := by
  have injections := law_pointwise (X := fun i => Option (Word (len i)) → Input (len i) → Word (len i))
    (Y := fun i => IdealOT (len i)) (fun _ f spare τ => repair (f τ) (spare τ))
    fun _ => law_pointwise (fun _ => repair) fun _ => law_repair
  rw [law_right_comm, ← unif_prod_unif (Ξ := World len), ← injections, ← law_id (Ω := K → Bool), ← law_pair]
  rfl

/-- The ideal values are independent: two samples can exchange their values on any set of items. -/
theorem independent_idealValues : IndependentValues (law (idealValues (len := len) (K := K))) := by
  classical
  intro S E F hE hF
  let mix (f g : Functions len × (K → Bool)) : Functions len × (K → Bool) :=
    (fun i τ x => if .cell i τ x ∈ S then f.1 i τ x else g.1 i τ x, fun v => if .hash v ∈ S then f.2 v else g.2 v)
  have values (f g q) : idealValues (mix f g) q = if q ∈ S then idealValues f q else idealValues g q := by
    by_cases h : q ∈ S <;> cases q <;> simp only [idealValues, mix, h, ite_true, ite_false]
  have back (f g) : mix (mix f g) (mix g f) = f := by
    refine Prod.ext (funext fun i => funext fun τ => funext fun x => ?_) (funext fun v => ?_) <;>
      dsimp only [mix] <;> split_ifs <;> rfl
  have swap : Involutive fun p : _ × _ => (mix p.1 p.2, mix p.2 p.1) := fun p => Prod.ext (back _ _) (back _ _)
  rw [pr_law, pr_law, pr_law, ← Law.pr_prod_and, unif_prod_unif,
    ← pr_unif_comp (law_fst_of_bijective swap.bijective) fun f => E (idealValues f) ∧ F (idealValues f)]
  have inside (f g) : ∀ q ∈ S, idealValues (mix f g) q = idealValues f q := fun q h => by rw [values, ite_eq_left h]
  have outside (f g) : ∀ q ∈ Sᶜ, idealValues (mix f g) q = idealValues g q := fun q h => by rw [values, ite_eq_right h]
  exact Law.pr_congr _ fun p => and_congr (hE (inside _ _)).to_iff (hF (outside _ _)).to_iff

/-- **Lemma 6.2**, one item at a time. If `2 ^ n ≥ Λ` at every length, then the next item is ordinary except for an
accident of probability `1 / Λ` among the cells that have not been seen. -/
theorem stable_allOrdinary {Λ : ℝ} (pos : 0 < Λ) (large : ∀ i, Λ ≤ 2 ^ len i) :
    Stable (law (idealValues (len := len) (K := K))) (1 / Λ) AllOrdinary := by
  refine ⟨fun _ _ h => h.elim, fun S q => ?_⟩
  have word (i τ y) : ∃ Accident, DependsOn Accident Sᶜ ∧ (law idealValues).pr Accident ≤ 1 / Λ ∧
      ∀ ω, AllOrdinary ω S → ¬ Accident ω → (Item.word i τ y).Ordinary ω S := by
    refine ⟨fun ω => ((∀ x, .cell i τ x ∉ S) ∧ ¬ Injective fun x => ω (.cell i τ x)) ∨
      ∃ x, .cell i τ x ∉ S ∧ ω (.cell i τ x) = List.ofFn y, ?_, ?_, fun ω h none => ⟨?_, fun x e => ?_⟩⟩
    · refine dependsOn_of_imp ?_
      rintro ω ω' same (⟨fresh, collision⟩ | ⟨x, fresh, hit⟩)
      · exact .inl ⟨fresh, by rwa [funext fun x => same _ (fresh x)]⟩
      · exact .inr ⟨x, fresh, (same _ fresh).trans hit⟩
    · have uniform : (law fun f : Functions len × (K → Bool) => f.1 i τ) = unif _ :=
        (law_fst fun f : Functions len => f i τ).trans <|
          (law_comp (law_apply (K := fun i => Option (Word (len i)) → Input (len i) → Word (len i)) i) (· τ)).trans
            (law_apply (K := fun _ => Input (len i) → Word (len i)) τ)
      refine le_trans ?_ ((pr_collision_or_hit_le y).trans (one_div_le_one_div_of_le pos (large i)))
      rw [pr_law, ← pr_unif_comp uniform]
      exact Law.pr_mono _ fun f => Or.imp (fun h inj => h.2 (List.ofFn_injective.comp inj))
        fun ⟨x, _, hit⟩ => ⟨x, List.ofFn_injective hit⟩
    · by_contra collision
      exact none (.inl ⟨fun x mem => collision (h _ mem), collision⟩)
    · by_contra fresh
      exact none (.inr ⟨x, fresh, e⟩)
  cases q with
  | cell i τ x =>
    obtain ⟨Accident, unseen, rare, ordinary⟩ := word i τ default
    exact ⟨Accident, unseen, rare, fun ω h none => h.insert (ordinary ω h none).1⟩
  | word i τ y =>
    obtain ⟨Accident, unseen, rare, ordinary⟩ := word i τ y
    exact ⟨Accident, unseen, rare, fun ω h none => h.insert (ordinary ω h none)⟩
  | hash v =>
    exact ⟨fun _ => False, fun _ _ _ => rfl, by rw [Law.pr_false]; positivity, fun ω h _ => h.insert trivial⟩

end OTCombiners
