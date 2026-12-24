import SymmetricActions.Protocol.Program
import SymmetricActions.Protocol.Wires
import SymmetricActions.Protocol.Square

/-! # The gadgets of a derivation (Lemma 8.10)

Each step is run in the same way. Bob gets a fresh copy of his shares, and then all their products. For each new variable he
gets the terms that it needs, under its claim. Then he adds these up, one in each gadget, since a pair of cards can show the
sum of only two shares. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {V I κ : Type}

/-- The line in which each variable `k` of some equations is the sum of the leaves `place k`. -/
def lineOf (claim : Leaf n I → Claim n) (place : κ → List (Leaf n I)) (secret : List κ) (E : List (List κ)) : Line n I :=
  ⟨claim, secret.flatMap place, E.map fun q => q.flatMap place⟩

theorem isSharing_lineOf {claim : Leaf n I → Claim n} {place : κ → List (Leaf n I)} {secret : List κ} {E : List (List κ)}
    {s : F2} {c : Leaf n I → F2} : (lineOf claim place secret E).IsSharing s c ↔
      Splits c ∧ (Solves E fun k => total (place k) c) ∧ (total secret fun k => total (place k) c) = s := by
  have solves : Solves (lineOf claim place secret E).equations c ↔ Solves E fun k => total (place k) c := by
    simp only [Solves, lineOf, List.forall_mem_map, total_flatMap]
  rw [← solves, ← total_flatMap]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Each variable has a wire of its own, and one for each term. -/
abbrev Register (n : ℕ) (V : Type) : Type := V × Option (Term n V)

/-- Where Bob keeps a term after the multiplication. -/
def termLeaf (t : Term n V) : Leaf n (Register n V) := ((t.1.1, some (t.1, none)), t.2)

namespace Variables
variable (vars : Variables n V) (E E' : List (List V))

/-! ## Adding up -/

/-- The formula `E`, while the terms `l` have yet to be added to each variable. -/
def pending (l : List (Term n V)) : Line n (Register n V) :=
  lineOf (fun e => if e.2 = none then vars.claim e.1.1 else ∅)
    (fun z => ((z, none), none) :: l.map fun t => ((z, some t), none)) [vars.secret] E

/-- Adds the first pending term to each variable. If there is none, this is the identity gadget. -/
def collect (l : List (Term n V)) : Gadget n (Register n V) where
  source := vars.pending E l
  target := vars.pending E l.tail
  wire r :=
    let summand := if r.2 = none then l.head?.map fun t => ((r.1, some t), none) else none
    .sum (vars.claim r.1) summand (r, none) ((r, none) :: summand.toList)

theorem valid_collect (l : List (Term n V)) : (vars.collect E l).Valid where
  carries _ _ _ r := by
    refine Wire.sum_carries (L := vars.pending E l) (τ := vars.claim r.1) (f := (r, none)) (fun e mem => ?_) (fun _ h => h) _
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 mem).2
    exact fun _ h => h
  parts _ _ := .inl rfl
  maps s c d hc splits value := by
    have same (z : V) : total (((z, none), none) :: l.tail.map fun t => ((z, some t), none)) d =
        total (((z, none), none) :: l.map fun t => ((z, some t), none)) c := by
      cases l <;> simp [value, Gadget.value, collect, Wire.sum, F2.mul_self, add_assoc]
    exact isSharing_lineOf.2 ⟨splits, by simpa only [same] using (isSharing_lineOf.1 hc).2⟩

/-! ## Multiplying -/

variable [Fintype V] [Coded V]

/-- The square of the formula `E`. -/
def products : Line n (Register n V) :=
  lineOf (fun e => vars.termClaim ((e.1.1, e.1.1), e.2)) (fun t => [termLeaf t]) (vars.square E).secret (vars.square E).equations

theorem isSharing_products {s : F2} {d : Leaf n (Register n V) → F2} :
    (vars.products E).IsSharing s d ↔ Splits d ∧ (vars.square E).IsSharing s fun t => d (termLeaf t) := by
  simp only [products, isSharing_lineOf, total_cons, total_nil, add_zero]
  exact and_congr_right fun splits => ⟨fun h => ⟨fun k => splits (k.1, some (k, none)), h.1, h.2⟩, fun h => ⟨h.2, h.3⟩⟩

/-- Multiplies every share by every other. These wires are plain, so the products come split at every point. -/
def multiply : Gadget n (Register n V) where
  source := vars.pending E []
  target := vars.products E
  wire r := .sum (vars.claim r.1) none ((r.1, none), none) [((r.2.elim r.1 (·.1.2), none), none)]

theorem valid_multiply : (vars.multiply E).Valid where
  carries _ _ _ r :=
    Wire.sum_carries (L := vars.pending E []) (τ := vars.claim r.1) (e := none) (f := ((r.1, none), none)) nofun (fun _ h => h) _
  parts _ _ := .inr ⟨Wire.isPlain_sum .., rfl⟩
  maps s c d hc splits value := by
    obtain ⟨-, solves, secret⟩ := isSharing_lineOf.1 hc
    have product (x y) : d (termLeaf ((x, y), none)) = c ((x, none), none) * c ((y, none), none) := by
      simp [termLeaf, value, Gadget.value, multiply, Wire.sum]
    simp only [List.map_nil, total_cons, total_nil, add_zero] at solves secret
    refine (vars.isSharing_products E).2
      ⟨splits, fun k => splits (k.1, some (k, none)), (vars.solves_square_iff E _).2 ⟨?_, fun y q hq => ?_⟩, ?_⟩
    · simp [product, mul_comm]
    · simp only [product, total_mul, solves q hq, zero_mul]
    · simp [square, product, secret, F2.mul_self]

/-! ## Bringing each term under the claim of its variable -/

/-- The wire that shows a term under a claim that follows from it. -/
def termWire (τ : Claim n) (t : Term n V) : Wire n (Register n V) :=
  if ∀ l ∈ τ, l.1 = l.2 then .known τ [termLeaf t]
  else if τ ⊆ vars.termClaim t then .sum τ none (termLeaf t) [termLeaf t]
  else .quotient (vars.products E) τ (termLeaf t) (termLeaf ((t.1.2, t.1.1), none))

theorem termWire_carries {τ : Claim n} {t : Term n V} (h : vars.Follows τ t) {s : F2} {c : Leaf n (Register n V) → F2}
    (hc : (vars.products E).IsSharing s c) : (vars.termWire E τ t).Carries (vars.products E) c τ := by
  unfold termWire
  split_ifs with diagonal sub
  · exact Wire.known_carries (.inr diagonal)
  · exact Wire.sum_carries (by simp) sub _
  obtain ⟨⟨x, y⟩, o⟩ := t
  obtain ⟨rfl, links⟩ : o = none ∧ _ := (h.resolve_left diagonal).resolve_left sub
  exact Wire.quotient_carries (((vars.solves_square_iff E _).1 ((vars.isSharing_products E).1 hc).2.solves).1 x y) links

/-- Gives each variable the terms whose coefficient is 1, and zeros for the others. -/
def weigh (M : V × Term n V → F2) : Gadget n (Register n V) where
  source := vars.products E
  target := vars.pending E' (allOf _)
  wire r := r.2.elim (.known (vars.claim r.1) []) fun t =>
    if M (r.1, t) = 0 then .known (vars.claim r.1) [] else vars.termWire E (vars.claim r.1) t

theorem valid_weigh {M : V × Term n V → F2} (h : vars.Justifies E E' M) : (vars.weigh E E' M).Valid where
  carries s c hc := by
    rintro ⟨z, _ | t⟩
    · exact Wire.known_carries (.inl rfl)
    simp only [weigh, Option.elim_some]
    split_ifs with zero
    exacts [Wire.known_carries (.inl rfl), vars.termWire_carries E (not_not.1 (mt (h.follows z t) zero)) hc]
  parts _ _ := .inl rfl
  maps s c d hc splits value := by
    have term (z t) : d ((z, some t), none) = M (z, t) * c (termLeaf t) := by
      obtain h | h := F2.eq_zero_or_one (M (z, t)) <;>
        simp [value, Gadget.value, weigh, h, termWire, apply_ite Wire.kind, apply_ite Wire.factor, Wire.known, Wire.sum,
          Wire.quotient, F2.mul_self]
    have same (z : V) : total (((z, none), none) :: (allOf _).map fun t => ((z, some t), none)) d =
        combine M (fun t => c (termLeaf t)) z := by
      simp only [total_cons, total_map, total_allOf, term, show d ((z, none), none) = 0 from value _, zero_add, combine]
    refine isSharing_lineOf.2 ⟨splits, ?_⟩
    simp only [same]
    simpa using h.maps s _ ((vars.isSharing_products E).1 hc).2

/-! ## The whole derivation -/

/-- The number of gadgets for one step. -/
def period (n : ℕ) (V : Type) [Fintype V] [Coded V] : ℕ := (allOf (Term n V)).length + 3

/-- Gadget number `t` of the step from `E` to `E'`. -/
def stage (M : V × Term n V → F2) (t : ℕ) : Gadget n (Register n V) :=
  if t = 0 then vars.collect E [] else if t = 1 then vars.multiply E else if t = 2 then vars.weigh E E' M
  else vars.collect E' ((allOf _).drop (t - 3))

theorem source_stage_succ (M : V × Term n V → F2) :
    ∀ t, (vars.stage E E' M (t + 1)).source = (vars.stage E E' M t).target
  | 0 | 1 | 2 => rfl
  | t + 3 => by simp [stage, collect]

/-- The program for the formulas `E 0, …, E length`, after which Bob reads the variable `result`. -/
def compile (E : ℕ → List (List V)) (M : ℕ → V × Term n V → F2) (length : ℕ) (result : V) :
    Program n (Register n V) (length * period n V) where
  gadget j := vars.stage (E (j / period n V)) (E (j / period n V + 1)) (M (j / period n V)) (j % period n V)
  result := ((result, none), none)

variable (E : ℕ → List (List V)) (M : ℕ → V × Term n V → F2) (length : ℕ) (result : V)

theorem compile_first : (vars.compile E M length result).gadget 0 = vars.collect (E 0) [] := by simp [compile, stage]

theorem compile_last : (vars.compile E M length result).gadget (Fin.last _) = vars.collect (E length) [] := by
  simp [compile, stage, Nat.mul_div_cancel _ (show 0 < period n V from Nat.succ_pos _)]

theorem conclusion_compile : (vars.compile E M length result).conclusion = vars.claim result := by
  rw [Program.conclusion, compile_last]
  rfl

/-- A solution of the first formula is a sharing for the premise of the program. -/
theorem satisfiedBy_premise_compile {Λ : Claim n → Prop} {c : V → F2} (solves : Solves (E 0) c) (secret : c vars.secret = 1)
    (support : ∀ z, c z ≠ 0 → vars.claim z = ∅ ∨ Λ (vars.claim z)) :
    (vars.compile E M length result).premise.SatisfiedBy Λ := by
  rw [Program.premise, compile_first]
  refine ⟨fun e => split (c e.1.1) 0 e.2, isSharing_lineOf.2 ⟨fun r => sum_split (c r.1) 0, by simpa [split, secret]⟩, ?_⟩
  rintro ⟨r, _ | l⟩ ne
  exacts [support r.1 ne, .inl rfl]

theorem opens_compile (sound : ∀ K (c : V → F2), Solves (E 0) c → c vars.secret = 1 →
    (∀ z, c z ≠ 0 → (vars.claim z).TrueIn K) → (vars.claim result).TrueIn K) : (vars.compile E M length result).Opens := by
  constructor <;> simp only [Program.premise, compile_first, conclusion_compile]
  · rfl
  · simp [collect, pending, lineOf]
  · intro K c hc support
    obtain ⟨-, solves, secret⟩ := isSharing_lineOf.1 hc
    exact sound K (fun z => c ((z, none), none)) (by simpa using solves) (by simpa using secret) fun z => support (z, none)

theorem valid_compile (justified : ∀ i, vars.Justifies (E i) (E (i + 1)) (M i)) (last : [vars.secret, result] ∈ E length)
    (satisfiable : ∃ c, (vars.compile E M length result).premise.IsSharing 1 c) : (vars.compile E M length result).Valid where
  gadget j := by
    simp only [compile, stage]
    split_ifs
    exacts [vars.valid_collect _ _, vars.valid_multiply _, vars.valid_weigh _ _ (justified _), vars.valid_collect _ _]
  linked j := by
    have pos : 0 < period n V := Nat.succ_pos _
    have split := Nat.mod_add_div j (period n V)
    simp only [compile, Fin.val_succ, Fin.val_castSucc, ← source_stage_succ]
    obtain inside | atEnd := (Nat.succ_le_of_lt (Nat.mod_lt j pos)).lt_or_eq
    · obtain ⟨div, mod⟩ := (Nat.div_mod_unique (a := j + 1) (d := j / period n V) pos).2 ⟨by omega, inside⟩
      rw [div, mod]
    · obtain ⟨div, mod⟩ := (Nat.div_mod_unique (a := j + 1) (d := j / period n V + 1) pos).2
        ⟨by rw [Nat.mul_succ]; omega, pos⟩
      rw [div, mod, show j % period n V + 1 = period n V from atEnd]
      simp [stage, period, collect, -length_allOf]
  satisfiable := satisfiable
  result s c hc := by
    rw [compile_last] at hc
    obtain ⟨-, solves, rfl⟩ := isSharing_lineOf.1 hc
    exact (by decide : ∀ a b : F2, a + 0 + (b + 0 + 0) = 0 → b = a + 0 + 0) _ _ (solves _ last)

end Variables
end SymmetricActions.Cards
