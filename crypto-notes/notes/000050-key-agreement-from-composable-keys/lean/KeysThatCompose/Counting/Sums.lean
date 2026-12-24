import KeysThatCompose.Derivations.Rules

/-!
# Adding up many shares (linear share conversion, Section 8.1)

In one round Bob can merge only two shares that carry the same literal. The counting argument is easier to write with
*wide* rounds, in which each new share is the sum of any number of outputs of gates. A wide round of fan-in `2 ^ D` is
carried out in `D + 1` ordinary rounds: the first leaves each share in `2 ^ D` parts, and each of the others halves the
number of parts by the rule *contract*.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Derivations Finset

/-- A round in which each share of the new line is a sum. There is a gate for each share and each element of `K`, and
all gates join their premises by "and". -/
structure WideRound (V K M G X S : Type) where
  inference : V × K → Inference G X (Option S)
  left : V × K → V
  right : V × K → V
  weight : V × K → V → M
  test : V × K → M → F2
  sources : V → Finset ((V × K) × Option S)

structure WideDerivation (V K M G X S : Type) where
  line : ℕ → Line V G
  round : ℕ → WideRound V K M G X S
  read : Holding V X → F2

variable {V K M G X S : Type} {D : ℕ}

/-! ## Shares in several parts -/

/-- Part number `j` of a share. -/
def part (D j : ℕ) : Fin (2 ^ D) := ⟨j % 2 ^ D, Nat.mod_lt _ (Nat.two_pow_pos D)⟩

theorem part_val {j : ℕ} (h : j < 2 ^ D) : (part D j).val = j := Nat.mod_eq_of_lt h

/-- Add up the first `width` parts of each share. -/
def collect (width : ℕ) : F2 × (V × Fin (2 ^ D) → F2) →ₗ[F2] F2 × (V → F2) where
  toFun p := (p.1, fun v => ∑ j ∈ range width, p.2 (v, part D j))
  map_add' _ _ := by ext <;> simp [sum_add_distrib]
  map_smul' _ _ := by ext <;> simp [mul_sum]

/-- The line with each literal replaced by a disjunction of `width` copies. -/
def spread (D width : ℕ) (A : Line V G) : Line (V × Fin (2 ^ D)) G :=
  ⟨fun i => A.label i.1, A.scheme.comap (collect width)⟩

theorem mem_spread {width : ℕ} {A : Line V G} {s : F2} {c : V × Fin (2 ^ D) → F2} :
    (s, c) ∈ (spread D width A).scheme ↔ (s, fun v => ∑ j ∈ range width, c (v, part D j)) ∈ A.scheme := .rfl

theorem mem_spread_one {A : Line V G} {s : F2} {c : V × Fin (2 ^ D) → F2} :
    (s, c) ∈ (spread D 1 A).scheme ↔ (s, fun v => c (v, part D 0)) ∈ A.scheme := by
  simp only [mem_spread, sum_range_one]

theorem sum_range_getElem? {β : Type} (f : β → F2) : ∀ (l : List β) (N : ℕ), l.length ≤ N →
    ∑ j ∈ range N, l[j]?.elim 0 f = (l.map f).sum
  | [], _, _ => by simp
  | b :: l, N + 1, h => by
    rw [sum_range_succ', List.map_cons, List.sum_cons, add_comm, ← sum_range_getElem? f l N (Nat.le_of_succ_le_succ h)]
    rfl

/-! ## The rounds -/

variable [Group G] [AddCommGroup M]

/-- Merge the parts `j` and `width + j` of each share. -/
def halve [Zero K] (D width : ℕ) (A : Line V G) : Round (V × Fin (2 ^ D)) ((V × K) × Fin (2 ^ D)) M G X (Option S) where
  inference w := .contract (A.label w.1.1).mask
  left w := (w.1.1, w.2)
  right w := (w.1.1, part D (width + w.2))
  weight _ _ := 0
  test _ _ := 1
  source o := some (((o.1, 0), o.2), none)

section
variable [Coded V] [Coded K] [Coded S]

/-- Run the gates of a wide round, and keep the terms of each sum as the parts of the new share. -/
def WideRound.narrow (ρ : WideRound V K M G X S) (D : ℕ) :
    Round (V × Fin (2 ^ D)) ((V × K) × Fin (2 ^ D)) M G X (Option S) where
  inference w := ρ.inference w.1
  left w := (ρ.left w.1, part D 0)
  right w := (ρ.right w.1, part D 0)
  weight w i := if i.2 = part D 0 then ρ.weight w.1 i.1 else 0
  test w := ρ.test w.1
  source o := (sorted (ρ.sources o.1))[o.2.val]?.map fun p => ((p.1, part D 0), p.2)

/-- After `j` ordinary rounds we have line `(j + D) / (D + 1)` of the wide derivation, with its parts halved
`(j + D) % (D + 1)` times. -/
def WideDerivation.narrow [Zero K] (Δ : WideDerivation V K M G X S) (D : ℕ) :
    Derivation (V × Fin (2 ^ D)) ((V × K) × Fin (2 ^ D)) M G X (Option S) where
  line j := spread D (2 ^ (D - (j + D) % (D + 1))) (Δ.line ((j + D) / (D + 1)))
  round j :=
    if (j + D) % (D + 1) = D then (Δ.round ((j + D) / (D + 1))).narrow D
    else halve D (2 ^ (D - ((j + D) % (D + 1) + 1))) (Δ.line ((j + D) / (D + 1)))
  read held := Δ.read fun v => held (v, part D 0)

theorem WideDerivation.line_narrow [Zero K] (Δ : WideDerivation V K M G X S) {j q r : ℕ} (h : j + D = r + (D + 1) * q)
    (hr : r ≤ D) : (Δ.narrow D).line j = spread D (2 ^ (D - r)) (Δ.line q) := by
  obtain ⟨div, mod⟩ := (Nat.div_mod_unique (Nat.succ_pos D)).2 ⟨h.symm, Nat.lt_succ_of_le hr⟩
  simp only [narrow, div, mod]

theorem WideDerivation.line_narrow_mul [Zero K] (Δ : WideDerivation V K M G X S) (q : ℕ) :
    (Δ.narrow D).line ((D + 1) * q) = spread D 1 (Δ.line q) := by
  rw [Δ.line_narrow (add_comm ..) le_rfl, Nat.sub_self, pow_zero]

end

/-! ## The rounds are valid -/

variable [MulAction G X] [Fintype V] [Module F2 M] {x : X} {A B : Line V G}

/-- As for an ordinary round, but with sums. -/
structure WideRound.Valid (ρ : WideRound V K M G X S) (x : X) (A B : Line V G) : Prop where
  conjunctive : ∀ w, (ρ.inference w).either = 0
  infers : ∀ w, ∃ R, (ρ.inference w).Valid x (A.label (ρ.left w)) (A.label (ρ.right w)) R ∧
    ∀ o τ, (w, τ) ∈ ρ.sources o → τ ∈ (ρ.inference w).slots ∧ B.label o = R τ
  agree : ∀ w s c, (s, c) ∈ A.scheme → c (ρ.left w) = c (ρ.right w)
  sound : ∀ c, (1, c) ∈ A.scheme → ∀ t : V × K → Option S → F2,
    (∀ w, ∑ τ ∈ (ρ.inference w).slots, t w τ = c (ρ.right w) * ρ.test w (∑ i, c i • ρ.weight w i)) →
      (1, fun o => ∑ p ∈ ρ.sources o, t p.1 p.2) ∈ B.scheme

theorem valid_halve [Zero K] {width : ℕ} (masks : ∀ i, IsMask (A.label i).mask) (fits : width ≤ 2 ^ D) :
    (halve (K := K) (M := M) (S := S) D width A).Valid x (spread D (width + width) A) (spread D width A) where
  infers w := ⟨_, Inference.valid_contract (masks w.1.1), fun o τ h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨mem_singleton_self _, rfl⟩⟩
  agree _ h := absurd h (by decide : (1 : F2) ≠ 0)
  sound c hc t values := by
    refine ⟨_, ?_, fun o => .inr rfl⟩
    have merged (v : V) : ∀ j ∈ range width, t ((v, 0), part D j) none = c (v, part D j) + c (v, part D (width + j)) :=
      fun j hj => by
        simpa [halve, Inference.contract, Inference.single, Round.value, Round.control,
          part_val ((mem_range.1 hj).trans_le fits)] using values ((v, 0), part D j)
    simpa only [mem_spread, halve, Option.elim_some, fun v => sum_congr rfl (merged v), sum_add_distrib, sum_range_add]
      using hc

variable [Coded V] [Coded K] [Coded S]

omit [Fintype V] [Module F2 M] in
/-- Whoever can read a line of the wide derivation can read it once its sums have been carried out. -/
theorem WideDerivation.read_narrow [Zero K] {Δ : WideDerivation V K M G X S} {q : ℕ}
    (read : ∀ held s, (Δ.line q).HeldBy x held s → Δ.read held = s) (held : Holding (V × Fin (2 ^ D)) X) (s : F2)
    (h : ((Δ.narrow D).line ((D + 1) * q)).HeldBy x held s) : (Δ.narrow D).read held = s := by
  rw [line_narrow_mul] at h
  obtain ⟨c, mem, holds⟩ := h
  exact read _ s ⟨_, mem_spread_one.1 mem, fun v => holds (v, _)⟩

variable [Fintype K] [Fintype S]

theorem WideRound.Valid.narrow {ρ : WideRound V K M G X S} (h : ρ.Valid x A B)
    (fits : Fintype.card ((V × K) × Option S) ≤ 2 ^ D) : (ρ.narrow D).Valid x (spread D 1 A) (spread D (2 ^ D) B) where
  infers w := (h.infers w.1).imp fun R hR => ⟨hR.1, fun o τ source => by
    obtain ⟨p, hp, eq⟩ := Option.map_eq_some_iff.1 source
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact hR.2 o.1 p.2 (mem_sorted.1 (List.mem_of_getElem? hp))⟩
  agree w _ s _ hc := h.agree w.1 s _ (mem_spread_one.1 hc)
  sound c hc t values := by
    refine ⟨_, mem_spread.2 ?_, fun o => .inr rfl⟩
    have parts (v : V) : ∑ j ∈ range (2 ^ D), ((ρ.narrow D).source (v, part D j)).elim 0 (fun p => t p.1 p.2) =
        ∑ p ∈ ρ.sources v, t (p.1, part D 0) p.2 := by
      rw [← sum_map_sorted (ρ.sources v),
        ← sum_range_getElem? _ _ (2 ^ D) ((length_sorted _).trans_le ((card_le_univ _).trans fits))]
      refine sum_congr rfl fun j hj => ?_
      simp only [WideRound.narrow, part_val (mem_range.1 hj)]
      cases (sorted (ρ.sources v))[j]? <;> rfl
    simp only [parts]
    refine h.sound _ (mem_spread_one.1 hc) (fun w => t (w, part D 0)) fun w => ?_
    simpa [WideRound.narrow, Round.value, Round.control, Round.summary, h.conjunctive, Fintype.sum_prod_type]
      using values (w, part D 0)

theorem WideDerivation.valid_narrow [Zero K] {Δ : WideDerivation V K M G X S}
    (masks : ∀ q i, IsMask ((Δ.line q).label i).mask) (valid : ∀ q, (Δ.round q).Valid x (Δ.line q) (Δ.line (q + 1)))
    (fits : Fintype.card ((V × K) × Option S) ≤ 2 ^ D) (m : ℕ) : (Δ.narrow D).Valid x m := by
  refine ⟨fun j _ i => masks _ i.1, fun j _ => ⟨fun i => masks _ i.1, id⟩, fun j _ => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, (j + D) / (D + 1) = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, (j + D) % (D + 1) = r := ⟨_, rfl⟩
  obtain ⟨time, small⟩ := (Nat.div_mod_unique (Nat.add_one_pos D)).1 ⟨hq, hr⟩
  have round : (Δ.narrow D).round j =
      if r = D then (Δ.round q).narrow D else halve D (2 ^ (D - (r + 1))) (Δ.line q) := by
    simp only [narrow, hq, hr]
  rw [show (Δ.narrow D).premise j = _ from Δ.line_narrow time.symm (by omega), round]
  split_ifs with last
  · rw [Δ.line_narrow (q := q + 1) (r := 0) (by rw [Nat.mul_succ]; omega) D.zero_le, last, Nat.sub_self]
    exact (valid q).narrow fits
  · rw [Δ.line_narrow (q := q) (r := r + 1) (by omega) (by omega), show D - r = D - (r + 1) + 1 by omega, pow_succ,
      mul_two]
    exact valid_halve (masks q) (Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le ..))

end KeysThatCompose.Counting
