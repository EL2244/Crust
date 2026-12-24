import KeysThatCompose.Counting.Recoloring
import KeysThatCompose.Counting.Sums

/-!
# Thresholds as lines, and two kinds of rounds between them

The shares of a line are bits, so a weight is written as a set of *tokens*, which are field elements that add up to it.
An entry of a line is a conjunction of two literals, and each of its tokens is held under both.

The round `reweigh` computes new weights by a `Reweighing`. The round `rewrite` replaces each conjunction by what can be
inferred from it, and keeps the colors.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Derivations Finset

/-- An entry, a field element, and one of the entry's two literals. -/
abbrev Token (ν F : Type) : Type := ν × F × Bool

/-- The first or the second member of a pair. -/
def member {β : Type} (b : Bool) (p : β × β) : β := if b then p.2 else p.1

variable {ι ν F G X S : Type} [Field F] [Fintype F] [Algebra F2 F] {k : ℕ}

/-! ## Threshold lines -/

/-- The weight of an entry is the sum of its tokens. -/
def total (c : Token ν F → F2) (p : ν) : F := ∑ y, c (p, y, false) • y

/-- Each weight that is not zero, written as a single token. -/
def tokens [DecidableEq F] (u : ν → F) (i : Token ν F) : F2 := if i.2.1 = u i.1 ∧ i.2.1 ≠ 0 then 1 else 0

theorem total_tokens [DecidableEq F] (u : ν → F) : total (tokens u) = u := by
  funext p
  have term (y : F) : tokens u (p, y, false) • y = if y = u p then y else 0 := by
    by_cases zero : y = 0 <;> simp [tokens, zero]
  simp [total, term]

section
variable [Fintype ν] {color u : ν → F} {c c' : Token ν F → F2} {s s' : F2}

theorem moment_total (color : ν → F) (c : Token ν F → F2) (t : ℕ) :
    moment color (total c) t = ∑ y, ∑ p, c (p, y, false) • (y * color p ^ (t + 1)) := by
  simp only [moment, total, sum_mul, smul_mul_assoc]
  exact sum_comm

theorem shares_total_zero : Shares k color ((0 : F2) • 1) (total (0 : Token ν F → F2)) :=
  fun t _ => by simp [moment_total]

theorem Shares.total_add (h : Shares k color (s • 1) (total c)) (h' : Shares k color (s' • 1) (total c')) :
    Shares k color ((s + s') • 1) (total (c + c')) := fun t ht => by
  simpa only [moment_total, Pi.add_apply, add_smul, sum_add_distrib, ite_add_ite, add_zero]
    using congrArg₂ (· + ·) (h t ht) (h' t ht)

/-- Both literals of an entry carry the same tokens, and the weights share the secret. -/
def thresholdScheme (k : ℕ) (color : ν → F) : Scheme (Token ν F) where
  carrier := {q | (∀ p y, q.2 (p, y, false) = q.2 (p, y, true)) ∧ Shares k color (q.1 • 1) (total q.2)}
  zero_mem' := ⟨fun _ _ => rfl, shares_total_zero⟩
  add_mem' h h' := ⟨fun p y => congrArg₂ (· + ·) (h.1 p y) (h'.1 p y), h.2.total_add h'.2⟩
  smul_mem' b q h := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rw [zero_smul]
      exact ⟨fun _ _ => rfl, shares_total_zero⟩
    · rwa [one_smul]

/-- "The entries whose two literals are true have at least `k` colors." -/
def thresholdLine (k : ℕ) (color : ν → F) (label : ν → Bool → Literal G) : Line (Token ν F) G :=
  ⟨fun i => label i.1 i.2.2, thresholdScheme k color⟩

theorem one_mem_thresholdScheme :
    (1, c) ∈ thresholdScheme k color ↔ (∀ p y, c (p, y, false) = c (p, y, true)) ∧ Shares k color 1 (total c) := by
  rw [← one_smul F2 (1 : F)]
  rfl

theorem Shares.tokens_mem [DecidableEq F] (h : Shares k color 1 u) : (1, tokens u) ∈ thresholdScheme k color :=
  one_mem_thresholdScheme.2 ⟨fun _ _ => rfl, by rwa [total_tokens]⟩

end

/-! ## New weights -/

variable [DecidableEq F] [Group G] [MulAction G X] [DecidableEq S] {x : X}

/-- The gate `((p, y, b), z)` passes the old token `z` of member `b` of `p` on to the new token `y` of `p`, if `y` is
the new weight of `p`. The additive map `θ`, with `θ 1 = 1`, selects an odd number of these old tokens. -/
def reweigh [DecidableEq ι] (θ : F →+ F2) (x : X) (literal : ι → Literal G) (ρ : Reweighing ι F) :
    WideRound (Token (ι × ι) F) F (Summary F) G X S where
  inference w := .keep x (literal (member w.1.2.2 w.1.1))
  left w := ((member w.1.2.2 w.1.1, member w.1.2.2 w.1.1), w.2, false)
  right w := ((member w.1.2.2 w.1.1, member w.1.2.2 w.1.1), w.2, false)
  weight w i := (if i.1.1 = i.1.2 ∧ i.2.2 = false then i.2.1 else 0) •
    ((ρ.form i.1.1, if i.1.1 = w.1.1.1 then 1 else 0, if i.1.1 = w.1.1.2 then 1 else 0) : Summary F)
  test w m := θ (w.2 / member w.1.2.2 m.2) * if w.1.2.1 = ρ.value w.1.1 m ∧ w.1.2.1 ≠ 0 then 1 else 0
  sources o := univ.image fun z => ((o, z), none)

theorem summary_reweigh [Fintype ι] [DecidableEq ι] (θ : F →+ F2) (literal : ι → Literal G) (ρ : Reweighing ι F)
    (c : Token (ι × ι) F → F2) (w : Token (ι × ι) F × F) : ∑ i, c i • (reweigh (S := S) θ x literal ρ).weight w i =
      (∑ e, total c (e, e) • ρ.form e, total c (w.1.1.1, w.1.1.1), total c (w.1.1.2, w.1.1.2)) := by
  have linear (m : ι → Summary F) :
      ∑ i : Token (ι × ι) F, c i • (if i.1.1 = i.1.2 ∧ i.2.2 = false then i.2.1 else 0) • m i.1.1 =
        ∑ e, total c (e, e) • m e := by
    simp only [Fintype.sum_prod_type, total, sum_smul, smul_assoc]
    refine sum_congr rfl fun e _ => (sum_eq_single e (fun e' _ ne => by simp [ne.symm]) (by simp)).trans (by simp)
  refine (linear fun e => (ρ.form e, if e = w.1.1.1 then 1 else 0, if e = w.1.1.2 then 1 else 0)).trans ?_
  refine Prod.ext Prod.fst_sum (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem valid_reweigh [Fintype ι] [DecidableEq ι] {θ : F →+ F2} {literal : ι → Literal G} {ρ : Reweighing ι F}
    {color : ι → F} {color' : ι × ι → F} (one : θ 1 = 1) (masks : ∀ e, IsMask (literal e).mask)
    (h : ρ.Valid k color color') :
    (reweigh (S := S) θ x literal ρ).Valid x (thresholdLine k (diagonal color) fun p b => literal (member b p))
      (thresholdLine k color' fun p b => literal (member b p)) where
  conjunctive _ := rfl
  infers w := by
    refine ⟨fun _ => literal (member w.1.2.2 w.1.1), Inference.valid_keep (masks _), fun o τ source => ?_⟩
    obtain ⟨z, -, eq⟩ := mem_image.1 source
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨mem_singleton_self _, rfl⟩
  agree _ _ _ _ := rfl
  sound c hc t values := by
    let u (e : ι) : F := total c (e, e)
    have shares : Shares k color 1 u := fun t ht =>
      (moment_diagonal_color color (total c) t).symm.trans ((one_mem_thresholdScheme.1 hc).2 t ht)
    suffices new : (fun o => ∑ q ∈ (reweigh θ x literal ρ).sources o, t q.1 q.2) = tokens (ρ.weights u) from
      new ▸ (h.shares u shares).tokens_mem
    funext ⟨p, y, b⟩
    have gate (z : F) : t ((p, y, b), z) none =
        θ (c ((member b p, member b p), z, false) • z / u (member b p)) * tokens (ρ.weights u) (p, y, b) := by
      refine ((sum_singleton (t ((p, y, b), z)) none).symm.trans (values ((p, y, b), z))).trans ?_
      rw [summary_reweigh]
      show c ((member b p, member b p), z, false) * _ = _
      rcases F2.eq_zero_or_one (c ((member b p, member b p), z, false)) with bit | bit <;> rw [bit]
      · simp
      · rw [one_mul, one_smul]
        cases b <;> rfl
    rw [reweigh, sum_image fun _ _ _ _ eq => by simpa using eq]
    simp only [gate, ← sum_mul, ← map_sum, ← sum_div]
    change θ (u (member b p) / u (member b p)) * _ = _
    by_cases zero : u (member b p) = 0
    · have : ρ.weights u p = 0 := h.members u p (by cases b; exacts [.inl zero, .inr zero])
      simp [tokens, this]
    · rw [div_self zero, one, one_mul]

/-! ## New literals -/

variable [Fintype ν] [DecidableEq ν] [Fintype S]

/-- Each token of an entry `p` goes through `inference p`, and comes out as a token of some entry `target p τ`. -/
def rewrite (color : ν → F) (inference : ν → Inference G X (Option S)) (target : ν → Option S → ν) :
    WideRound (Token ν F) F (Summary F) G X S where
  inference w := inference w.1.1
  left w := (w.1.1, w.1.2.1, false)
  right w := (w.1.1, w.1.2.1, true)
  weight _ _ := 0
  test _ _ := 1
  sources o :=
    (univ.filter fun q : ν × Option S => color q.1 ≠ 0 ∧ q.2 ∈ (inference q.1).slots ∧ target q.1 q.2 = o.1).image
      fun q => (((q.1, o.2.1, false), 0), q.2)

theorem valid_rewrite {color color' : ν → F} {label label' : ν → Bool → Literal G}
    {inference : ν → Inference G X (Option S)} {target : ν → Option S → ν} (conjunctive : ∀ p, (inference p).either = 0)
    (infers : ∀ p, ∃ R, (inference p).Valid x (label p false) (label p true) R ∧
      ∀ τ ∈ (inference p).slots, ∀ b, label' (target p τ) b = R τ)
    (colors : ∀ p, color p ≠ 0 → ∀ τ ∈ (inference p).slots, color' (target p τ) = color p) :
    (rewrite color inference target).Valid x (thresholdLine k color label) (thresholdLine k color' label') where
  conjunctive w := conjunctive _
  infers w := by
    refine (infers w.1.1).imp fun R hR => ⟨hR.1, fun o τ source => ?_⟩
    obtain ⟨q, hq, eq⟩ := mem_image.1 source
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨-, slot, eq⟩ := (mem_filter.1 hq).2
    exact ⟨slot, (congrArg (label' · o.2.2) eq.symm).trans (hR.2 _ slot _)⟩
  agree w _ _ hc := hc.1 _ _
  sound c hc t values := by
    obtain ⟨equal, shares⟩ := one_mem_thresholdScheme.1 hc
    refine one_mem_thresholdScheme.2 ⟨fun _ _ => rfl, fun j hj => Eq.trans ?_ (shares j hj)⟩
    simp only [moment_total]
    refine sum_congr rfl fun y _ => ?_
    -- Each old token is divided among entries of its own color.
    have divided (p : ν) : c (p, y, false) = ∑ τ ∈ (inference p).slots, t ((p, y, false), 0) τ :=
      (equal p y).trans ((values ((p, y, false), 0)).trans (mul_one _)).symm
    have incoming (p' : ν) : ∑ q ∈ (rewrite color inference target).sources (p', y, false), t q.1 q.2 =
        ∑ q : ν × Option S, if color q.1 ≠ 0 ∧ q.2 ∈ (inference q.1).slots ∧ target q.1 q.2 = p' then
          t ((q.1, y, false), 0) q.2 else 0 := by
      rw [Counting.rewrite, sum_image fun _ _ _ _ eq => by simpa [Prod.ext_iff] using eq, sum_filter]
    simp only [incoming, divided, sum_smul]
    rw [sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    by_cases absent : color p = 0
    · simp [absent]
    · calc _ = ∑ τ ∈ (inference p).slots, t ((p, y, false), 0) τ • (y * color' (target p τ) ^ (j + 1)) := by
            simp [absent, ite_and]
        _ = _ := sum_congr rfl fun τ hτ => by rw [colors p absent τ hτ]

end KeysThatCompose.Counting
