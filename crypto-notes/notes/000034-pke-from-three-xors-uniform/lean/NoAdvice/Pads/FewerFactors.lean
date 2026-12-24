import NoAdvice.Method.FastTime
import NoAdvice.Pads.Halving
import NoAdvice.Pads.Choices
import ThreeXors.Pads.FewerFactors.ManyFactorsToFew
import ThreeXors.Pads.Splitting.SplittingAtTwoScales

/-! # From many factors to few

A product of fewer than 2^Q blind factors is rewritten as a sum of products of 32 (Q + 1)³ factors, up to a remainder.
The new factors come from halving the degree, and are computed. The remainder is harmless if the old windows are
assigned by good hash tags. The tags are a random choice that can be checked. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.Halving.Bx Pke.BiasedNoise Pke.BiasedNoise.Node Unif Finset

/-- Two entries of an array of tables are in the same table, at points that differ only inside the moving window j. -/
def Moving {Row J : Type} {n : ℕ} (Z : J → V n → Finset (Fin n)) (j : J) (p p' : Row × V n) : Prop :=
  p.1 = p'.1 ∧ ∀ c ∉ Z j p.2, p.2 c = p'.2 c

/-- Each old factor has a team of new windows, and two teams share fewer than half of their members. -/
structure Teams (L : Type) [Fintype L] (Q : ℕ) : Type where
  u : ℕ
  team : L → Finset (Fin (2 * u) × Fin 16)
  u_eq : u = (Q + 1) ^ 2
  few : Fintype.card L < 2 ^ Q
  card_team : ∀ l, #(team l) = 2 * u
  card_inter : ∀ l l', l ≠ l' → #(team l ∩ team l') < u

namespace Teams
variable {L : Type} [Fintype L] {Q : ℕ}

theorem nonempty (few : Fintype.card L < 2 ^ Q) : Nonempty (Teams L Q) :=
  let ⟨team, size, inter⟩ := exists_sets_inter_lt (L := L) (nums few).1
  ⟨⟨_, team, rfl, few, size, inter⟩⟩

variable (τ : Teams L Q)

abbrev Member : Type := Fin (2 * τ.u) × Fin 16
/-- The new windows. Each of the Q + 1 rounds has its own. -/
abbrev Window : Type := Fin (Q + 1) × τ.Member
/-- The number of new products for each old one. -/
def terms : ℕ := Q * (2 ^ Fintype.card L * (2 * Fintype.card τ.Member) ^ (2 * Fintype.card L))

theorem u_pos : 0 < τ.u := τ.u_eq ▸ Nat.pow_pos Q.succ_pos
instance : Nonempty (Fin (2 * τ.u)) := ⟨⟨0, Nat.mul_pos two_pos τ.u_pos⟩⟩
theorem card_member : Fintype.card τ.Member = 32 * (Q + 1) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, τ.u_eq]
  ring
theorem card_window : Fintype.card τ.Window = 32 * (Q + 1) ^ 3 := by
  rw [Fintype.card_prod, card_member, Fintype.card_fin]
  ring

section OneRule
variable {n c : ℕ} (G P : Finset (Fin n)) (H : τ.Window → Finset (Fin n))

open Classical in
/-- For every point and every few moves, t of the tags give each moved point to the factor that is read there. -/
def GoodTags (t : ℕ) (tags : Fin c → Tags (Q + 1) (Fin n) τ.Member) : Prop :=
  ∀ x : cubeOn G × (Fin (deg (Fintype.card L) Q) → Option (L × cubeOn G)), t ≤ #{k | ∀ i p, x.2 i = some p →
    (∃ q, MoveIn G H (τ.team p.1) q p.2.1) → Given H (τ.team p.1) τ.u (tags k) (x.1.1 + p.2.1)}

open Classical in
/-- The window of factor l consists of the columns whose tags give the point to l. -/
def rule (col : Fin n → Fin c) (tags : Fin c → Tags (Q + 1) (Fin n) τ.Member) (l : L) (x : V n) : Finset (Fin n) :=
  {y ∈ P | Given H (τ.team l) τ.u (tags (col y)) x}

/-- Half of all long lists of tags are good. -/
theorem rare_bad_tags {t : ℕ} (long : 2 ^ (256 * (Q + 1) ^ 3) * (#G + Fintype.card L + t + 1) ≤ c) :
    Rare 1 fun tags : Fin c → _ => ¬τ.GoodTags G H t tags := by
  classical
  obtain ⟨-, degree, cost⟩ := nums τ.few
  rw [← τ.u_eq] at degree
  rw [← τ.card_member] at cost
  unfold GoodTags
  generalize deg (Fintype.card L) Q = δ at *
  refine (rare_unserved (ι := Fin c) (t := t) (T := #G + δ * (#G + Fintype.card L + 1)) (Nat.two_pow_pos _)
    (fun x : cubeOn G × (Fin δ → Option (L × cubeOn G)) =>
      le_pr_given (G := G) (H := H) (fun p => τ.card_team p.1) (fun p => p.2.1) degree τ.u_pos x.1.1 x.2) ?_ ?_).mono
    fun tags bad good => bad fun x => (good x).trans (card_le_card fun k mem => by simpa using mem)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_coe, card_cubeOn,
      Fintype.card_fin]
    rw [pow_add, mul_comm δ, pow_mul, pow_succ, pow_add]
    gcongr
    nlinarith [Nat.lt_two_pow_self (n := Fintype.card L), Nat.two_pow_pos #G]
  · rw [Fintype.card_fin c, ← pow_succ']
    refine le_trans ?_ ((Nat.mul_le_mul_right _ cost).trans long)
    rw [mul_assoc (2 ^ _)]
    refine Nat.mul_le_mul_left _ ?_
    have : δ * (#G + Fintype.card L + 1) ≤ δ * (#G + Fintype.card L + t + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [add_mul δ, one_mul]
    omega

variable {G P H}

theorem isRule (inside : ∀ j, H j ⊆ G) (col : Fin n → Fin c) (tags) : IsRule G P (τ.rule P H col tags) := by
  classical
  exact ⟨fun l x x' same => by simp only [rule, given_congr inside same], fun _ _ => filter_subset ..,
    fun x l l' ne => disjoint_filter.2 fun _ _ h h' => (h.le_card_inter τ.u_pos h').not_gt (τ.card_inter l l' ne)⟩

/-- With good tags, a product of few values at moved points is a remainder. -/
theorem vals_le_thin (inside : ∀ j, H j ⊆ G) (apart : Disjoint G P) {col : Fin n → Fin c} {t : ℕ} {tags}
    (good : τ.GoodTags G H t tags) {h : L → Table (Fin n)} (blind : ∀ l, Free (τ.rule P H col tags l) (h l)) (q : ℕ) :
    vals G H τ.team h q ^ deg (Fintype.card L) Q ≤ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t := by
  classical
  rw [vals, Submodule.span_pow, Submodule.span_le]
  intro T mem
  obtain ⟨F, rfl⟩ := Set.mem_pow.1 mem
  have item (i) : ∃ o : Option (L × cubeOn G), (∀ p ∈ o, ∃ q, MoveIn G H (τ.team p.1) q p.2) ∧
      (F i).1 = o.elim 1 fun p x => h p.1 (x + p.2) := by
    obtain one | ⟨l, d, q, -, move, eq⟩ := (F i).2
    · exact ⟨none, by simp, one⟩
    · refine ⟨some (l, ⟨d, mem_cubeOn.2 fun y out => by_contra fun ne => out (move.support y ne)⟩), fun p mem => ?_, eq⟩
      obtain rfl := Option.some.inj mem
      exact ⟨q, move⟩
  choose task move eq using item
  refine LocalGenerators.thin_of_fibers col apart fun w zero => ?_
  obtain ⟨s, sub, size⟩ := exists_subset_card_eq (good (⟨w, mem_cubeOn.2 zero⟩, task))
  refine ⟨s, size, fun x x' fiber same => ?_⟩
  rw [List.prod_ofFn, Finset.prod_apply, Finset.prod_apply]
  refine prod_congr rfl fun i _ => ?_
  rw [eq i]
  obtain value | ⟨p, value⟩ := (task i).eq_none_or_eq_some <;> rw [value]
  · rfl
  refine blind p.1 _ _ fun y out => congrArg (· + p.2.1 y) (same y fun mem => out ?_)
  exact mem_filter.2 ⟨(mem_filter.1 mem).1, (given_congr inside fun y mem => by simp [fiber y mem]).1
    ((mem_filter.1 (sub (mem_filter.1 mem).2)).2 i p value (move i p value))⟩

/-- Wherever the coordinates in R are fixed, the moved values of tables blind to D multiply to remainders. -/
def Absorbs (R G P : Finset (Fin n)) (col : Fin n → Fin c) (t : ℕ) (H : τ.Window → V n → Finset (Fin n))
    (D : L → V n → Finset (Fin n)) : Prop :=
  ∀ (h : L → Table (Fin n)) (w : V n), (∀ l, Free (D l) (h l)) →
    vals G (H · w) τ.team (fun l x => h l (R.piecewise w x)) (Q + 1) ^ deg (Fintype.card L) Q ≤
      Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t

end OneRule

variable [Coded L] {α : Type} {e : α → Unif.Tree} {n c t N : α → ℕ} {R G P : ∀ a, Finset (Fin (n a))}

/-- Good tags are at hand for all windows and all c, t ≤ n. -/
def HasTags (e : α → Unif.Tree) (n : α → ℕ) : Prop :=
  Chooses e fun a (i : Fin (n a + 1) × Fin (n a + 1) × Finset (Fin (n a)) × (τ.Window → Finset (Fin (n a))))
    (tags : Fin i.1 → Tags (Q + 1) (Fin (n a)) τ.Member) => τ.GoodTags i.2.2.1 i.2.2.2 i.2.1 tags

theorem pdec_given {H : ∀ a, τ.Window → Finset (Fin (n a))} {S : α → Finset τ.Member}
    {σ : ∀ a, Tags (Q + 1) (Fin (n a)) τ.Member} {x : ∀ a, V (n a)} (hH : PTime e H) (hS : PTime e S) (hσ : PTime e σ)
    (hx : PTime e x) : PDec e fun a => Given (H a) (S a) τ.u (σ a) (x a) := by
  have := hx.listed
  have : PTime e fun a => differ (H a) (σ a) (x a) := by unfold differ tagOf zeroOn Finset.piecewise; ptime
  unfold Given
  ptime

open scoped Fast in
/-- Good tags are recognized by enumeration. -/
theorem pdec_goodTags {H : ∀ a, τ.Window → Finset (Fin (n a))}
    {tags : ∀ a, Fin (c a) → Tags (Q + 1) (Fin (n a)) τ.Member} (hn : LogSize e n) (hG : PTime e G) (hH : PTime e H)
    (ht : PTime e t) (htags : PTime e tags) : PDec e fun a => τ.GoodTags (G a) (H a) (t a) (tags a) := by
  have ⟨_, _, _, _⟩ := hn
  have := htags.listed
  have cube : Listed e fun a => cubeOn (G a) := .coeFinset (by unfold cubeOn; ptime)
  have := ((Listed.const L).prod cube).option.piConst (Fin (deg (Fintype.card L) Q))
  have moves (a S q d) : MoveIn (G a) (H a) S q d ↔ (∀ y, d y ≠ 0 → y ∈ G a) ∧
      (∀ q' : Fin (Q + 1), q'.val < q.val → ∀ m, ∀ y ∈ H a (q', m), d y = 0) ∧ ∀ m, m ∈ S ↔ ∃ y ∈ H a (q, m), d y ≠ 0 :=
    ⟨fun ⟨x, y, z⟩ => ⟨x, y, z⟩, fun ⟨x, y, z⟩ => ⟨x, y, z⟩⟩
  unfold GoodTags
  simp only [moves]
  ptime [τ.pdec_given]

/-- **Lemma 10.2(b), the rule.** Given the few windows H, the many windows D are computed from good tags. -/
theorem exists_rule {H : ∀ a, τ.Window → V (n a) → Finset (Fin (n a))} {col : ∀ a, Fin (n a) → Fin (c a)}
    (tags : τ.HasTags e n) (hn : LogSize e n) (hG : PTime e G) (hP : PTime e P) (hH : PTime e H) (hc : PTime e c)
    (ht : PTime e t) (hcol : PTime e col) (rule : ∀ a, IsRule (R a) (G a) (H a)) (hRG : ∀ a, Disjoint (R a) (G a))
    (hGP : ∀ a, Disjoint (G a) (P a)) (small : ∀ a, c a ≤ n a)
    (long : ∀ a, 2 ^ (256 * (Q + 1) ^ 3) * (#(G a) + Fintype.card L + t a + 1) ≤ c a) :
    ∃ D : ∀ a, L → V (n a) → Finset (Fin (n a)), PTime e D ∧ (∀ a, IsRule (R a ∪ G a) (P a) (D a)) ∧
      ∀ a, τ.Absorbs (R a) (G a) (P a) (col a) (t a) (H a) (D a) := by
  classical
  obtain ⟨f, hf, good⟩ : ∃ f : ∀ a, (τ.Window → Finset (Fin (n a))) → Fin (c a) → Tags (Q + 1) (Fin (n a)) τ.Member,
      PTime (ext e fun a => τ.Window → Finset (Fin (n a))) (fun p => f p.1 p.2) ∧
      ∀ a W, τ.GoodTags (G a) W (t a) (f a W) := by
    obtain ⟨f, hf, ok⟩ := tags
    have lt (a) : t a < n a + 1 := by
      have := ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (long a)).trans (small a)
      omega
    exact ⟨fun a W => f a (⟨c a, Nat.lt_succ_of_le (small a)⟩, ⟨t a, lt a⟩, G a, W),
      PTime.app (fun p : Σ a, τ.Window → Finset (Fin (n a)) => f p.1)
        (fun p => (⟨c p.1, Nat.lt_succ_of_le (small p.1)⟩, ⟨t p.1, lt p.1⟩, G p.1, p.2)) hf.weaken (by ptime),
      fun a W => ok a (⟨c a, _⟩, ⟨t a, lt a⟩, G a, W) (τ.rare_bad_tags _ _ (long a))⟩
  have := hn.cube
  have one (a w) := τ.isRule (P := P a) (fun j => (rule a).subset j w) (col a) (f a (H a · w))
  refine ⟨fun a l x => τ.rule (P a) (H a · x) (col a) (f a (H a · x)) l x, by unfold Teams.rule; ptime [τ.pdec_given],
    fun a => ⟨fun l x x' same => ?_, fun l x => (one a x).subset l x, fun x => (one a x).disjoint x⟩,
    fun a h w blind => ?_⟩
  · simp only [fun j => (rule a).reads j x x' fun y mem => same y (mem_union_left _ mem)]
    exact (one a x').reads l x x' fun y mem => same y (mem_union_right _ mem)
  · refine τ.vals_le_thin (fun j => (rule a).subset j w) (hGP a) (good a _)
      (fun l x x' same => blind l _ _ fun y out => ?_) _
    have windows (j) := (rule a).reads j ((R a).piecewise w x) w fun _ => piecewise_eq_of_mem _ _ _
    have columns := (one a w).reads l ((R a).piecewise w x) x
      fun _ mem => piecewise_eq_of_notMem _ _ _ (disjoint_right.1 (hRG a) mem)
    simp only [windows, columns] at out
    simp only [Finset.piecewise, same y out]

end Teams
end NoAdvice
