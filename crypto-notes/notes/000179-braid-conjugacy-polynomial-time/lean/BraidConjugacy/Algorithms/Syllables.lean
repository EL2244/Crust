import BraidConjugacy.Loops.Boundary
import BraidConjugacy.Loops.Size
import BraidConjugacy.Braids.Tubes

/-!
# Syllables

Draw a vertical line on each side of a block of pegs. The lines cut a loop into segments, and the segments between them
are the *syllables* of the loop: its maximal subwords in the letters of the block. They are the paper's arcs of a curve
in a piece (Proposition 9.2). The syllables of a simple loop are simple, and a braid that keeps the two lines in place
takes syllables to syllables.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {lo hi lo' hi' k n H : ℕ} {a b c p q s t x : F} {π : Braid} {cuts : Finset ℕ}

/-- The loop `x` does not start with a letter of the block. -/
def Outside (lo hi : ℕ) (x : F) : Prop := dir x ≤ 2 * lo ∨ 2 * hi < dir x

/-- `s` is a maximal subword of `x` in the letters of the block. -/
structure IsSyllable (lo hi : ℕ) (x s : F) : Prop where
  ne_one : s ≠ 1
  mem : s ∈ Fr lo hi
  split : ∃ p q, Outside lo hi p ∧ Outside lo hi q ∧ p * x = s * q

theorem outside_one : Outside lo hi 1 := .inl (by simp)

theorem not_outside (mem : s ∈ Fr lo hi) (ne : s ≠ 1) : ¬Outside lo hi s := by
  have := dir_of_mem_Fr mem
  have := mt dir_eq_zero.1 ne
  unfold Outside
  omega

theorem Outside.toWord_mul (hq : Outside lo hi q) (mem : s ∈ Fr lo hi) : (s * q).toWord = s.toWord ++ q.toWord :=
  toWord_mul_of_dir fun eq => dir_eq_zero.1 (by have := dir_of_mem_Fr (inv_mem mem); unfold Outside at hq; omega)

theorem Outside.not_mul (hq : Outside lo hi q) (mem : s ∈ Fr lo hi) (ne : s ≠ 1) : ¬Outside lo hi (s * q) := by
  rw [Outside, dir, hq.toWord_mul mem, headSide_append (mt toWord_eq_nil_iff.1 ne)]
  exact not_outside mem ne

/-- The test for the letters of a block. -/
def inBlock (lo hi : ℕ) (l : Letter) : Bool := lo ≤ l.1 ∧ l.1 < hi

theorem outside_iff : Outside lo hi x ↔ ∀ l ∈ x.toWord.head?, ¬inBlock lo hi l := by
  rw [Outside, dir]
  rcases x.toWord with _ | ⟨⟨i, _ | _⟩, w⟩ <;> simp [inBlock] <;> omega

theorem outside_inv_iff : Outside lo hi x⁻¹ ↔ ∀ l ∈ x.toWord.getLast?, ¬inBlock lo hi l := by
  rw [outside_iff, toWord_inv, invRev, List.head?_reverse, List.getLast?_map]
  cases x.toWord.getLast? <;> simp [inBlock]

/-- The longest initial part of `x` in the letters of the block. -/
def leading (lo hi : ℕ) (x : F) : F := mk (x.toWord.takeWhile (inBlock lo hi))

theorem toWord_leading : (leading lo hi x).toWord = x.toWord.takeWhile (inBlock lo hi) :=
  (toWord_of_eq_append List.takeWhile_append_dropWhile.symm).1

theorem leading_mem : leading lo hi x ∈ Fr lo hi :=
  mk_mem_Fr fun l hl => by simpa [inBlock] using List.mem_takeWhile_imp hl

theorem outside_rest : Outside lo hi ((leading lo hi x)⁻¹ * x) := by
  rw [outside_iff, leading, (toWord_of_eq_append List.takeWhile_append_dropWhile.symm).2]
  intro l hl
  have := List.head?_dropWhile_not (inBlock lo hi) x.toWord
  rw [Option.mem_def.1 hl] at this
  simpa using this

theorem Outside.leading_mul (hq : Outside lo hi q) (mem : s ∈ Fr lo hi) : leading lo hi (s * q) = s := by
  by_contra ne
  refine hq.not_mul (s := (leading lo hi (s * q))⁻¹ * s) (mul_mem (inv_mem leading_mem) mem) (mt inv_mul_eq_one.1 ne) ?_
  rw [mul_assoc]
  exact outside_rest

/-- The same notion, in terms of the reduced word. -/
theorem isSyllable_iff : IsSyllable lo hi x s ↔ s ≠ 1 ∧ s ∈ Fr lo hi ∧ ∃ u v, x.toWord = u ++ s.toWord ++ v ∧
    (∀ l ∈ u.getLast?, ¬inBlock lo hi l) ∧ ∀ l ∈ v.head?, ¬inBlock lo hi l := by
  constructor
  · rintro ⟨ne, mem, p, q, hp, hq, eq⟩
    refine ⟨ne, mem, p⁻¹.toWord, q.toWord, ?_, outside_inv_iff.1 (by rwa [inv_inv]), outside_iff.1 hq⟩
    rw [eq_inv_mul_of_mul_eq eq, List.append_assoc, ← hq.toWord_mul mem]
    exact toWord_mul_of_dir fun h => (hq.not_mul mem ne (by rwa [Outside, ← h, inv_inv])).elim
  · rintro ⟨ne, mem, u, v, eq, hu, hv⟩
    have right := (toWord_of_eq_append eq).2
    have left := (toWord_of_eq_append (eq.trans (List.append_assoc ..))).1
    refine ⟨ne, mem, (mk u)⁻¹, _, outside_inv_iff.2 (by rwa [left]), outside_iff.2 (by rwa [right]), ?_⟩
    rw [← mul_mk, mk_toWord, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem finite_syllables (x : F) : {s | ∃ lo hi, IsSyllable lo hi x s}.Finite := by
  refine (x.toWord.sublists.finite_toSet.image mk).subset fun s ⟨lo, hi, h⟩ => ?_
  obtain ⟨-, -, u, v, eq, -⟩ := isSyllable_iff.1 h
  exact ⟨s.toWord, List.mem_sublists.2 (List.IsInfix.sublist ⟨u, v, eq.symm⟩), mk_toWord⟩

/-! ## Syllables are simple and small -/

/-- Continuing three loops of the block outside it does not change their circular order. -/
theorem cyc_mul_outside (ha : a ∈ Fr lo hi) (hb : b ∈ Fr lo hi) (hc : c ∈ Fr lo hi) (hp : Outside lo hi p)
    (hq : Outside lo hi q) (ht : Outside lo hi t) (h : Cyc a b c) : Cyc (a * p) (b * q) (c * t) := by
  -- Continue one loop at a time. From its end, the other two are reached through the block and the continuation is not.
  have step {a b c p q t : F} (ha : a ∈ Fr lo hi) (hb : b ∈ Fr lo hi) (hc : c ∈ Fr lo hi) (hp : Outside lo hi p)
      (hq : Outside lo hi q) (ht : Outside lo hi t) (ab : a ≠ b) (ac : a ≠ c) (h : Cyc a (b * q) (c * t)) :
      Cyc (b * q) (c * t) (a * p) := by
    have h₁ := hq.not_mul (mul_mem (inv_mem ha) hb) (mt inv_mul_eq_one.1 ab)
    have h₂ := ht.not_mul (mul_mem (inv_mem ha) hc) (mt inv_mul_eq_one.1 ac)
    have lt : a⁻¹ * b * q < a⁻¹ * c * t :=
      lt_of_cyc_one (by simpa only [inv_mul_cancel, mul_assoc] using cyc_mul_left a⁻¹ h)
    have : Cyc (a⁻¹ * b * q) (a⁻¹ * c * t) p := by
      unfold Outside at h₁ h₂
      rcases hp with hp | hp
      exacts [.inr (.inr ⟨lt_of_dir_lt (by omega), lt⟩), .inl ⟨lt, lt_of_dir_lt (by omega)⟩]
    simpa only [mul_assoc, mul_inv_cancel_left] using cyc_mul_left a this
  obtain ⟨ab, bc, ca⟩ : a ≠ b ∧ b ≠ c ∧ c ≠ a := by clear * - h; grind [cyc_def]
  have h₁ := step ha hb hc hp outside_one outside_one ab ca.symm (by simpa only [mul_one] using h)
  have h₂ := step hb hc ha hq outside_one hp bc ab.symm (by simpa only [mul_one] using h₁)
  exact step hc ha hb ht hp hq ca bc.symm (by simpa only [mul_one] using h₂)

/-- **A syllable of a simple loop is simple,** since a crossing of the syllable would be a crossing of the loop. -/
theorem IsSyllable.simple (h : IsSyllable lo hi x s) (simple : Simple x) : Simple s := by
  obtain ⟨-, mem, p, q, hp, hq, eq⟩ := h
  intro u cross
  have hu := mem_Fr_of_mem_crossings mem mem cross
  have hus := mul_mem hu mem
  refine simple.not_cross_lifts (a := 1 * p) (b := s * q) (c := u * p) (d := u * s * q) (.inl (by rw [one_mul, eq]))
    (.inl (by rw [mul_assoc, eq, mul_assoc])) (Or.imp (And.imp ?_ ?_) (And.imp ?_ ?_) cross) <;>
    apply cyc_mul_outside (one_mem _) <;> assumption

theorem Small.mul_add (hx : Small H x) (hs : Small k s) : Small (H + k + 1) (x * s) := by
  refine small_iff.2 ⟨Small.norm_mul_le (k := 0) (hx.mono (Nat.le_add_right ..)).norm_le
    (hs.mono (Nat.le_add_left ..)).norm_le, fun m hm => ?_⟩
  have whole := abs_le.1 (hx.abs_wind_le (between_right 1 x))
  rw [abs_le]
  rcases hm.or x with h | h
  · have := abs_le.1 (hx.abs_wind_le h); omega
  · have := abs_le.1 (hs.abs_wind_sub_le h); omega

/-- A subword winds at most twice as far as the whole word. -/
theorem Small.between (h : Small H x) (ha : Between 1 a x) (hb : Between 1 b x) : Small (3 * H + 1) (a⁻¹ * b) := by
  have part {m : F} (hm : Between 1 m x) : Small H m := by
    simpa only [mk_toWord] using h.of_prefix (between_one_iff.1 hm)
  exact (((part ha).inv (h.abs_wind_le ha)).mul_add (part hb)).mono (by omega)

theorem IsSyllable.small (h : IsSyllable lo hi x s) (small : Small H x) : Small (3 * H + 1) s := by
  obtain ⟨-, -, u, v, eq, -⟩ := isSyllable_iff.1 h
  have := small.between (between_of_prefix ⟨_, (eq.trans (List.append_assoc ..)).symm⟩) (between_of_prefix ⟨_, eq.symm⟩)
  rwa [← mul_mk, inv_mul_cancel_left, mk_toWord] at this

/-! ## Braids that keep the block in place -/

/-- The loops that start with one of the first `k` pegs form an initial segment of the order. -/
theorem dir_le_iff : dir x ≤ 2 * k ↔ x ≤ (around 0 k)⁻¹ := by
  constructor
  · exact le_around_inv_of_dir (n := (x.toWord.map (·.1 + 1)).sum) <| mem_Fr_iff.2 fun l hl =>
      ⟨Nat.zero_le _, List.le_sum_of_mem (List.mem_map_of_mem (f := (·.1 + 1)) hl)⟩
  · intro h
    have := dir_mono h
    have := dir_of_mem_Fr (inv_mem (around_mem_Fr (le_refl 0) (le_refl k)))
    omega

/-- The braid keeps the two lines beside the block in place. -/
def KeepsBlock (lo hi : ℕ) (π : Braid) : Prop := lo ≤ hi ∧ π • around 0 lo = around 0 lo ∧ π • around 0 hi = around 0 hi

theorem KeepsBlock.inv (h : KeepsBlock lo hi π) : KeepsBlock lo hi π⁻¹ :=
  ⟨h.1, inv_smul_eq_iff.2 h.2.1.symm, inv_smul_eq_iff.2 h.2.2.symm⟩

theorem KeepsBlock.smul_around (h : KeepsBlock lo hi π) : π • around lo hi = around lo hi := by
  rw [eq_inv_mul_of_mul_eq (around_mul_around (Nat.zero_le lo) h.1), smul_mul', smul_inv', h.2.1, h.2.2]

theorem KeepsBlock.smul_mem (h : KeepsBlock lo hi π) (mem : s ∈ Fr lo hi) : π • s ∈ Fr lo hi :=
  let ⟨_, hγ, eq⟩ := exists_restriction h.smul_around
  eq s mem ▸ smul_mem_Fr hγ mem

theorem smul_around_of_outside (hπ : π ∈ Br lo hi) (h : k ≤ lo ∨ hi ≤ k) : π • around 0 k = around 0 k :=
  h.elim (fun h => smul_eq_self_of_disjoint hπ (around_mem_Fr le_rfl le_rfl) (.inl h)) (smul_around hπ (Nat.zero_le _))

theorem Outside.smul (h : Outside lo hi x) (hπ : KeepsBlock lo hi π) : Outside lo hi (π • x) := by
  have same {k : ℕ} (hk : π • around 0 k = around 0 k) : dir (π • x) ≤ 2 * k ↔ dir x ≤ 2 * k := by
    rw [dir_le_iff, dir_le_iff, ← π.smul_le_smul (x := x), smul_inv', hk]
  rwa [Outside, ← not_le, same hπ.2.1, same hπ.2.2, not_le]

theorem leading_smul (hπ : KeepsBlock lo hi π) : leading lo hi (π • x) = π • leading lo hi x := by
  simpa only [← smul_mul', mul_inv_cancel_left] using
    ((outside_rest (x := x)).smul hπ).leading_mul (hπ.smul_mem (leading_mem (x := x)))

/-- **A braid that keeps the block in place takes syllables to syllables.** -/
theorem IsSyllable.smul (h : IsSyllable lo hi x s) (hπ : KeepsBlock lo hi π) : IsSyllable lo hi (π • x) (π • s) :=
  let ⟨p, q, hp, hq, eq⟩ := h.split
  ⟨fun e => h.ne_one (by rw [← inv_smul_smul π s, e, smul_one]), hπ.smul_mem h.mem, π • p, π • q,
    hp.smul hπ, hq.smul hπ, by rw [← smul_mul', eq, smul_mul']⟩

/-- A loop is the product of its syllables, so a braid that fixes them fixes it. -/
theorem smul_eq_of_syllables (first : 0 ∈ cuts) (last : n ∈ cuts) (mem : x ∈ Fr 0 n)
    (h : ∀ lo hi s, IsBlock cuts lo hi → IsSyllable lo hi x s → π • s = s) : π • x = x := by
  suffices ∀ k p q, q.norm = k → q ∈ Fr 0 n → p * x = q →
      (∀ lo hi, IsBlock cuts lo hi → Outside lo hi p ∨ Outside lo hi q) → π • q = q from
    this _ 1 x rfl mem (one_mul x) fun _ _ _ => .inl outside_one
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro p q rfl hq eq changes
    by_cases ne : q = 1
    · rw [ne, smul_one]
    have range := not_outside hq ne
    unfold Outside at range
    obtain ⟨lo, hi, block, h₁, h₂⟩ := exists_isBlock (i := (dir q - 1) / 2) first last (Nat.zero_le _) (by omega)
    have inside : ¬Outside lo hi q := by unfold Outside; omega
    obtain ⟨s, t, hs, ht, rfl⟩ : ∃ s t, s ∈ Fr lo hi ∧ Outside lo hi t ∧ q = s * t :=
      ⟨_, _, leading_mem, outside_rest, (mul_inv_cancel_left (leading lo hi q) q).symm⟩
    have ne : s ≠ 1 := by rintro rfl; exact inside (by rwa [one_mul])
    have hp := (changes lo hi block).resolve_right inside
    have word := ht.toWord_mul hs
    rw [smul_mul', h lo hi s block ⟨ne, hs, p, t, hp, ht, eq⟩, ih t.norm ?_ (s⁻¹ * p) t rfl
      (mem_Fr_iff.2 fun l hl => mem_Fr_iff.1 hq l (by simp [word, hl])) (by rw [mul_assoc, eq, inv_mul_cancel_left])]
    · intro lo' hi' block'
      have := hp.not_mul (inv_mem hs) (inv_ne_one.2 ne)
      have := block.eq_or_disjoint block'
      unfold Outside at *
      omega
    · have := List.length_pos_iff.2 (mt toWord_eq_nil_iff.1 ne)
      simp only [FreeGroup.norm, word, List.length_append]
      omega

/-- A braid that maps a finite set of loops into itself fixes each of them, since it preserves their order. -/
theorem Braid.smul_eq_of_finite (π : Braid) {X : Set F} (finite : X.Finite) (maps : ∀ x ∈ X, π • x ∈ X) (hx : x ∈ X) :
    π • x = x :=
  have := finite.to_subtype
  have mono : StrictMono fun y : X => (⟨π • y.1, maps _ y.2⟩ : X) := fun _ _ h => π.smul_lt_smul.2 h
  congrArg Subtype.val (mono.apply_eq (x := ⟨x, hx⟩))

/-- A braid that keeps the block in place and fixes a loop fixes each of its syllables. -/
theorem IsSyllable.smul_eq (h : IsSyllable lo hi x s) (hπ : KeepsBlock lo hi π) (fixed : π • x = x) : π • s = s :=
  π.smul_eq_of_finite (X := {s | IsSyllable lo hi x s}) ((finite_syllables x).subset fun _ h => ⟨_, _, h⟩)
    (fun _ h => fixed ▸ IsSyllable.smul h hπ) h

end BraidConjugacy
