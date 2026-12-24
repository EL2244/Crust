import ThreeXors.Paper.General.Segments
import Shared.Cryptography.Indist
import Shared.Probability.Part

/-! # Tests of the tree and of pads

The tree has the shape that the paper describes, and pads are neither impossible nor to be had for free. `Segments`
shows that the segments partition the coordinates. -/

namespace ThreeXors.Paper
open Complexity Cryptography

/-! ## The shape of the tree -/

namespace PadTree
variable {t : PadTree}

/-- The recursion that defines the exponent E bounds the one that defines the segments. -/
theorem start_le_pow (hκ : 0 < t.κ) (two : 2 ≤ t.ω) (r : ℕ) :
    6 ≤ (fun e => t.κ * (e + 2) + 8)^[r] 6 ∧ t.start r ≤ t.ω ^ (fun e => t.κ * (e + 2) + 8)^[r] 6 := by
  induction r with
  | zero => exact ⟨le_rfl, Nat.zero_le _⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply', start]
    generalize (fun e => t.κ * (e + 2) + 8)^[r] 6 = e, t.ω = ω at *
    obtain ⟨six, ih⟩ := ih
    have one : 1 ≤ ω := by omega
    have columns : ω * (10 * ω ^ 2 + t.start r) ≤ ω ^ (e + 2) := calc
      _ ≤ ω * (2 ^ 4 * ω ^ 2 + ω ^ e) := by gcongr; norm_num
      _ ≤ ω * (ω ^ 4 * ω ^ 2 + ω ^ e) := by gcongr
      _ ≤ ω * (2 * ω ^ e) := by rw [← pow_add, two_mul]; gcongr
      _ ≤ ω * (ω * ω ^ e) := by gcongr
      _ = _ := by ring
    refine ⟨by omega, ?_⟩
    calc _ ≤ ω ^ (t.κ * (e + 2) + 2) + 24 * ω ^ 2 * (ω ^ (e + 2)) ^ t.κ := by
          gcongr
          exact ih.trans (Nat.pow_le_pow_right one (by nlinarith))
      _ = 25 * ω ^ (t.κ * (e + 2) + 2) := by ring
      _ ≤ ω ^ 6 * ω ^ (t.κ * (e + 2) + 2) := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left two 6).trans' (by norm_num))
      _ = _ := by ring

theorem Fits.start_le (fits : t.Fits) : t.start (segments t.κ) ≤ t.ω ^ exponent t.κ := by
  obtain ⟨hκ, wide, -⟩ := fits
  have pos : 0 < segments t.κ := by unfold segments tiers; positivity
  exact (start_le_pow hκ (le_trans (le_trans (by omega) (Nat.le_mul_of_pos_left _ pos)) wide) _).2

/-- If the tree fits, then no segment is empty. -/
theorem segment_nonempty (fits : t.Fits) (r : Fin (segments t.κ)) : (t.segment r).Nonempty := by
  have ⟨_, _, hz, room⟩ := fits
  have grows : StrictMono (t.z * t.start ·) := t.start_strictMono.const_mul hz
  have last : t.z * t.start (segments t.κ) ≤ t.n :=
    (mul_comm ..).trans_le ((Nat.mul_le_mul_right _ fits.start_le).trans room)
  exact ⟨⟨t.z * t.start r, (grows r.2).trans_le last⟩, le_rfl, .inl (grows (Nat.lt_add_one _))⟩

/-- There is a choice of columns, so that `HasPads` asks for something. -/
theorem columns_exist (pos : 0 < t.z) : Nonempty t.Columns := ⟨fun _ _ _ => ⟨0, by unfold columns; positivity⟩⟩

/-- No node is deeper than B p, since its last step would be in a negative tier. -/
theorem IsNode.length_le {ν : List t.Step} (node : t.IsNode ν) : ν.length ≤ tiers t.κ * stepsPerTier t.κ := by
  obtain _ | ⟨τ, μ⟩ := ν
  · exact Nat.zero_le _
  have reached : 0 ≤ t.tierAfter μ := node.2 τ μ List.suffix_rfl ▸ Int.natCast_nonneg _
  rw [tierAfter] at reached
  exact Nat.lt_mul_of_div_lt (by omega) (Nat.succ_pos _)

/-- There are nodes of every depth up to B p. Step number q p + i takes segment number i of the tier B - 1 - q. -/
theorem exists_node (t : PadTree) {e : ℕ} (he : e ≤ tiers t.κ * stepsPerTier t.κ) :
    ∃ ν, t.IsNode ν ∧ ν.length = e := by
  let p := stepsPerTier t.κ
  let turn (r : ℕ) := p * (tiers t.κ - 1 - r / (p + 5)) + r % (p + 5)
  suffices ∃ ν, t.IsNode ν ∧ ν.length = e ∧ ∀ τ ∈ ν, turn τ.1 < e from this.imp fun _ h => ⟨h.1, h.2.1⟩
  induction e with
  | zero => exact ⟨[], by simp [IsNode], rfl, by simp⟩
  | succ e ih =>
    obtain ⟨ν, node, length, used⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt (show e / p < tiers t.κ from Nat.div_lt_of_lt_mul (mul_comm p _ ▸ he))
    have small : e % p < p + 5 := (Nat.mod_lt _ (Nat.succ_pos _)).trans_le (Nat.le_add_right p 5)
    obtain ⟨r, quotient, remainder⟩ : ∃ r : Fin (segments t.κ), r / (p + 5) = b ∧ r % (p + 5) = e % p :=
      ⟨⟨e % p + (p + 5) * b, show _ < tiers t.κ * (p + 5) by rw [hb]; nlinarith [Nat.zero_le (e / p * (p + 5))]⟩,
        (Nat.div_mod_unique (by omega)).2 ⟨rfl, small⟩⟩
    have fresh : turn r = e := by simp [turn, quotient, remainder, hb, Nat.div_add_mod]
    obtain ⟨T, -, card⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin (t.columns r))) (n := t.z)
      (by rw [Finset.card_fin]; exact Nat.le_mul_of_pos_right t.z (by positivity))
    refine ⟨⟨r, T, card⟩ :: ν, ⟨node.1.cons fun mem => ?_, fun τ μ suffix => ?_⟩, by simp [length], ?_⟩
    · obtain ⟨τ, taken, rfl⟩ := List.mem_map.1 mem
      exact (used τ taken).ne fresh
    · obtain ⟨⟨⟩⟩ | earlier := List.suffix_cons_iff.1 suffix
      · change ((r / (p + 5) : ℕ) : ℤ) = tiers t.κ - 1 - (ν.length / p : ℕ)
        rw [quotient, length]
        omega
      · exact node.2 τ μ earlier
    · exact List.forall_mem_cons.2 ⟨Nat.lt_succ_of_le fresh.le, fun τ mem => Nat.lt_succ_of_lt (used τ mem)⟩

/-- The depths of the nodes are exactly those at which the tree may be truncated. -/
theorem exists_node_iff (t : PadTree) (e : ℕ) : Nonempty (t.Nodes (· = e)) ↔ e ≤ tiers t.κ * stepsPerTier t.κ :=
  ⟨fun ⟨_, node, length⟩ => length ▸ node.length_le, fun he => nonempty_subtype.2 (t.exists_node he)⟩

/-- A segment has at most ω^E z columns, so there are at most (4 ω^E)^z ways to pick z of them. -/
theorem Fits.choose_columns_le (fits : t.Fits) (r : Fin (segments t.κ)) :
    (t.columns r).choose t.z ≤ (4 * t.ω ^ exponent t.κ) ^ t.z := by
  have few : t.columns r ≤ t.z * t.ω ^ exponent t.κ := Nat.mul_le_mul_left _ <| calc
    _ ≤ t.start (r + 1) := le_add_left ((Nat.le_self_pow fits.1.ne' _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    _ ≤ _ := (t.start_strictMono.monotone r.2).trans fits.start_le
  refine (Nat.choose_le_choose _ few).trans ((Nat.cast_le (α := ℝ)).1 ((Nat.choose_le_pow_div _ _).trans ?_))
  generalize t.ω ^ exponent t.κ = U
  push_cast
  calc _ = (t.z : ℝ) ^ t.z / t.z.factorial * U ^ t.z := by ring
    _ ≤ Real.exp t.z * U ^ t.z := by gcongr; exact Real.pow_div_factorial_le_exp _ t.z.cast_nonneg _
    _ ≤ _ := by rw [← Real.exp_one_pow, mul_pow]; gcongr; linarith [Real.exp_one_lt_d9]

/-- From **Theorem 18.14(a).** There are at most 2^u nodes, since a node is a list of at most R steps. So a pad has far
fewer products than its array has rows. -/
theorem card_nodes_le (fits : t.Fits) (depth : ℕ → Prop) : Fintype.card (t.Nodes depth) ≤ 2 ^ t.u := by
  have ⟨_, wide, hz, _⟩ := fits
  let R := segments t.κ
  have injective : Function.Injective fun (ν : t.Nodes depth) (i : Fin R) => ν.val[i.val]? := by
    have short (ν : t.Nodes depth) : ν.val.length ≤ R := by simpa using ν.2.1.1.length_le_card
    exact fun ν μ same => Subtype.ext <| List.ext_getElem?' fun i lt =>
      congrFun same ⟨i, lt.trans_le (max_le (short ν) (short μ))⟩
  have steps : Fintype.card t.Step < 2 ^ R * (4 * t.ω ^ exponent t.κ) ^ t.z := calc
    _ ≤ R * (4 * t.ω ^ exponent t.κ) ^ t.z := by
      simpa using Finset.sum_le_card_nsmul .univ _ _ fun r _ => fits.choose_columns_le r
    _ < _ := Nat.mul_lt_mul_of_pos_right R.lt_two_pow_self (by positivity)
  calc _ ≤ Fintype.card (Fin R → Option t.Step) := Fintype.card_le_of_injective _ injective
    _ = (Fintype.card t.Step + 1) ^ R := by rw [Fintype.card_pi_const, Fintype.card_option]
    _ ≤ (2 ^ R * (2 ^ 2 * (2 ^ t.j) ^ exponent t.κ) ^ t.z) ^ R := Nat.pow_le_pow_left steps R
    _ = 2 ^ (R * (R * 1 + (exponent t.κ * t.j + 2) * t.z)) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ t.u := Nat.pow_le_pow_right two_pos <| by
      linarith [Nat.mul_le_mul_right t.z (show R * (R + exponent t.κ * t.j + 2) ≤ _ from wide),
        Nat.mul_le_mul_left (R * R) (show 1 ≤ _ from hz)]

end PadTree

/-! ## Pads -/

variable {n : ℕ} {Y E : Type} [Fintype Y] (Ω : Y → Set (Fin n)) {π : E → Set (Fin n)} (v : ℕ)

/-- If one window is empty, then the masks are all the tables, and there are perfect pads. -/
theorem perfect_pads {ϑ : E} (empty : π ϑ = ∅) (S : ℕ) : HasPadsOfWidth Ω π v S 0 := by
  refine fun D cut => ⟨Unit, inferInstance, inferInstance, 0, 0, fun _ _ _ => ⟨zero_mem _, zero_mem _⟩, ?_⟩
  have uniform (M : Submodule F2 (Table n)) (all : M = blind D) :
      (law fun (p : Unit × (Str v → Str v → M)) α β => (p.2 α β : Table n)) =
        law fun (f : Str v → Str v → blind D) α β => (f α β : Table n) := by
    subst all
    exact law_snd fun (f : Str v → Str v → blind D) α β => (f α β : Table n)
  refine Indist.of_eq ((law_congr (by simp)).trans (uniform (⨆ ϑ, blind (D ∪ π ϑ)) ?_))
  exact le_antisymm (iSup_le fun _ _ => DependsOn.mono (by simp)) (le_iSup_of_le ϑ (by simp [empty]))

/-- That is the case for the tree truncated at depth 0. -/
theorem root_has_perfect_pads {t : PadTree} (col : t.Columns) (S : ℕ) :
    HasPadsOfWidth (fun η : t.Nodes (· < 0) × Fin t.ω => t.nodeSet col η.1) (fun ν : t.Nodes (· = 0) => t.path col ν)
      v S 0 :=
  perfect_pads _ v (ϑ := ⟨[], by simp [PadTree.IsNode], rfl⟩) (by simp [PadTree.path]) S

/-- **Masks alone are not pads.** If there are no products and the windows share a coordinate, then one gate tells a
mask from a uniform table: it compares two entries that differ in that coordinate. -/
theorem products_are_needed [IsEmpty Y] {i : Fin n} (shared : ∀ ϑ, i ∈ π ϑ) {ε : ℝ} (pads : HasPadsOfWidth Ω π v 1 ε) :
    1 / 2 ≤ ε := by
  obtain ⟨Key, _, _, P, Q, -, secure⟩ := pads ∅ fun _ => ∅
  let test (F : Str v → Str v → Table n) : F2 := F 0 0 (Pi.single i 1) - F 0 0 0
  have masks : ⨆ ϑ, blind (∅ ∪ π ϑ) ≤ blind {i} := iSup_le fun ϑ _ => DependsOn.mono (by simpa using shared ϑ)
  have same {f : Table n} (mem : f ∈ blind {i}) : f (Pi.single i 1) = f 0 := mem fun _ ne => Pi.single_eq_of_ne ne _
  -- Adding the table x ↦ x i flips the test, so it accepts half of all tables.
  have half : ((unif (Str v → Str v → blind (n := n) ∅)).pr fun f => test (f · ·) = 1) = 1 / 2 := by
    let shift (_ _ : Str v) : blind (n := n) ∅ := ⟨(· i), fun _ _ h => h i (by simp)⟩
    have flips (f : Str v → Str v → blind (n := n) ∅) : test ((shift + f) · ·) = 1 ↔ ¬test (f · ·) = 1 := by
      simpa [test, shift] using (by decide : ∀ a b : F2, 1 + a - b = 1 ↔ ¬a - b = 1) _ _
    have invariant := congrArg (·.pr fun f => test (f · ·) = 1) (law_add_left shift)
    simp only [pr_law, flips, Law.pr_not] at invariant
    linarith
  have advantage := secure test (IsProj.op (· - ·) (by fun_prop) (by fun_prop))
  rw [pr_law, pr_law, half, Law.pr_eq_zero _ fun p => by simp [test, same (masks (p.2 0 0).2)]] at advantage
  simpa using advantage

end ThreeXors.Paper
