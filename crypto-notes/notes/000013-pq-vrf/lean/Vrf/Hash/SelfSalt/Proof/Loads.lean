import Vrf.Hash.SelfSalt.Statement
import Vrf.Math.Database.Statement
import Vrf.Hash.Bias.Proof.Chance
/-! The database games of section 4: winning entries and loads. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum Quantum.Textbook Vrf.Database Vrf.Hash.Bias
variable {X Msg : Type} {w : ℕ} [hw : Fact (w ≤ 32)]

/-- A map of finite groups onto another keeps the uniform law. -/
theorem unif_map_hom {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (f : A →+ B) (h : Function.Surjective f) :
    (unif A).map f = unif B := by
  have k (b b' : B) : ((unif A).map f) b = ((unif A).map f) b' := by
    obtain ⟨a, e⟩ := h (b - b')
    conv_lhs => rw [← unif_map_add a, PMF.map_comp]
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
    refine mean_congr _ fun x _ => ind_congr ?_
    simp only [Function.comp, map_add, e]
    exact ⟨fun c => by rw [sub_add_eq_add_sub_of c], fun c => by rw [c, sub_add_cancel]⟩
  ext b
  have s := ((unif A).map f).tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl fun b' _ => k b' b, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at s
  rw [unif_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans s)
where sub_add_eq_add_sub_of {B : Type} [AddGroup B] {b b' c : B} (h : b - b' + c = b) : c = b' :=
  add_left_cancel (h.trans (sub_add_cancel b b').symm)
abbrev cw (y : Node) : Str w := cut w y hw.out
def cutHom (w : ℕ) [hw : Fact (w ≤ 32)] : Node →+ Str w := ⟨⟨cw, rfl⟩, fun _ _ => rfl⟩
theorem cut_onto : Function.Surjective (cw (w := w)) := fun x =>
  ⟨fun i => if h : i < w then x ⟨i, h⟩ else 0, funext fun i => by simp [cw, cut]⟩
theorem unif_cut : (unif Node).map cw = unif (Str w) := unif_map_hom (cutHom w) cut_onto
theorem pr_cut (W : Set (Str w)) (k : ℕ) (h : W.encard ≤ k) : pr (unif Node) (cw · ∈ W) ≤ k / 256 ^ w := by
  rw [← pr_map (unif Node) cw (· ∈ W), unif_cut, pr_le_iff (by positivity)]
  refine (mean_unif_set W k h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp [ENNReal.ofReal_pow]
theorem pr_cut_eq (a : Str w) : pr (unif Node) (cw · = a) ≤ 1 / 256 ^ w := by
  simpa using pr_cut {a} 1 (by simp)

variable (e : Point w Msg ↪ X)
abbrev Ix := Fin (2 ^ 32)
/-- The guessed parity and the answers that are fixed in advance. -/
abbrev Fix (X : Type) := ℕ × (X → Option Node)
abbrev Load (w : ℕ) := Bool × Half × Ix × Str w
/-- The entry counts for the load: its answer is a, or that of the fixed point with the same step and first value and with b. -/
def counts (T : X → Option Node) : Load w → X × Node → Prop
  | (false, ρ, j, a), d => (∃ b c, d.1 = e (.link ρ j b c)) ∧ cw d.2 = a
  | (true, ρ, j, b), d => ∃ a b' t, d.1 = e (.link ρ j a b') ∧ T (e (.link ρ j a b)) = some t ∧ cw (w := w) d.2 = cw t
def Wins (s : Fix X) (D : Entries X Node) : Prop := ∃ (ρ : Half) (j : Ix) (a b b' c : Str w) (y y' t : Node), j % 2 = s.1 ∧
  s.2 (e (.link ρ j a b)) = some t ∧ (e (.link ρ (j + 1) b c), y) ∈ D ∧ cw y = a ∧ (e (.link ρ j a b'), y') ∈ D ∧
  cw (w := w) y' = cw t
def game {σ : Type} (start : PMF σ) (fix : σ → Fix X) : Game X Node Empty Unit σ (Load w) :=
  ⟨start, fun _ k => k.elim, fun s _ _ => s, fun s => Wins e (fix s), fun s i D => (D.filter (counts e (fix s).2 i)).card, 32⟩
theorem counts_rare (T) (i : Load w) (x) : pr (unif Node) (fun y => counts e T i (x, y)) ≤ 1 / 256 ^ w := by
  by_cases h : ∃ y₀, counts e T i (x, y₀)
  · obtain ⟨y₀, h⟩ := h
    refine (pr_mono _ fun y k => ?_).trans (pr_cut_eq (cw y₀))
    obtain ⟨_ | _, ρ, j, a⟩ := i
    · exact k.2.trans h.2.symm
    · obtain ⟨a, b, t, u, v, r⟩ := h
      obtain ⟨a', b', t', u', v', r'⟩ := k
      cases e.injective (u.symm.trans u')
      rw [r, r', Option.some.inj (v.symm.trans v')]
  · rw [pr_false _ (not_exists.1 h)]; positivity
theorem parity (j : Ix) : ((j + 1 : Ix) : ℕ) % 2 ≠ j % 2 := by
  rw [Fin.val_add]; have : ((1 : Ix) : ℕ) = 1 := rfl
  omega
theorem wins_rare {_ : DecidableEq (X × Node)} {s : Fix X} {D : Entries X Node} (x) (n : ¬ Wins e s D)
    (l : ∀ i, (D.filter (counts e s.2 i)).card ≤ 31) : pr (unif Node) (fun y => Wins e s (insert (x, y) D)) ≤ 31 / 256 ^ w := by
  by_cases h : ∃ ρ j a b, x = e (.link ρ j a b); swap
  · refine (pr_false _ fun y ⟨ρ, j, a, b, b', c, y₁, y₂, t, p, f, m, u, m', u'⟩ => ?_).trans_le (by positivity)
    rcases Finset.mem_insert.1 m with k | m
    · exact h ⟨_, _, _, _, (congrArg Prod.fst k).symm⟩
    rcases Finset.mem_insert.1 m' with k | m'
    · exact h ⟨_, _, _, _, (congrArg Prod.fst k).symm⟩
    exact n ⟨ρ, j, a, b, b', c, y₁, y₂, t, p, f, m, u, m', u'⟩
  obtain ⟨ρ, j, a, b, rfl⟩ := h
  let first (z : X) : Str w := if h : ∃ b, ∃ ρ j c, z = e (.link ρ j b c) then h.choose else 0
  have hf (ρ j b c) : first (e (.link ρ j b c)) = b := by
    have h : ∃ b', ∃ ρ' j' c', e (.link ρ j b c) = e (.link ρ' j' b' c') := ⟨_, _, _, _, rfl⟩
    obtain ⟨_, _, _, k⟩ := h.choose_spec
    simp only [first, dif_pos h]
    exact (Point.link.inj (e.injective k)).2.2.1.symm
  let W : Finset (Str w) := if (j : ℕ) % 2 = s.1 then
      (D.filter (counts e s.2 (false, ρ, j + 1, a))).image fun d => cw ((s.2 (e (.link ρ j a (first d.1)))).getD 0)
    else (D.filter (counts e s.2 (true, ρ, j - 1, a))).image fun d => first d.1
  have c : W.card ≤ 31 := by unfold W; split <;> exact Finset.card_image_le.trans (l _)
  refine (pr_mono _ fun y ⟨ρ', j', a', b₁, b', c, y₁, y₂, t, p, f, m, u, m', u'⟩ => ?_).trans
    (by exact_mod_cast pr_cut (W : Set _) 31 (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast c))
  rcases Finset.mem_insert.1 m with k | m₁
  · obtain ⟨k₁, rfl⟩ := Prod.mk.inj k
    cases e.injective k₁
    have q : ¬ ((j' + 1 : Ix) : ℕ) % 2 = s.1 := p ▸ parity j'
    rcases Finset.mem_insert.1 m' with k' | m₂
    · exact absurd (congrArg (· % 2) (congrArg Fin.val (Point.link.inj (e.injective (Prod.mk.inj k').1)).2.1)).symm (parity j')
    simp only [W, if_neg q, add_sub_cancel_right, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    exact ⟨_, ⟨m₂, _, _, t, rfl, f, u'⟩, (hf ..).trans u.symm⟩
  rcases Finset.mem_insert.1 m' with k | m₂
  · obtain ⟨k₁, rfl⟩ := Prod.mk.inj k
    cases e.injective k₁
    simp only [W, if_pos p, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    refine ⟨_, ⟨m₁, ⟨_, _, rfl⟩, u⟩, ?_⟩
    rw [hf, f]; exact u'.symm
  exact (n ⟨ρ', j', a', b₁, b', c, y₁, y₂, t, p, f, m₁, u, m₂, u'⟩).elim
theorem Wins.mono {s : Fix X} {D D' : Entries X Node} (h : D ⊆ D') : Wins e s D → Wins e s D' :=
  fun ⟨ρ, j, a, b, b', c, y, y', t, p, f, m, u, m', u'⟩ => ⟨ρ, j, a, b, b', c, y, y', t, p, f, h m, u, h m', u'⟩
theorem game_ok {σ : Type} (start : PMF σ) (fix : σ → Fix X) (N : ℕ) :
    (game e start fix).Ok N (31 / 256 ^ w) (1 / 256 ^ w) 0 := by
  have load (s i D) : (game e start fix).load s i D = (D.filter (counts e (fix s).2 i)).card := rfl
  have top : (game e start fix).top = 32 := rfl
  have wins (s D) : (game e start fix).wins s D = Wins e (fix s) D := rfl
  refine ⟨fun s _ => ⟨?_, fun i => by rw [load]; rfl⟩, fun s D D' _ h => ⟨Wins.mono e h, fun i => ?_⟩, fun s D x _ n l => ?_,
    fun s D x i _ => ⟨fun y => ?_, (pr_mono _ fun y k => ?_).trans (counts_rare e (fix s).2 i x)⟩, fun _ _ k => Empty.elim k⟩
  · rw [wins]; rintro ⟨_, _, _, _, _, _, _, _, _, _, _, m, _⟩; exact Finset.notMem_empty _ m
  · rw [load, load]; exact Finset.card_le_card (Finset.filter_subset_filter _ h)
  · simp only [wins] at n ⊢
    refine wins_rare e x n fun i => ?_
    by_contra c
    exact l ⟨i, by rw [load, top]; omega⟩
  · rw [load, load, Finset.filter_insert]; split
    exacts [@Finset.card_insert_le _ (_) _ _, Nat.le_succ _]
  · by_contra c
    rw [load, load, Finset.filter_insert, if_neg c] at k; exact lt_irrefl _ k
omit hw in
theorem card_load : Fintype.card (Load w) ≤ loads w := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, loads]
  exact le_of_eq (by rw [← mul_assoc, ← mul_assoc]; norm_num)
end Vrf.Hash.SelfSalt
