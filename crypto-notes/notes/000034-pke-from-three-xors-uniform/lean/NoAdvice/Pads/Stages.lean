import NoAdvice.Pads.Choices
import NoAdvice.Method.Private
import ThreeXors.Pads.Splitting.SplittingWithExplicitWindows

/-! # Expanding over copies, one level at a time

To split a sum of blind products at a prescribed cut, Three XORs expands it over g copies of the coordinates of each of
h levels. Each level contributes fewer than 2^g products. The formulas are explicit and have polynomially many terms.
They use an order on the copies, and partitions of the columns that come from `HasPatterns`. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.Keys.Node Unif Finset Function

reuse Pke.Keys.Node in ThreeXors.Pads.Splitting.SplittingEqualityIndicator :
  exists_arc rise ite_eq_sum_rise injective_of_rise_ne_zero dependsOn_rise

variable {α : Type} {e : α → Unif.Tree} {g h : ℕ} {n : α → ℕ}

/-- The splitting of "g values are equal" is computed once the values are numbered. -/
theorem exists_eqSplit (g : ℕ) [NeZero g] {N : α → Type} [∀ a, Coded (N a)] [∀ a, Fintype (N a)]
    [∀ a, DecidableEq (N a)] (hN : Listed e N) : ∃ E : ∀ a, EqSplit g (N a), (PTime e fun a => (E a).δ) ∧
      (PTime e fun a => (E a).S) ∧ (PTime e fun a => (E a).α) ∧ PTime e fun a => (E a).β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne g)
  obtain ⟨ix, hix, -⟩ := hN.exists_equivFin
  have := hN.piConst (Fin (m + 1))
  obtain ⟨up, hup, split, injective, depends, sum⟩ : ∃ up : ∀ a, Finset (Fin (m + 1)) → (Fin (m + 1) → N a) → F2,
      PTime e up ∧ (∀ a (E S : Finset (Fin (m + 1))) b, up a E b = up a {x ∈ E | x ∈ S} b * up a {x ∈ E | x ∉ S} b) ∧
      (∀ a E, m ≤ #E → ∀ b, up a E b ≠ 0 → Injective b) ∧
      (∀ a (E S : Finset (Fin (m + 1))), (∀ x ∈ E, x ∈ S ∧ x + 1 ∈ S) → DependsOn (up a E) S) ∧
      ∀ a b, (if ∀ u v, b u = b v then 1 else 0) = ∑ E, up a E b := by
    have time : PTime e fun a (E : Finset (Fin (m + 1))) (b : Fin (m + 1) → N a) =>
        ∏ u ∈ E, if (ix a (b u)).val < (ix a (b (u + 1))).val then (1 : F2) else 0 := by
      generalize next : (fun u : Fin (m + 1) => u + 1) = f
      simp only [show ∀ u : Fin (m + 1), u + 1 = f u from congrFun next]
      ptime
    let order (a) : LinearOrder (N a) := .lift' (ix a) (ix a).injective
    exact ⟨fun a => rise, time.congr fun a => funext₂ fun E b => prod_congr rfl fun u _ => if_congr Iff.rfl rfl rfl,
      fun _ _ _ _ => (prod_filter_mul_prod_filter_not _ _ _).symm,
      fun _ _ le _ => injective_of_rise_ne_zero le, fun _ _ _ => dependsOn_rise, fun _ b => ite_eq_sum_rise b⟩
  choose S nonempty nonempty' arc using fun E : Split (m + 1) => exists_arc E.2
  refine ⟨fun a => {
    δ := fun b => ∑ E with ¬#E + 2 ≤ m + 1, up a E b
    S := S
    α := fun E => up a {x ∈ E.1 | x ∈ S E}
    β := fun E => up a {x ∈ E.1 | x ∉ S E}
    injective := fun b ne => ?_
    nonempty := nonempty
    compl_nonempty := nonempty'
    α_dep := fun E => depends _ _ _ fun x mem => by simpa [← arc _ x (mem_filter.1 mem).1] using (mem_filter.1 mem).2
    β_dep := fun E => depends _ _ _ fun x mem => by simpa [← arc _ x (mem_filter.1 mem).1] using (mem_filter.1 mem).2
    eq := fun b => ?_ }, by dsimp only; ptime, .const S, by dsimp only; ptime, by dsimp only; ptime⟩
  · obtain ⟨E, mem, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact injective a E (by have := (mem_filter.1 mem).2; omega) b ne
  · rw [sum, ← sum_filter_add_sum_filter_not _ fun E => #E + 2 ≤ m + 1, add_comm]
    exact congrArg _ ((sum_subtype _ (by simp) _).trans (sum_congr rfl fun E _ => split ..))

theorem LogSize.words {G : ∀ a, Finset (Fin (n a))} (hn : LogSize e n) (hG : PTime e G) : Listed e fun a => G a → F2 :=
  (Listed.coeFinset hG).tables (hn.pbound.two_pow_of_le fun a => by simpa using card_le_univ (G a))

theorem ptime_updateFinset {G : ∀ a, Finset (Fin (n a))} {x : ∀ a, V (n a)} {y : ∀ a, G a → F2} (hx : PTime e x)
    (hG : PTime e G) (hy : PTime e y) : PTime e fun a => updateFinset (x a) (G a) (y a) := by
  have := hx.listed
  unfold updateFinset
  ptime

theorem ptime_check {G : ∀ a, Finset (Fin (n a))} {part : ∀ a, Fin (n a) → Fin g} {U : α → Finset (Fin g)}
    {b : ∀ a, Fin g → G a → F2} (hX : Listed e fun a => V (n a)) (hG : PTime e G) (hpart : PTime e part)
    (hU : PTime e U) (hb : PTime e b) : PTime e fun a => check (G a) (part a) (U a) (b a) := by
  have := hpart.listed
  unfold check
  ptime

theorem ptime_expand {G : ∀ a, Finset (Fin (n a))} {part : ∀ a, Fin (n a) → Fin g} {U : α → Finset (Fin g)}
    {γ : ∀ a, (Fin g → G a → F2) → F2} {φ : ∀ a, (Fin h → Fin g) → Table (Fin (n a))} (colour : (Fin h → Fin g) → Fin g)
    (hX : Listed e fun a => V (n a)) (hG : PTime e G) (hpart : PTime e part) (hU : PTime e U) (hγ : PTime e γ)
    (hφ : PTime e φ) : PTime e fun a => expand (G a) (part a) colour (U a) (γ a) (φ a) := by
  have := hγ.listed
  have := hpart.listed
  unfold expand
  ptime [ptime_check, ptime_updateFinset]

variable {I₀ A : α → Type} [∀ a, Coded (I₀ a)] [∀ a, Fintype (I₀ a)] [∀ a, Coded (A a)] [∀ a, Finite (A a)]
  {Y : ∀ a, Finset (Fin (n a))} {G : ∀ a, Fin (h + 1) → Finset (Fin (n a))} {w t : α → ℕ} {K : α → Fin (h + 1) → ℕ}

/-- The terms of a stage are listed, with their labels, coefficients and points. -/
def ComputedStage (e : α → Unif.Tree) {m : ℕ} (st : ∀ a, Stage (Y a) (G a) (I₀ a) g (w a) m) : Prop :=
  ∃ _ : ∀ a, Coded (st a).I, (PTime e fun a => (st a).label) ∧ (PTime e fun a => (st a).coeff) ∧
    PTime e fun a => (st a).view

theorem ComputedStage.zero (hn : LogSize e n) (hI : Listed e I₀) (few : ∀ a, Fintype.card (I₀ a) ≤ 2 ^ w a) :
    ComputedStage e fun a => Stage.zero (Y a) (G a) g (few a) := by
  have := hn.cube
  have label : PTime e fun a (i : I₀ a) => i := by ptime
  have coeff : PTime e fun a (_ : I₀ a) (_ : V (n a)) => (1 : F2) := by ptime
  have view : PTime e fun a (_ : I₀ a) (_ : Fin h → Fin g) (x : V (n a)) => x := by ptime
  exact ⟨fun a => inferInstanceAs (Coded (I₀ a)), label, coeff, view⟩

theorem ComputedStage.succ {i : Fin h} {st : ∀ a, Stage (Y a) (G a) (I₀ a) g (w a) i} [∀ a, Coded (st a).I]
    {part : ∀ a, (st a).I → Fin (n a) → Fin g} {E : ∀ a, EqSplit g (G a i.castSucc → F2)} (hn : LogSize e n)
    (hG : PTime e fun a => G a i.castSucc) (hlabel : PTime e fun a => (st a).label)
    (hcoeff : PTime e fun a => (st a).coeff) (hview : PTime e fun a => (st a).view) (hpart : PTime e part)
    (hδ : PTime e fun a => (E a).δ) (low : ∀ a i, Disjoint (Y a) (G a i))
    (apart : ∀ a, Pairwise fun i i' => Disjoint (G a i) (G a i')) :
    ComputedStage e fun a => (st a).succ (low a) (apart a) (part a) (E a) := by
  have ⟨_, _, _, _⟩ := hn
  have := hlabel.listed.prod hδ.listed
  have label : PTime e fun a (x : (st a).I × (Fin g → G a i.castSucc → F2)) => (st a).label x.1 := by ptime
  have coeff : PTime e fun a (x : (st a).I × (Fin g → G a i.castSucc → F2)) z =>
    (st a).coeff x.1 z * ((E a).δ x.2 * check _ (part a x.1) univ x.2 z) := by ptime [ptime_check]
  have view : PTime e fun a (x : (st a).I × (Fin g → G a i.castSucc → F2)) (l : Fin h → Fin g) z =>
    (st a).view x.1 l (updateFinset z _ (x.2 (l i))) := by ptime [ptime_updateFinset]
  exact ⟨fun a => inferInstanceAs (Coded ((st a).I × (Fin g → G a i.castSucc → F2))), label, coeff, view⟩

/-- The passage through the first m levels (the induction in Lemma 10.2(a)). Up to a remainder, the array is the value
of stage m plus the products of the levels below m, and the stage and the factors are computed. -/
theorem exists_computed_stage [NeZero g] (patterns : HasPatterns e n g) {col : ∀ a i, Fin (n a) → Fin (K a i)}
    {φ : ∀ a, I₀ a → (Fin h → Fin g) → Table (Fin (n a))} {p q : ∀ a, Index g h → A a → I₀ a → Table (Fin (n a))}
    {r : ∀ a, A a → A a → I₀ a → Table (Fin (n a))} {U U' : ∀ a, Index g h → Finset (Fin (n a))}
    (hn : LogSize e n) (hA : Listed e A) (hG : PTime e G) (hw : PTime e w) (ht : PTime e t) (hK : PTime e K)
    (hcol : PTime e col) (hφ : PTime e φ) (hp : PTime e p) (hq : PTime e q)
    (low : ∀ a i, Disjoint (Y a) (G a i)) (apart : ∀ a, Pairwise fun i i' => Disjoint (G a i) (G a i'))
    (few : ∀ a, Fintype.card (I₀ a) ≤ 2 ^ w a) (small : ∀ a i, K a i ≤ n a)
    (long : ∀ a (i : Fin h), 4 * g ^ 2 * (logCard (G a) g (w a) i + g + t a + 1) ≤ K a i.castSucc)
    (blind : ∀ a i l, φ a i l ∈ Bl (Y a)) (sub : ∀ a j, U a j ⊆ Y a) (sub' : ∀ a j, U' a j ⊆ Y a)
    (memp : ∀ a j x i, p a j x i ∈ Bl (U a j) ∧ ∀ l, p a j x i ∈ Bl (G a l))
    (memq : ∀ a j x i, q a j x i ∈ Bl (U' a j) ∧ ∀ l, q a j x i ∈ Bl (G a l))
    (product : ∀ a j x y i, p a j x i * q a j y i = r a x y i) {m : ℕ} (le : m ≤ h) :
    ∃ (st : ∀ a, Stage (Y a) (G a) (I₀ a) g (w a) m) (P Q : ∀ a, Index g h → A a → Table (Fin (n a))),
      ComputedStage e st ∧ PTime e P ∧ PTime e Q ∧ (∀ a j x, P a j x ∈ Bl (U a j)) ∧ (∀ a j y, Q a j y ∈ Bl (U' a j)) ∧
      ∀ a x y, (Stage.zero (Y a) (G a) g (few a)).value (r a x y) (φ a) + (st a).value (r a x y) (φ a) +
        ∑ i : Fin h with i.1 < m, ∑ j, P a (i, j) x * Q a (i, j) y ∈ thin ∅ (G a) (col a) (t a) := by
  have ⟨_, _, _, _⟩ := hn
  have := hφ.listed
  induction m with
  | zero =>
    exact ⟨fun a => .zero _ _ g (few a), fun _ _ _ => 0, fun _ _ _ => 0, .zero hn hφ.listed few, by ptime, by ptime,
      fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, by simp [CharTwo.add_self_eq_zero]⟩
  | succ m ih =>
    obtain ⟨st, P, Q, ⟨_, hlabel, hcoeff, hview⟩, hP, hQ, memP, memQ, rest⟩ := ih (by omega)
    obtain ⟨i, rfl⟩ : ∃ i : Fin h, i.1 = m := ⟨⟨m, le⟩, rfl⟩
    have hI := hlabel.listed
    have level : PTime e fun a => G a i.castSucc := by ptime
    have := (hn.words level).piConst (Fin g)
    -- The next level needs a partition of its columns for each term, and a splitting of the equality of copies.
    obtain ⟨C, hC, parts⟩ :=
      patterns.exists_parts (w := fun a => logCard (G a) g (w a) i) (K := fun a => K a i.castSucc) hn hI
        (by unfold logCard; ptime) ht (by ptime) (fun a => (st a).card_le) (fun _ => small _ _) fun a => long a i
    obtain ⟨E, hδ, hS, hα, hβ⟩ := exists_eqSplit g (hn.words level)
    let part (a) (x : (st a).I) (y : Fin (n a)) := C a x (col a i.castSucc y)
    have hpart : PTime e part := by unfold part; ptime
    have hfactor : PTime (ext e fun a => (st a).I) fun p => (st p.1).factor (φ p.1) p.2 := by unfold Stage.factor; ptime
    refine ⟨fun a => (st a).succ (low a) (apart a) (part a) (E a),
      fun a j x => if j.1 = i then (st a).left (part a) (E a) j.2 (p a j x) (φ a) else P a j x,
      fun a j y => if j.1 = i then (st a).right (part a) (E a) j.2 (q a j y) (φ a) else Q a j y,
      .succ hn level hlabel hcoeff hview hpart hδ low apart,
      by unfold Stage.left; ptime [ptime_expand], by unfold Stage.right; ptime [ptime_expand],
      fun a j x => ?_, fun a j y => ?_, fun a x y => ?_⟩
    · dsimp only
      split_ifs
      exacts [(st a).left_mem_Bl (low a) _ _ _ (sub _ _) (fun _ => (memp ..).1) (blind a), memP _ _ _]
    · dsimp only
      split_ifs
      exacts [(st a).right_mem_Bl (low a) _ _ _ (sub' _ _) (fun _ => (memq ..).1) (blind a), memQ _ _ _]
    · rw [filter_lt_succ i, sum_insert (by simp), sum_congr (g := fun i => ∑ j, P a (i, j) x * Q a (i, j) y) rfl
        fun i' mem => by simp only [Fin.ne_of_val_ne (j := i) (mem_filter.1 mem).2.ne, ite_false]]
      simp only [ite_true]
      convert add_mem (rest a x y) ((st a).value_add_value_succ_mem (low a) (apart a) (E a) (col := col a) (parts a)
        (fun j k => (memp a (i, j) x k).2 _) (fun j k => (memq a (i, j) y k).2 _) (fun j => product a (i, j) x y)
          (φ a)) using 1
      linear_combination -CharTwo.add_self_eq_zero ((st a).value (r a x y) (φ a))

end NoAdvice
