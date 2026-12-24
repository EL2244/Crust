import ThreeXors.IndependentFactors.Shifts.Hybrids.ChangeOfCoins
import ThreeXors.IndependentFactors.Shifts.Hybrids.DecompositionIntoParts
import ThreeXors.IndependentFactors.Shifts.Hybrids.HidingEntriesAndSharings
import ThreeXors.IndependentFactors.Shifts.Hybrids.HybridForNoiseFactors

/-! # The revealed tables look uniform

This file finishes the proof of Theorem 27.8 (`Maps.hides`). The outputs of the bundles are replaced in two phases
(`part_hides`). The first phase takes the passes of level 0, and so makes the selected shares independent of all keys.
The second takes the other bundles, whose messages are affine in these shares. The paper ends the first phase later, at
the rank `top`. Finally the parts are added up to the revealed tables. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Whole
variable (S : Whole)

/-- The counterpart of the condition (Size bounds). `Z` bounds the numbers of roots, records, public tables, plantings,
revealed tables, shares, objects of the noise factors and parts. -/
structure Few (Z : ℕ) : Prop where
  root : Fintype.card S.Rt ≤ Z
  ent : Fintype.card S.Ent ≤ Z
  tri : Fintype.card S.Tri * (Fintype.card S.Pb + S.t * S.π + 1) ≤ Z
  pl : Fintype.card S.Pl ≤ Z
  shown : Fintype.card S.Shown ≤ Z
  shares : Fintype.card (Σ u : S.In, S.Ty × S.Tgs u.1 × S.Out u.1) ≤ Z
  lanes : S.lanes.count ≤ Z
  part : Fintype.card S.Part ≤ Z

end Whole

namespace Maps.Keys
open Whole
variable {S : Whole} {s s' : ℕ} {ε : ℝ} {μ : Maps S s ε} (f : S.Fixed) (hε : 0 ≤ ε)
include hε

/-- For valid shares `x`, any set `P` of root bundles meets the conditions for replacement. -/
theorem owned_entries (P : S.Entry → Prop) {x : S.Shares} (hx : S.Fit x) :
    Owned (S.rank f.c) (fun e : {e // P e} => S.ownEntry e) (fun e => e.1.rank f.c)
      (fun e (k : μ.Keys) => k.entry f x e) (fun e (t : e.1.space) => (t : S.Tb)) s (Fintype.card S.Rt * ε) where
  disjoint e e' ne := disjoint_ownOf (i := .inl e.1) (j := .inl e'.1) fun h => ne (Subtype.ext (Sum.inl.inj h))
  rank e := rank_ownEntry f.c e
  dep e _ _ := entry_dep x e
  hide e := entry_hide hε hx e

/-- The sharing bundles meet the conditions for replacement, with ideal shares `U` that are always valid. -/
theorem owned_shares : ∃ (Ξ : S.In × S.Ty → Type) (_ : ∀ x, Finite (Ξ x)) (_ : ∀ x, Nonempty (Ξ x))
    (U : ∀ x, Ξ x → S.Tgs x.1.1 → S.Out x.1.1 → Fin 2 → S.Tb), (∀ ξ : ∀ x, Ξ x, S.Fit fun x => U x (ξ x)) ∧
      Owned (S.rank f.c) S.ownShare (fun x => S.start 0 x.1.1.1.pass + 2)
        (fun x (k : μ.Keys) => (k.shared x, k.products f x))
        (fun x (q : (∀ l, (S.share x.1.1 x.2).space l) × Ξ x) => (fun l => (q.1 l : S.Tb), U x q.2)) s
        ((Fintype.card S.Rt + 1) * ε) := by
  choose Ξ _ _ U fits hide using share_hide (μ := μ) (f := f) hε
  exact ⟨Ξ, ‹_›, ‹_›, U, fun ξ u ty => fits (u, ty) _,
    fun x x' ne => disjoint_ownOf (i := .inr (.inl x)) (j := .inr (.inl x')) (by simpa using ne),
    rank_ownShare f.c, fun x _ _ => share_dep x, hide⟩

/-- The factor bundle meets the conditions for replacement. -/
theorem owned_lanes (size : s' + 4 * S.lanes.count * 2 ^ S.n ≤ s) :
    Owned (S.rank f.c) (fun _ : Unit => S.ownLanes) (fun _ => (S.R + 1) * S.passWidth)
      (fun _ (k : μ.Keys) => k.onLanes f) (fun _ (t : ∀ i, S.lanes.space i) i => (t i : S.Tb)) s'
      (S.lanes.count * ε) :=
  ⟨fun _ _ ne => absurd rfl ne, fun _ => rank_ownLanes f.c, fun _ _ _ => lanes_dep, fun _ => lanes_hide hε size⟩

omit hε in
/-- For fixed keys the outputs of the root bundles are affine in the shares, so they have a circuit of size 3Z⁴, however
hard their coefficients are to compute. -/
theorem hasCirc_entry (few : S.Few (2 ^ S.n)) (k : μ.Keys) (P : S.Entry → Prop) :
    HasCirc (fun x (e : {e // P e}) => k.entry f x e) (3 * (2 ^ S.n) ^ 4) := by
  have affine : IsAddAffine fun x (e : {e // P e}) => k.entry f x e := .pi fun e => .add (.const _) (msg_affine e.1)
  refine affine.hasCirc.mono ?_
  have entries : Fintype.card {e // P e} ≤ 2 ^ S.n :=
    (Fintype.card_subtype_le P).trans (le_trans (by simp only [Fintype.card_sum (α := S.Entry)]; omega) few.part)
  have shares : len S.Shares ≤ 2 ^ S.n * (2 * 2 ^ S.n) := by
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ few.shares)
    rw [len_pi, Fintype.sum_prod_type, Fintype.card_sigma, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    simp only [len_fun, len_F2, Fintype.card_fun, ZMod.card, Fintype.card_prod S.Ty, Fintype.card_prod (S.Tgs u.1),
      Finset.sum_const, card_univ, smul_eq_mul, Fintype.card_fin, mul_assoc, mul_one]
  simp only [len_fun, len_F2, Fintype.card_fun, ZMod.card, mul_one]
  have pos : 1 ≤ 2 ^ S.n * 2 ^ S.n := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  calc _ ≤ 2 ^ S.n * 2 ^ S.n * (2 ^ S.n * (2 * 2 ^ S.n) + 2 ^ S.n * 2 ^ S.n) := by gcongr
    _ = _ := by ring

/-- The two phases of hybrids. All parts look uniform in their spaces, independent of one another and of the selected
shares. -/
theorem part_hides (few : S.Few (2 ^ S.n)) (size : s' + 4 * (2 ^ S.n) ^ 4 ≤ s) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → S.Shares),
      (law fun k : μ.Keys => (k.products f, k.part f)) ≈[s', 4 * (2 ^ S.n) ^ 2 * ε]
        law fun p : Ξ × ∀ a, S.partSpace a => (U p.1, fun a => (p.2 a : S.Tb)) := by
  obtain ⟨Ξ, _, _, U, fit, shares⟩ := owned_shares (μ := μ) f hε
  refine ⟨∀ x, Ξ x, inferInstance, inferInstance, fun ξ x => U x (ξ x), ?_⟩
  have : Finite S.lanes.Shown := inferInstance
  -- The first phase takes the ranks below `n`, and `P` says that a root bundle belongs to it.
  let n := (S.R + 1) * S.passWidth
  let P (e : S.Entry) : Prop := e.rank f.c < n
  -- Replacing any one bundle costs at most 2Zε, and the hybrid for the noise factors fits into the size.
  have pos : 1 ≤ 2 ^ S.n := Nat.two_pow_pos _
  have root : (Fintype.card S.Rt + 1) * ε ≤ 2 * 2 ^ S.n * ε := by
    gcongr
    exact_mod_cast show _ + 1 ≤ 2 * 2 ^ S.n by have := few.root; omega
  have root' : Fintype.card S.Rt * ε ≤ 2 * 2 ^ S.n * ε := le_trans (by gcongr; simp) root
  have count : S.lanes.count * ε ≤ 2 * 2 ^ S.n * ε := by
    gcongr
    exact_mod_cast show _ ≤ 2 * 2 ^ S.n by have := few.lanes; omega
  have small : 4 * S.lanes.count * 2 ^ S.n ≤ 4 * (2 ^ S.n) ^ 4 :=
    calc _ ≤ 4 * 2 ^ S.n * 2 ^ S.n * (2 ^ S.n * 2 ^ S.n) :=
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few.lanes)).trans
            (Nat.le_mul_of_pos_right _ (Nat.mul_pos pos pos))
      _ = _ := by ring
  -- All sharings belong to the first phase, and no selected bundle does.
  have start (x : S.In × S.Ty) : S.start 0 x.1.1.1.pass + 2 < n := by
    have : (S.R - x.1.1.1.pass) * S.passWidth ≤ S.R * S.passWidth := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    have : 5 ≤ S.passWidth := Nat.le_add_left ..
    simp only [Whole.start, n, add_mul]
    omega
  have top : n ≤ S.top := (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  -- `E` lists the outputs of the first phase, and `L` those of the second, with the selected shares read from `E`.
  have main := indist_two_phases (s := s') (z := 3 * (2 ^ S.n) ^ 4) (S.rank f.c) n
    (E := fun k : μ.Keys => (fun e : {e // P e} => k.entry f 0 e, fun x => (k.shared x, k.products f x)))
    (L := fun x (k : μ.Keys) => (fun e : {e // ¬P e} => k.entry f (fun y => (x.2 y).2) e, fun _ : Unit => k.onLanes f))
    -- The early root bundles and the sharings.
    (fun k₀ => ((((owned_entries f hε P (x := 0) fun _ _ _ _ => ⟨zero_mem _, zero_mem _⟩).mono (by omega) root').fix
      (fun e => e.2) k₀).indist_pair ((shares.mono (by omega) root).fix start k₀)
        fun e x => disjoint_ownOf (i := .inl e.1) (j := .inr (.inl x)) nofun))
    -- The other root bundles, at the ideal shares, and the noise factors.
    (fun j => ((owned_entries f hε _ (fit fun x => (j.2 x).2)).mono (by omega) root').indist_pair
      ((owned_lanes f hε (by omega)).mono le_rfl count)
        fun e _ => disjoint_ownOf (i := .inl e.1) (j := .inr (.inr ())) nofun)
    -- The second phase reads no key of the first, and has a small circuit.
    (fun x k k' h => Prod.ext
      (funext fun e => entry_dep _ _ fun o ho => h o ((not_lt.1 e.2).trans
        (ho.elim (fun m => (rank_ownEntry f.c _ o m).ge) le_of_lt)))
      (funext fun _ => lanes_dep fun o ho => h o (ho.elim (fun m => (rank_ownLanes f.c o m).ge) le_of_lt)))
    fun k => ((hasCirc_entry f few k _).comp_proj (by fun_prop)).prodMk (IsProj.hasCirc (s := 0) (.const _))
  -- Sort the outputs of both phases into the selected shares and the parts, and the ideal coins likewise.
  have split := main.map_proj (f := fun w => (fun x => (w.1.2 x).2,
      Sum.elim (fun e => if h : P e then w.1.1 ⟨e, h⟩ else w.2.1 ⟨e, h⟩)
        (Sum.elim (fun x : (S.In × S.Ty) × Option (Fin 3) => (w.1.2 x.1).1 x.2) (w.2.2 ()))))
    (.prodMk (by fun_prop) (.sumElim (.pi fun e => by split_ifs <;> fun_prop) (by fun_prop)))
  let ideal : ((∀ e : {e // P e}, e.1.space) × ∀ x : S.In × S.Ty, (∀ l, (S.share x.1.1 x.2).space l) × Ξ x) ×
      (∀ e : {e // ¬P e}, e.1.space) × (Unit → ∀ i, S.lanes.space i) ≃ (∀ x, Ξ x) × ∀ a, S.partSpace a :=
    { toFun j := (fun x => (j.1.2 x).2, Sum.rec (fun e => if h : P e then j.1.1 ⟨e, h⟩ else j.2.1 ⟨e, h⟩)
        (Sum.rec (fun x => (j.1.2 x.1).1 x.2) (j.2.2 ())))
      invFun p := ((fun e => p.2 (.inl e), fun x => (fun l => p.2 (.inr (.inl (x, l))), p.1 x)),
        fun e => p.2 (.inl e), fun _ i => p.2 (.inr (.inr i)))
      left_inv j := Prod.ext (Prod.ext (funext fun e => dite_eq_left e.2) rfl)
        (Prod.ext (funext fun e => dite_eq_right e.2) rfl)
      right_inv p := Prod.ext rfl (funext (Sum.rec (fun e => by dsimp only; split_ifs <;> rfl)
        (Sum.rec (fun _ => rfl) fun _ => rfl))) }
  rw [← law_equiv ideal]
  convert split.mono le_rfl ?_ using 1
  -- The real sides agree, since the early root bundles ignore the shares.
  · refine law_congr fun k => Prod.ext rfl (funext (Sum.rec (fun e => ?_) fun _ => rfl))
    dsimp only [Sum.elim_inl]
    split_ifs with h
    exacts [congrArg (_ + ·) (msg_eq_of_rank_lt_top _ _ (h.trans_le top)), rfl]
  -- So do the ideal sides.
  · refine law_congr fun j => Prod.ext rfl (funext (Sum.rec (fun e => ?_) (Sum.rec (fun _ => rfl) fun _ => rfl)))
    dsimp only [Sum.elim_inl, ideal, Equiv.coe_fn_mk]
    split_ifs with h
    exacts [congrArg Subtype.val (dite_eq_left h), congrArg Subtype.val (dite_eq_right h)]
  -- There are at most 2Z bundles.
  · have blocks : Fintype.card {e // P e} + Fintype.card (S.In × S.Ty) + (Fintype.card {e // ¬P e} + 1) ≤
        2 * 2 ^ S.n := by
      have := few.part
      have := Fintype.card_subtype_le P
      simp only [Fintype.card_sum (α := S.Entry), Fintype.card_sum (α := _ × Option (Fin 3)),
        Fintype.card_prod (S.In × S.Ty), Fintype.card_option, Fintype.card_fin, Fintype.card_subtype_compl] at *
      omega
    rw [← add_mul, Fintype.card_unit]
    calc _ ≤ (2 * 2 ^ S.n) * (2 * 2 ^ S.n * ε) := by gcongr; exact_mod_cast blocks
      _ = _ := by ring

end Maps.Keys

/-- **Hiding,** a form of Theorem 27.8. For active open data and uniform dummy pads, the revealed tables look
independent and uniform in their spaces, even to an observer who knows the hidden bits. The proof changes the coins,
fixes the new ones, replaces the parts and adds them up. -/
theorem Maps.hides {S : Whole} {s s' : ℕ} {ε : ℝ} (μ : Maps S s ε) (hε : 0 ≤ ε) (few : S.Few (2 ^ S.n))
    (four : 4 ≤ 2 ^ S.n) {y : S.Open} {c : S.Vec} (h : S.Active c y) (size : s' + 2 ^ (8 * S.n) ≤ s) :
    (law fun p : μ.Coins × ∀ q : S.Tri, Bl (S.leafWin q.1.1) => μ.shown p.1 (y.1, y.2.1, S.idle c y.2.2 p.2) c)
      ≈[s', 2 ^ (3 * S.n) * ε] unifIn S.space := by
  -- The hybrids and the final sums take at most Z⁸ gates.
  have cost : 2 * Fintype.card S.Part * 2 ^ S.n + 4 * (2 ^ S.n) ^ 4 ≤ 2 ^ (8 * S.n) :=
    calc _ ≤ 2 * 2 ^ S.n * 2 ^ S.n * (2 ^ S.n) ^ 2 + 4 * (2 ^ S.n) ^ 4 :=
          Nat.add_le_add_right ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few.part)).trans
            (Nat.le_mul_of_pos_right _ (by positivity))) _
      _ = 6 * (2 ^ S.n) ^ 4 := by ring
      _ ≤ (2 ^ S.n) ^ 4 * (2 ^ S.n) ^ 4 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left four 4))
      _ = _ := by ring
  -- Change the coins, and fix the new ones.
  rw [μ.law_shown h, law_prod, ← Law.bind_const (unif (S.Halves × S.Idle)) (unifIn S.space)]
  refine .bind _ fun p => ?_
  -- The parts look uniform.
  obtain ⟨Ξ, _, _, U, parts⟩ := Keys.part_hides (μ := μ) ⟨c, y, h, p.1, p.2⟩ hε few
    (s' := s' + 2 * Fintype.card S.Part * 2 ^ S.n) (by omega)
  -- Sums of independent uniform parts are uniform in the sums of their spaces.
  have sums := indist_unifIn_sums (fun a => some (S.partTarget a)) (S := S.space)
    (by simpa only [Option.some.injEq] using Whole.space_eq) parts (part := fun _ _ => 0) (.const _)
    (fun _ _ => zero_mem _) le_rfl
  simp only [add_zero, Option.some.injEq, ← Keys.shown_eq] at sums
  refine sums.mono le_rfl (mul_le_mul_of_nonneg_right ?_ hε)
  calc _ ≤ (2 : ℝ) ^ S.n * (2 ^ S.n) ^ 2 := by gcongr; exact_mod_cast four
    _ = _ := by ring

end Pke.IndependentFactors.Shift
