import MappingClasses.Closed.Singular.Thurston.Limits
import MappingClasses.Closed.Singular.Tiling

/-!
# A lift commutes with the deck transformations that share a fixed point with it

One usually sees this from the fact that the stabilizer of a point at infinity in a surface group is cyclic. We derive
it from the tiling. Each non-trivial member of the stabilizer has one more fixed point, and moves everything from one of
the two towards the other. We call it *stronger* than another if it moves points further. If two members did not
commute, or if conjugation by a lift changed the strength of one, then there would be infinitely many strictly nested
leaves in a bounded region. The existence of medians rules that out.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {β : Type*} [order : LinearOrder β] [CompactCircle β] {G : Subgroup (Perm β)} {Tile : β → β → β → Prop} {K : ℕ}
  {γ δ ψ : Perm β} {a b q w z : β}

/-- The circle has been opened at `a`, which is not a corner of the tiling. -/
structure OpenedAt (G : Subgroup (Perm β)) (Tile : β → β → β → Prop) (K : ℕ) (a : β) : Prop where
  tiling : IsTiling G Tile K
  least : ∀ x, ¬ x < a
  not_corner : ¬ Corner Tile a

/-- `γ` moves all points away from `b` and towards `a`, which stands for both ends of the line. -/
structure Pulls (G : Subgroup (Perm β)) (a b : β) (γ : Perm β) : Prop where
  mem : γ ∈ G
  mono : StrictMono γ
  lt : a < b
  fixes : γ a = a
  fixes' : γ b = b
  down : ∀ z, a < z → z < b → γ z < z
  up : ∀ z, b < z → z < γ z

omit [CompactCircle β] in
theorem Pulls.conj (h : Pulls G a b γ) (hψ : StrictMono ψ) (fixes : ψ a = a) (mem : ψ * γ * ψ⁻¹ ∈ G) :
    Pulls G a (ψ b) (ψ * γ * ψ⁻¹) := by
  refine ⟨mem, (hψ.comp h.mono).comp (strictMono_inv hψ), fixes ▸ hψ h.lt, ?_, by simp [h.fixes'],
    ψ.surjective.forall.2 fun z h₁ h₂ => ?_, ψ.surjective.forall.2 fun z h₁ => ?_⟩
  · rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 fixes.symm, Perm.mul_apply, h.fixes, fixes]
  · simpa using hψ (h.down z (hψ.lt_iff_lt.1 (fixes.symm ▸ h₁)) (hψ.lt_iff_lt.1 h₂))
  · simpa using hψ (h.up z (hψ.lt_iff_lt.1 h₁))

omit [CompactCircle β] in
theorem Pulls.eq (h : Pulls G a b γ) (lt : a < z) (fixed : γ z = z) : z = b :=
  le_antisymm (le_of_not_gt fun gt => (h.up z gt).ne' fixed) (le_of_not_gt fun lt' => (h.down z lt lt').ne fixed)

namespace OpenedAt

variable (o : OpenedAt G Tile K a)
include o

omit [CompactCircle β] in
theorem mono (hγ : γ ∈ G) (fixes : γ a = a) : StrictMono γ :=
  strictMono_of_fixes o.least (o.tiling.preservesOrder γ hγ) fixes

/-- There are small leaves around `a`. -/
theorem exists_leaf {b' : β} (hb : a < b) (hb' : a < b') :
    ∃ q w, Leaf Tile q w ∧ a < w ∧ (w < b ∧ b < q) ∧ w < b' ∧ b' < q := by
  wlog le : b ≤ b' generalizing b b'
  · exact (this hb' hb (le_of_not_ge le)).imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1, h.2.2.symm⟩
  obtain ⟨c, hc⟩ := CompactCircle.dense hb'.ne'
  have lt : b' < c := by by_picture [hb', hc, o.least c]
  obtain ⟨q, w, _, h⟩ := o.tiling.exists_median (show Ccw c a b from .inr (.inl ⟨hb, le.trans_lt lt⟩))
  have ne : w ≠ a := fun e => o.not_corner (e ▸ ⟨_, _, o.tiling.rotate h.tile⟩)
  exact ⟨q, w, ⟨_, .inl h.tile⟩, by by_picture [hb, le, lt, h.fst, o.least q, h.snd, ne]⟩

/-- Strictly nested leaves around `a` close in on it, so their ends `w n` cannot all stay beyond `z`. -/
theorem not_nested {q w : ℕ → β} (leaf : ∀ n, Leaf Tile (q n) (w n)) (start : w 0 < q 0)
    (nested : ∀ n, w (n + 1) < w n ∧ q n < q (n + 1)) (az : a < z) (bounded : ∀ n, z < w n) : False := by
  have rises : StrictMono q := strictMono_nat_of_lt_succ fun n => (nested n).2
  have falls : StrictAnti w := strictAnti_nat_of_succ_lt fun n => (nested n).1
  obtain ⟨F, le, _, x, hx⟩ := exists_converges atTop q
  have low (n : ℕ) : w n < q 0 := (falls.antitone n.zero_le).trans_lt start
  have zq := (bounded 0).trans start
  have limit (n : ℕ) : x = a ∨ q n < x := by
    have aq := (az.trans zq).trans (rises n.succ_pos)
    have : ¬ Ccw a x (q (n + 1)) := converges_const.not_ccw hx converges_const <| Eventually.frequently <| le <|
      (eventually_ge_atTop (n + 1)).mono fun k hk => by by_picture [aq, rises.monotone hk]
    by_picture [o.least x, (nested n).2, this]
  obtain ⟨A, B, _, h⟩ := o.tiling.exists_median (show Ccw (q 0) x z by by_picture [az, zq, limit 0])
  obtain ⟨n, hn⟩ := (hx A z (by by_picture [az, zq, limit 0, h.fst])).exists
  by_picture [az, bounded n, low n, rises.monotone n.zero_le, limit n, h.fst, hn, h.snd,
    o.tiling.unlinked (leaf n) (c := A) (d := B) ⟨_, .inl h.tile⟩]

/-- A non-trivial deck transformation that fixes `a` is hyperbolic, because a small leaf does not cross its image. -/
theorem exists_pulls (hγ : γ ∈ G) (fixes : γ a = a) (ne : γ ≠ 1) : ∃ b, Pulls G a b γ ∨ Pulls G a b γ⁻¹ := by
  obtain ⟨b, ab, only⟩ : ∃ b, a < b ∧ ∀ z, a < z → γ z = z → z = b := by
    by_cases some : ∃ b, a < b ∧ γ b = b
    · obtain ⟨b, ab, fb⟩ := some
      exact ⟨b, ab, fun z az fz => le_antisymm
        (le_of_not_gt fun lt => ne (o.tiling.eq_one_of_fixes hγ (.inl ⟨ab, lt⟩) fixes fb fz))
        (le_of_not_gt fun lt => ne (o.tiling.eq_one_of_fixes hγ (.inl ⟨az, lt⟩) fixes fz fb))⟩
    · exact (exists_ne a).imp fun b ne => ⟨(not_lt.1 (o.least b)).lt_of_ne' ne, fun z az fz => (some ⟨z, az, fz⟩).elim⟩
  have mono := o.mono hγ fixes
  obtain ⟨b', rfl⟩ := γ.surjective b
  obtain ⟨q, w, leaf, aw, ⟨wb, bq⟩, wb', bq'⟩ := o.exists_leaf ab (mono.lt_iff_lt.1 (fixes.symm ▸ ab))
  have pulls {δ : Perm β} (hδ : δ ∈ G) (fixes : δ a = a) (only : ∀ z, a < z → δ z = z → z = γ b') (down : δ w < w)
      (up : q < δ q) : Pulls G a (γ b') δ := by
    have same {x y : β} (ax : a < x) (le : x ≤ y) (out : δ (γ b') = γ b' → y < γ b' ∨ γ b' < x) : δ x < x ↔ δ y < y :=
      descends_iff o.least (o.mono hδ fixes) fixes le fun z xz zy fz => by
        obtain rfl := only z (ax.trans_le xz) fz
        exact (out fz).elim zy.not_gt xz.not_gt
    refine ⟨hδ, o.mono hδ fixes, ab, fixes,
      by_contra fun h => up.not_gt ((same aw (wb.trans bq).le (absurd · h)).1 down), fun z az zb => ?_, fun z bz => ?_⟩
    · exact (le_total z w).elim (fun le => (same az le fun _ => .inl wb).2 down)
        fun le => (same aw le fun _ => .inl zb).1 down
    · refine lt_of_le_of_ne (le_of_not_gt fun lt => up.not_gt ?_) fun e => bz.ne' (only z (ab.trans bz) e.symm)
      exact (le_total z q).elim (fun le => (same (ab.trans bz) le fun _ => .inr bz).1 lt)
        fun le => (same (ab.trans bq) le fun _ => .inr bq).2 lt
  obtain h | h : γ w < w ∧ q < γ q ∨ w < γ w ∧ γ q < q := by
    by_picture [wb, bq, mono wb', mono bq', mt (only w aw) wb.ne, mt (only q (ab.trans bq)) bq.ne',
      o.tiling.unlinked leaf (o.tiling.map_leaf hγ leaf)]
  · exact ⟨_, .inl (pulls hγ fixes only h.1 h.2)⟩
  · exact ⟨_, .inr (pulls (G.inv_mem hγ) (Perm.inv_eq_iff_eq.2 fixes.symm)
      (fun z az fz => only z az (Perm.inv_eq_iff_eq.1 fz).symm) (inv_descends mono h.1) (inv_ascends mono h.2))⟩

/-- Near `a`, some power of `γ` is stronger than `δ`. -/
theorem exists_stronger (h : Pulls G a b γ) (hδ : δ ∈ G) (fixes : δ a = a) (aw : a < w) (wb : w < b) (bq : b < q) :
    ∃ i : ℕ, ∀ z, a < z → z ≤ w → (γ ^ i) z < δ z := by
  have aδ : a < min w (δ w) := lt_min aw (fixes ▸ o.mono hδ fixes aw)
  obtain ⟨i, low, high⟩ := ((eventually_lt h.mono (h.down _ aδ ((min_le_left ..).trans_lt wb))
    (mem_basin_of_not_fixed o.least h.mono h.fixes (min_le_left w (δ w)) fun z h₁ h₂ =>
      (h.down z (aδ.trans_le h₁) (h₂.trans_lt wb)).ne) mem_basin_self).and
    (eventually_gt h.mono (h.up q bq) mem_basin_self (mem_basin_of_not_fixed o.least h.mono h.fixes
      (le_max_left q (δ q)) fun z h₁ _ => (h.up z (bq.trans_le h₁)).ne'))).exists
  have mono := o.mono hδ fixes
  have down : (δ⁻¹ * γ ^ i) w < w := mono.lt_iff_lt.1 (by simpa using low.trans_le (min_le_right ..))
  have up : q < (δ⁻¹ * γ ^ i) q := mono.lt_iff_lt.1 (by simpa using (le_max_right ..).trans_lt high)
  obtain ⟨c, p | p⟩ := o.exists_pulls (G.mul_mem (G.inv_mem hδ) (G.pow_mem h.mem i))
    (by rw [Perm.mul_apply, Perm.pow_apply_eq_self_of_apply_eq_self h.fixes, Perm.inv_eq_iff_eq, fixes])
    fun e => down.ne (by rw [e]; rfl)
  · have wc : w < c := lt_of_le_of_ne (le_of_not_gt fun gt => (p.up w gt).not_gt down) fun e => down.ne (e ▸ p.fixes')
    exact ⟨i, fun z az zw => by simpa using mono (p.down z az (zw.trans_lt wc))⟩
  · have mono : StrictMono (δ⁻¹ * γ ^ i) := inv_inv (δ⁻¹ * γ ^ i) ▸ strictMono_inv p.mono
    obtain wc | cw := lt_or_ge w c
    · exact ((p.down w aw wc).not_gt (inv_ascends mono down)).elim
    · exact ((p.up q (cw.trans_lt (wb.trans bq))).not_gt (inv_descends mono up)).elim

/-- The conjugates of `δ` by the powers of `γ` have bounded strength, so they cannot grow ever stronger. -/
theorem not_pulls_commutator {c : β} (h : Pulls G a b γ) (hδ : δ ∈ G) (fixes : δ a = a) :
    ¬ Pulls G a c (δ⁻¹ * γ⁻¹ * δ * γ) := fun p => by
  obtain ⟨q, w, leaf, aw, ⟨wb, bq⟩, wc, cq⟩ := o.exists_leaf h.lt p.lt
  obtain ⟨i, stronger⟩ := o.exists_stronger h hδ fixes aw wb bq
  have orbit (n : ℕ) : a < (γ ^ n) w ∧ (γ ^ n) w ≤ w ∧ q ≤ (γ ^ n) q := by
    induction n with
    | zero => exact ⟨aw, le_rfl, le_rfl⟩
    | succ n ih =>
      rw [pow_succ']
      exact ⟨h.fixes.symm.trans_lt (h.mono ih.1), (h.mono.monotone ih.2.1).trans (h.down w aw wb).le,
        (h.up q bq).le.trans (h.mono.monotone ih.2.2)⟩
  have back (n : ℕ) := strictMono_inv (strictMono_pow h.mono n)
  have step (n : ℕ) : (γ ^ (n + 1))⁻¹ * δ * γ ^ (n + 1) = (γ ^ n)⁻¹ * δ * ((δ⁻¹ * γ⁻¹ * δ * γ) * γ ^ n) := by
    simp [pow_succ', mul_assoc]
  refine o.not_nested (q := fun n => ((γ ^ n)⁻¹ * δ * γ ^ n) q) (w := fun n => ((γ ^ n)⁻¹ * δ * γ ^ n) w)
    (fun n => o.tiling.map_leaf (G.mul_mem (G.mul_mem (G.inv_mem (G.pow_mem h.mem n)) hδ) (G.pow_mem h.mem n)) leaf)
    (o.mono hδ fixes (wb.trans bq)) (fun n => ?_) (orbit i).1 fun n => ?_
  · simp only [step]
    exact ⟨back n (o.mono hδ fixes (p.down _ (orbit n).1 ((orbit n).2.1.trans_lt wc))),
      back n (o.mono hδ fixes (p.up _ (cq.trans_le (orbit n).2.2)))⟩
  · have := back n (stronger _ (orbit n).1 (orbit n).2.1)
    rw [← Perm.mul_apply (γ ^ i), pow_mul_comm] at this
    simpa using this

/-- The stabilizer of `a` is abelian. -/
theorem commute (h : Pulls G a b γ) (hδ : δ ∈ G) (fixes : δ a = a) : Commute γ δ := by
  rw [commute_iff_eq, ← inv_mul_eq_one, mul_inv_rev, ← mul_assoc]
  by_contra ne
  have fixes' : δ⁻¹ a = a := Perm.inv_eq_iff_eq.2 fixes.symm
  obtain ⟨c, p | p⟩ := o.exists_pulls (G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem hδ) (G.inv_mem h.mem)) hδ) h.mem)
    (by simp only [Perm.mul_apply, h.fixes, fixes, fixes', Perm.inv_eq_iff_eq.2 h.fixes.symm]) ne
  · exact o.not_pulls_commutator h hδ fixes p
  · exact o.not_pulls_commutator h (G.inv_mem hδ) fixes' (c := δ c)
      (by simpa [mul_assoc] using p.conj (o.mono hδ fixes) fixes (G.mul_mem (G.mul_mem hδ p.mem) (G.inv_mem hδ)))

/-- The conjugates of `γ` by the powers of a lift cannot grow ever weaker. -/
theorem not_pulls_quotient (h : Pulls G a b γ) (hψ : StrictMono ψ) (fa : ψ a = a) (fb : ψ b = b)
    (normal : ∀ γ ∈ G, ∀ n : ℕ, ψ ^ n * γ * (ψ ^ n)⁻¹ ∈ G) : ¬ Pulls G a b (γ * (ψ * γ⁻¹ * ψ⁻¹)) := fun p => by
  obtain ⟨q, w, leaf, aw, ⟨wb, bq⟩, -⟩ := o.exists_leaf h.lt h.lt
  have conj {δ : Perm β} (h : Pulls G a b δ) (n : ℕ) : Pulls G a b (ψ ^ n * δ * (ψ ^ n)⁻¹) := by
    simpa only [Perm.pow_apply_eq_self_of_apply_eq_self fb] using
      h.conj (strictMono_pow hψ n) (Perm.pow_apply_eq_self_of_apply_eq_self fa n) (normal δ h.mem n)
  have step (n : ℕ) : (ψ ^ (n + 1) * γ * (ψ ^ (n + 1))⁻¹)⁻¹ =
      (ψ ^ n * γ * (ψ ^ n)⁻¹)⁻¹ * (ψ ^ n * (γ * (ψ * γ⁻¹ * ψ⁻¹)) * (ψ ^ n)⁻¹) := by simp [pow_succ, mul_assoc]
  have back (n : ℕ) := strictMono_inv (conj h n).mono
  refine o.not_nested (q := fun n => (ψ ^ n * γ * (ψ ^ n)⁻¹)⁻¹ q) (w := fun n => (ψ ^ n * γ * (ψ ^ n)⁻¹)⁻¹ w)
    (fun n => o.tiling.map_leaf (G.inv_mem (conj h n).mem) leaf) (back 0 (wb.trans bq)) (fun n => ?_) aw
    fun n => inv_ascends (conj h n).mono ((conj h n).down w aw wb)
  simp only [step]
  exact ⟨back n ((conj p n).down w aw wb), back n ((conj p n).up q bq)⟩

/-- A lift that fixes one end of an axis fixes the other, and keeps the strength of the translation. -/
theorem commute_of_pulls (h : Pulls G a b γ) (hψ : StrictMono ψ) (fa : ψ a = a)
    (normal : ∀ γ ∈ G, ∀ n : ℤ, ψ ^ n * γ * (ψ ^ n)⁻¹ ∈ G) : Commute ψ γ := by
  have h' := h.conj hψ fa (by simpa using normal γ h.mem 1)
  have fb : ψ b = b := h.eq h'.lt <| h'.eq (h.fixes.symm.trans_lt (h.mono h'.lt)) <| by
    rw [← Perm.mul_apply _ γ, ← (o.commute h h'.mem h'.fixes).eq, Perm.mul_apply γ, h'.fixes']
  rw [fb] at h'
  by_contra ne
  have fixes {z : β} (hγ : γ z = z) (hψ : ψ z = z) : (γ * (ψ * γ⁻¹ * ψ⁻¹)) z = z := by
    simp only [Perm.mul_apply, Perm.inv_eq_iff_eq.2 hγ.symm, Perm.inv_eq_iff_eq.2 hψ.symm, hγ, hψ]
  obtain ⟨c, p | p⟩ := o.exists_pulls (G.mul_mem h.mem (by simpa using normal _ (G.inv_mem h.mem) 1)) (fixes h.fixes fa)
    fun e => ne (mul_inv_eq_iff_eq_mul.1 (by simpa [mul_assoc] using (eq_inv_of_mul_eq_one_left e).symm))
  · obtain rfl := p.eq h.lt (fixes h.fixes' fb)
    exact o.not_pulls_quotient h hψ fa fb (fun γ hγ n => by simpa using normal γ hγ n) p
  · obtain rfl := p.eq h.lt (Perm.inv_eq_iff_eq.2 (fixes h.fixes' fb).symm)
    exact o.not_pulls_quotient h' (strictMono_inv hψ) (Perm.inv_eq_iff_eq.2 fa.symm) (Perm.inv_eq_iff_eq.2 fb.symm)
      (fun γ hγ n => by simpa using normal γ hγ (-n)) (by simpa [mul_assoc] using p)

end OpenedAt

/-- **A lift and a deck transformation commute if they have a common fixed point** that is not a corner. -/
theorem IsTiling.commute_of_fixes (t : IsTiling G Tile K) (hψ : PreservesOrder ψ)
    (normal : ∀ γ ∈ G, ∀ n : ℤ, ψ ^ n * γ * (ψ ^ n)⁻¹ ∈ G) (hγ : γ ∈ G) (not_corner : ¬ Corner Tile a) (fψ : ψ a = a)
    (fγ : γ a = a) : Commute ψ γ := by
  obtain rfl | ne := eq_or_ne γ 1
  · exact .one_right ψ
  have compact := @CompactCircle.reopen β order _
  have tiling := @t.reopen
  obtain ⟨o, same, least⟩ := exists_linearOrder_at a
  have := compact same
  simp only [PreservesOrder, ← same] at hψ
  have opened : OpenedAt G Tile K a := ⟨tiling same, least, not_corner⟩
  obtain ⟨b, h | h⟩ := opened.exists_pulls hγ fγ ne
  · exact opened.commute_of_pulls h (strictMono_of_fixes least hψ fψ) fψ normal
  · simpa using (opened.commute_of_pulls h (strictMono_of_fixes least hψ fψ) fψ normal).inv_right

end MappingClasses.Singular
