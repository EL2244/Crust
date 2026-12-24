import ThreeXors.IndependentFactors.Shifts.Hybrids.EntriesAndParts
import ThreeXors.IndependentFactors.Shifts.Hybrids.KeysReadByData
import ThreeXors.IndependentFactors.Shifts.Hybrids.RanksInPolynomials
import ThreeXors.IndependentFactors.Shifts.Hybrids.WireValuesFromKeys
import ThreeXors.IndependentFactors.Shifts.Reduction.WindowsOfPlantedTables
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.NormalFormIdentity
import ThreeXors.IndependentFactors.Shifts.Windows.WindowsOfPostedFactors

/-! # The messages of the root bundles

This is Lemma 27.12. For a fixed family `x` in place of the selected shares, the message of a root bundle depends only
on keys of larger rank (`msg_congr`), and it lies in the space of the bundle if `x` is valid (`msg_mem`). For fixed keys
it is affine in `x` (`msg_affine`), and it ignores `x` unless the bundle ranks above all levels. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial Whole

variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε}

namespace Maps.Keys

variable {k k' : μ.Keys} {f : S.Fixed}

/-- `ev_congr` for a polynomial whose vertices rank even higher. -/
private theorem ev_congr_le {n n' : ℕ} (h : Agree f.c n k k') (le : n ≤ n') {p : S.P}
    (hp : p ∈ supported S.Tb {ν : S.F.Node | n' ≤ S.rootRank f.c ν.1.1}) : S.ev k.roots p = S.ev k'.roots p :=
  ev_congr (h.mono le) hp

/-- Families that agree from the rank of a sharing on give it the same keys. -/
private theorem shares_congr {u : S.In} (h : Agree f.c (S.start 0 u.1.1.pass + 2) k k') (ty) :
    k.shares u ty = k'.shares u ty := h (.inr (.inl (u, ty))) le_rfl

/-- At the inputs, what a batch posts under its planted roots depends only on keys above the start of its pass. -/
private theorem inOut_congr {u : S.In} (h : Agree f.c (S.start 0 u.1.1.pass + 1) k k') (ty e a y) :
    S.ev k.roots (Engine.inOut (μ.snd k.shares) u ty e a y) =
      S.ev k'.roots (Engine.inOut (μ.snd k'.shares) u ty e a y) := by
  have snd : μ.snd k.shares u = μ.snd k'.shares u := by
    funext ty o
    rw [Print.snd, Print.snd, shares_congr (h.mono (Nat.le_succ _))]
  rw [show Engine.inOut (μ.snd k.shares) u ty e a y = Engine.inOut (μ.snd k'.shares) u ty e a y by
    simp only [Engine.inOut, snd]]
  refine ev_congr h (inOut_mem_rank f.c _ u ty e a y fun x _ => ?_)
  have := start_zero_le_top (S := S) u.1.1.pass
  simp only [Engine.cpNode, Engine.cp, rootRank, Engine.level_eq_zero u]
  split_ifs <;> omega

/-- The same holds on every track. Away from the inputs, the posted tables are the factors of the normal form. -/
private theorem out_congr {u : S.Us} (h : Agree f.c (S.start u.1.level u.1.pass + 1) k k') (ty e a y) :
    S.ev k.roots (μ.out k.shares u ty e a y) = S.ev k'.roots (μ.out k'.shares u ty e a y) := by
  unfold Print.out
  split_ifs with inp
  · exact inOut_congr (u := ⟨u, inp⟩) (by rwa [← Engine.level_eq_zero ⟨u, inp⟩]) ..
  · cases a
    exacts [ev_congr_le h (by omega) (left_mem_rank f.c u y ty), ev_congr_le h (by omega) (right_mem_rank f.c u y ty)]
  · rw [map_zero, map_zero]

/-- A planted table reads only selected trees and a planted root of its own level. So it depends only on keys above the
level to which its induced terms go. -/
private theorem hat_congr (x : S.Pl)
    (h : Agree f.c (((below x.1.1.chain x.1.1.level x.1.1.pass).2 + 1) * S.levelWidth) k k') :
    k.hat f x = k'.hat f x := by
  -- Induced terms go to a level of the circuit and, except from the inputs, to a lower one.
  have le : (below x.1.1.chain x.1.1.level x.1.1.pass).2 ≤ S.L₀ ∧
      (x.1.1.chain ≠ .inp → (below x.1.1.chain x.1.1.level x.1.1.pass).2 + 1 ≤ x.1.1.level) := by
    have stage := x.1.2.stage
    revert stage
    cases x.1.1.chain <;> simp only [below, IsStage, Setting.L₀] <;> grind
  -- The wire reads only selected trees.
  have wire : x.wire.elim 1 (k.wval f 0) = x.wire.elim 1 (k'.wval f 0) := by
    cases e : x.wire with
    | none => rfl
    | some g => exact wval_congr (h.mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ le.1))) 0 ⟨g, x.isWire e⟩
  -- The other factor is 1 at the inputs, and the expansion of a planted root elsewhere.
  have factor : S.ev k.roots x.factor = S.ev k'.roots x.factor := by
    obtain ⟨u, ty, y, a, K⟩ := x
    simp only [Engine.Pl.factor]
    split_ifs with inp
    · rw [map_one, map_one]
    · refine ev_congr h (ex_mem_rank f.c ?_ _)
      exact ((Nat.mul_le_mul_right _ (le.2 inp)).trans (Nat.le_add_right ..)).trans_eq
        (ite_eq_right fun e => inp e.1).symm
  rw [hat, hat, wire, factor]

/-- Lemma 27.12: for fixed shares `x`, the message of a root bundle depends only on keys of larger rank. The proof goes
through the rows of Table 3. -/
theorem msg_congr (x : S.Shares) (e : S.Entry) (h : Agree f.c (e.rank f.c + 1) k k') : k.msg f x e = k'.msg f x e := by
  cases e with
  | ren u j o =>
    -- A post of a renaming reads only the vertices at shorter strings.
    refine ev_congr h (supported_mono (fun _ hν => Nat.le_trans ?_ (line_subset_rank f.c u j _ _ hν))
      ((S.ren u j).msg_mem_supported o))
    have := m_add_le_passWidth (S := S) u.2.pass
    have := o.2.1.child.2
    have : o.2.1.child.1.length = o.2.1.parent.1.length + 1 := rfl
    simp only [Entry.rank]
    omega
  | nrm u o =>
    -- The message is a datum, which ranks above the pass, times a polynomial in the vertices of the renamings.
    have le := m_add_le_passWidth (S := S) u.2.pass
    have split (A) : (S.norm u).msg A o = A o.1 * (S.norm u).msg 1 o := by
      simp [Forest.Norm.msg, show (S.norm u).used o.1 from trivial]
    have datum := (dat_congr (.inl ⟨o.1.1, o.1.2.1⟩) (h.mono (by
      rw [show S.entUse (.inl ⟨o.1.1, o.1.2.1⟩) = u.1 from o.1.2.2, ← start_add_passWidth _ u.2.pass]
      simp only [Entry.rank]
      omega))).2
    simp only [msg]
    rw [split, split (S.dataOf _ u), map_mul, map_mul]
    refine congrArg₂ _ datum (ev_congr h (supported_mono ?_
      (Forest.Norm.msg_mem_supported (S := ∅) fun _ => one_mem _)))
    exact Set.union_subset (Set.empty_subset _) (Set.iUnion₂_subset (line_subset_above_normal_form f.c u))
  | cp u ty o =>
    -- A selected share is read from `x`. Any other is computed from the keys of its sharing.
    simp only [msg, Entry.rank] at h ⊢
    split_ifs at h ⊢
    · rfl
    · rw [Print.fst, Print.fst, shares_congr h]
      exact ev_congr h (put_mem_rank f.c u ty _ _)
  | key u ty e a y =>
    -- Apart from `x`, a selected tree hides only the roots over the selected shares, which have the next rank.
    simp only [msg, Entry.rank] at h ⊢
    split_ifs at h ⊢ with live
    · refine ev_congr h (inOut_mem_rank f.c _ ⟨u, live.1⟩ ty e a y fun x hx => ?_)
      have side : S.toEngine.side _ x.2.1 = _ := ((mem_filter_univ x).1 hx).trans live.2
      exact (ite_eq_left side).ge
    · exact out_congr h ..
  -- A frame ranks above its copies.
  | copy g g' => exact ev_congr h (sum_mem fun _ _ => sym_mem_rank f.c le_rfl)
  | cell l V =>
    -- Only a main cofactor has a message, the sum of the tables planted in it.
    cases V with
    | L =>
      refine sum_congr rfl fun x hx => hat_congr x (h.mono ?_)
      have plane : l.1.1 = S.plane x.1.1 x.2.1 := (congrArg Prod.fst (mem_filter.1 hx).2).symm
      simp only [Entry.rank, plane, Ledger.plane, levelWidth, Nat.succ_mul]
      omega
    | _ => rfl
  | _ => rfl

/-- A sum of monomials with given windows has its value in any space that contains the tables blind to those windows. -/
private theorem ev_mem {p : S.P} {q : Triples S.X S.Cl} (hp : p ∈ S.F.symbols.span q) {V : Keys.Sub S.X}
    (h : ∀ F G t, q F G t → Bl F ≤ V) : S.ev k.roots p ∈ V :=
  Symbols.eval_mem_of_mem_span (S.F.valid_value _) hp h

/-- The first factor of a share lies in the sum of the spaces of its pieces. -/
private theorem ev_fst_mem (u : S.In) (ty o) :
    S.ev k.roots (μ.fst k.shares u ty o) ∈ ⨆ c, Bl ((S.share u.1 ty).fstF o.1 o.2 c) :=
  Symbols.eval_mem_iSup (S.F.valid_value _) ((μ.maps u ty).fst_mem (Engine.share_stands u ty o.1) _ o.2)

/-- Lemma 27.12: for valid shares `x`, the message of a root bundle lies in the space of the bundle, where its roots can
hide it. -/
theorem msg_mem {x : S.Shares} (hx : S.Fit x) (e : S.Entry) : k.msg f x e ∈ e.space := by
  -- In each case the message is a sum of tables, each blind to the window of one root of the bundle.
  have le (e : S.Entry) (h) : Bl (S.rootWin (e.raw h)) ≤ e.space := le_iSup (fun h => Bl (S.rootWin (e.raw h))) h
  cases e with
  | ren u j o => exact ev_mem ((S.ren u j).msg_mem o) fun _ _ _ ⟨h, e⟩ => e ▸ le (.ren u j o) h
  | nrm u o =>
    -- This needs the datum of each unknown term to lie in its space.
    have data (d : S.Dbt u) : S.dataOf (k.dat f) u d ∈ S.F.symbols.Mon ((S.norm u).sets.Y d ∪ (S.norm u).sets.B d)
        (S.muSet d.1.1) {d.1.1.use.kind.TM} := (μ.datum_mem _ _ _ _ _ (.inl ⟨d.1, d.2.1⟩)).2
    exact ev_mem (Forest.Norm.msg_mem data o) fun _ _ _ ⟨h, e⟩ => e ▸ le (.nrm u o) h
  | cp u ty o =>
    simp only [msg]
    split_ifs
    exacts [(hx u ty o.1 o.2).1, ev_fst_mem u ty o]
  | key u ty e a y he =>
    -- The posted factors lie on the windows of the key cores, whether the shares are the true ones or those of `x`.
    have win {W} (h : S.KeyWin u.1 ty a y.1 W) : Bl W ≤ (Entry.key u ty e a y he).space :=
      let ⟨K, hK, eq⟩ := h
      eq ▸ le (.key u ty e a y he) ⟨K, hK⟩
    simp only [msg]
    split_ifs with live <;> cases a
    · exact ev_mem (Engine.inOut_left_mem_keyWin (fun u ty o => (hx u ty o.1 o.2).2) ⟨u, live.1⟩ ty e y)
        fun _ _ _ h => win h.1
    · exact ev_mem (Engine.inOut_right_mem_keyWin _ ⟨u, live.1⟩ ty e y) fun _ _ _ h => win h.1
    · exact ev_mem (μ.posted_left_mem _ u ty e y) fun _ _ _ h => win h.1
    · exact ev_mem (μ.posted_right_mem _ u ty e y) fun _ _ _ h => win h.1
  | copy h g =>
    simp only [msg, map_sum]
    exact sum_mem fun o _ => le (.copy h g) o (Bl.mono (S.ev_sym_mem _ (.real g o.1, [])) subset_union_left)
  | cell l V =>
    -- A planted table is blind to the window of its cofactor index.
    cases V with
    | L =>
      refine sum_mem fun x hx => le (.cell l .L) ⟨.leg x.leg, x.isLeg, (mem_filter.1 hx).2⟩ ?_
      exact x.hat_mem _ fun _ => k.wval_mem f fun _ _ _ => zero_mem _
    | _ => exact zero_mem _
  | _ => exact zero_mem _

/-- Only the selected bundles read the shares `x`, and they rank above all levels. -/
theorem msg_eq_of_rank_lt_top (x x' : S.Shares) {e : S.Entry} (h : e.rank f.c < S.top) :
    k.msg f x e = k.msg f x' e := by
  cases e with
  | cp u ty o =>
    simp only [msg, Entry.rank] at h ⊢
    split_ifs at h ⊢
    exacts [absurd h (by omega), rfl]
  | key u ty e a y =>
    simp only [msg, Entry.rank] at h ⊢
    split_ifs at h ⊢
    exacts [absurd h (by omega), rfl]
  | cell l V => cases V <;> rfl
  | _ => rfl

/-- Lemma 27.12: for fixed keys, a message is an affine function of the shares. This is what gives it a small
circuit. -/
theorem msg_affine (e : S.Entry) : IsAddAffine fun x => k.msg f x e := by
  cases e with
  | cp u ty o => exact .ite _ ((((IsAddAffine.apply _).eval _).eval _).eval _) (.const _)
  | key u ty e a y =>
    refine .dite _ (fun _ => .map _ ?_) fun _ => .const _
    cases a
    · exact .sum _ fun _ => .mul_const (.C ((((IsAddAffine.apply _).eval _).eval _).eval _)) _
    · exact .const _
  | cell l V => cases V <;> exact .const _
  | _ => exact .const _

end Maps.Keys

end Pke.IndependentFactors.Shift
