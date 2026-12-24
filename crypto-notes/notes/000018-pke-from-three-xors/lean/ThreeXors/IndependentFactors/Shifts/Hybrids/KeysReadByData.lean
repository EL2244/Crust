import ThreeXors.IndependentFactors.Shifts.Hybrids.OrderOfHybrids

/-! # Which keys the wires and the data read

This is Lemma 27.11(b) to (d), in Step 3 of the proof of Theorem 27.8. For fixed candidates `ℓ` of the noise factors,
the ciphertexts and the values of the wires read only the selected trees, which rank above all levels. The datum of an
unknown term or terminal depends only on keys that rank above its pass (`dat_congr`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- The track and level of a record form one of the track-level pairs. -/
theorem Engine.isStage_entUse {S : Engine} : ∀ x : S.Ent, IsStage (S.entUse x).chain (S.entUse x).level
  | .inl d => d.2.head.use.stage
  | .inr φ => φ.2.stage

namespace Print
variable {S : Engine} {s : ℕ} {ε : ℝ} {μ : Print S s ε} {κ κ' : μ.SKey}

/-- Among the keys of the sharings, the remainder of a batch reads only those of its own sharings. -/
theorem rest_congr {u : S.Us} (h : ∀ hu, κ ⟨u, hu⟩ = κ' ⟨u, hu⟩) : μ.rest κ u = μ.rest κ' u := by
  have out : μ.out κ u = μ.out κ' u := by
    funext ty e a y
    refine dite_congr rfl (fun hu => ?_) fun _ => rfl
    simp only [Engine.inOut, snd, h]
  have inRest (hu) : μ.inRest κ ⟨u, hu⟩ = μ.inRest κ' ⟨u, hu⟩ := by
    unfold Print.inRest shRest shLetter fst snd
    rw [h]
  unfold rest tgRest
  simp only [out, inRest]

/-- The polynomial to be cancelled in a category `b` depends only on the public tables, on the data and sharings of the
batches that leave their remainders there, and on the final tables that are transferred there. -/
theorem toCancel_congr (Γ O) {k k' : S.FKey} {δ δ' : S.Data} {A A' : S.Ent → S.P} {b : Bin S.toSetting} (data : δ = δ')
    (rests : ∀ u, S.nextBin u b.pay = b → S.dataOf A u = S.dataOf A' u ∧ ∀ hu, κ ⟨u, hu⟩ = κ' ⟨u, hu⟩)
    (finals : ∀ φ : S.Fn, S.rideAt φ.1 b ≠ 0 → S.ev k (A (.inr φ)) = S.ev k' (A' (.inr φ))) :
    μ.toCancel Γ O k κ δ A b = μ.toCancel Γ O k' κ' δ' A' b := by
  subst data
  unfold toCancel
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun u hu => ?_)) (sum_congr rfl fun φ _ => ?_)
  · obtain ⟨data, keys⟩ := rests u (mem_filter.1 hu).2
    rw [data, rest_congr keys]
  · by_cases h : S.rideAt φ.1 b = 0
    · rw [h, mul_zero, mul_zero]
    · rw [finals φ h]

end Print

namespace Maps.Keys

variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε} {k k' : μ.Keys} {f : S.Fixed} {n : ℕ}

/-- If a polynomial reads only vertices of rank at least `n`, its value depends only on keys of rank at least `n`. -/
theorem ev_congr (h : Agree f.c n k k') {p : S.P}
    (hp : p ∈ supported S.Tb {ν : S.F.Node | n ≤ S.rootRank f.c ν.1.1}) : S.ev k.roots p = S.ev k'.roots p :=
  eval_congr_of_mem_supported hp fun ν hν => S.F.value_congr (h (.inl ν.1) hν)

/-- The value of a vertex depends on no key of lower rank than its root. -/
theorem ev_sym_congr (h : Agree f.c n k k') {ν : Node S.toSetting} (le : n ≤ S.rootRank f.c ν.1) :
    S.ev k.roots (S.sym ν) = S.ev k'.roots (S.sym ν) :=
  ev_congr h (dite_mem.2 ⟨fun _ => X_mem_supported.2 le, fun _ => zero_mem _⟩)

/-- The vertices of the selected tree of an item depend only on keys above all levels. -/
theorem ev_item_congr (h : Agree f.c S.top k k') {i} (hi : S.IsItem i) (β) :
    S.ev k.roots (S.sym (i.root (i.sel.f f.c), β)) = S.ev k'.roots (S.sym (i.root (i.sel.f f.c), β)) :=
  ev_sym_congr h (ite_eq_left ⟨hi.chain.1, i.sel, hi.sel, hi.index, rfl⟩).ge

/-- The table decrypted at a leaf depends only on keys above all levels. The same then holds for the ciphertexts and the
public tables. -/
theorem live_congr (h : Agree f.c S.top k k') (ℓ) : ∀ {l}, S.IsLeaf l → k.live f ℓ l = k'.live f ℓ l
  | .tree _ β, hl => ev_item_congr h hl.1 β
  | .fin .., _ | .lane .., _ => rfl

theorem ct_congr (h : Agree f.c S.top k k') (ℓ) : k.ct f ℓ = k'.ct f ℓ :=
  funext fun q => by rw [ct, ct, live_congr h ℓ q.2.1]

theorem data_congr (h : Agree f.c S.top k k') (ℓ) : k.data f ℓ = k'.data f ℓ := by
  unfold data
  rw [ct_congr h]

theorem data₁_congr (h : Agree f.c S.top k k') : k.data₁ f = k'.data₁ f := by
  unfold data₁
  rw [ct_congr h]

/-- Lemma 27.11(b): the values of the wires depend only on keys above all levels. -/
theorem wval_congr (h : Agree f.c S.top k k') (ℓ) (g : S.Wr) : k.wval f ℓ g.1 = k'.wval f ℓ g.1 := by
  obtain ⟨_ | _ | _, hg⟩ := g
  exacts [ev_item_congr h hg.1 _, live_congr h ℓ hg, by rw [wval, wval, data_congr h]]

/-- The end of the pass of a record. Its datum reads no key of lower rank. -/
private noncomputable def floor (x : S.Ent) : ℕ :=
  (S.entUse x).level * S.levelWidth + (S.R + 1 - (S.entUse x).pass) * S.passWidth

/-- A datum reads only admitted vertices. So once it is fixed as a polynomial, its value depends only on keys above its
pass. -/
private theorem ev_dat_congr {x : S.Ent} (h : Agree f.c (floor x) k k') (e : k.dat f x = k'.dat f x) :
    S.ev k.roots (k.dat f x) = S.ev k'.roots (k'.dat f x) := by
  have mem : k.dat f x ∈ supported S.Tb {ν : S.F.Node | _ ∧ S.Admits (S.entUse x) ν.1.1} := (μ.datum_mem ..).1
  rw [← e]
  exact ev_congr h (supported_mono (fun _ hν => S.le_rootRank f.c (Engine.isStage_entUse x) hν.2) mem)

/-- Lemma 27.11(c): the datum of a record, and its value, depend only on keys above its pass. The proof is by induction
along the order in which the data are made. Remainders come from the preceding pass, and transfers from a higher
level. -/
theorem dat_congr (x : S.Ent)
    (h : Agree f.c ((S.entUse x).level * S.levelWidth + (S.R + 1 - (S.entUse x).pass) * S.passWidth) k k') :
    k.dat f x = k'.dat f x ∧ S.ev k.roots (k.dat f x) = S.ev k'.roots (k'.dat f x) := by
  suffices k.dat f x = k'.dat f x from ⟨this, ev_dat_congr h this⟩
  -- Both families of data are fixed points of the same recursion, so we compare them record by record.
  refine fixed_congr S.dataOrder (μ.step_datum ..) (μ.step_datum ..) (G := fun x => Agree f.c (floor x) k k')
    (fun x h ih => ?_) x h
  have stage := Engine.isStage_entUse x
  -- A datum is a fixed function of what is to be cancelled in its category. The induced terms there read only Δ₁.
  refine congrArg (route _ _ _ · x) (Print.toCancel_congr _ _ (data₁_congr (h.mono (S.pass_end_le_top stage.le_L₀ _)))
    (fun u hu => ?_) fun φ ride => ?_)
  -- A remainder comes from the preceding pass of the same level, whose data and sharings rank higher.
  · obtain ⟨-, level, pass, -⟩ : _ ∧ u.1.level = (S.entUse x).level ∧
      u.1.pass + 1 = (S.entUse x).pass ∧ _ := Bin.mk.inj hu
    refine ⟨_root_.funext fun d => ih (.inl ⟨d.1, d.2.1⟩) (h.mono ?_) (S.dataOrder_lt_of_nextBin hu d),
      fun hu => funext fun ty => h (.inr (.inl (⟨u, hu⟩, ty))) ?_⟩
    · rw [floor, floor, ← level, ← pass, show S.entUse (.inl ⟨d.1, d.2.1⟩) = u.1 from d.2.2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · have zero : u.1.level = 0 := (hu ▸ u.2.stage : IsStage .inp _)
      rw [floor, ← level, ← pass, zero]
      exact (S.pass_end_le_start 0 u.1.pass.lt_succ_self).trans (Nat.le_add_right ..)
  -- A transfer arrives on level 0 from a terminal of a higher level.
  · obtain ⟨⟨j, q, tree⟩, inp : (S.entUse x).chain = _⟩ := S.tracks_of_transfer ride
    have later : Agree f.c (floor (.inr φ)) k k' := h.mono <| by
      rw [floor, show (S.entUse x).level = 0 from (inp ▸ stage : IsStage .inp _)]
      exact (S.pass_end_le_next_level 0 _).trans
        ((Nat.mul_le_mul_right _ (φ.2.stage.level_pos (by simp [tree]))).trans (Nat.le_add_right ..))
    exact ev_dat_congr later (ih (.inr φ) later (S.dataOrder_lt_of_transfer ride))

/-- Lemma 27.11(d): the tables of the sinks depend on no key of level 0. -/
theorem sinkTable_congr (h : Agree f.c S.levelWidth k k') : k.sinkTable f = k'.sinkTable f :=
  funext fun φ => ite_congr rfl (fun _ => rfl) fun ne => (dat_congr (.inr φ.1) (h.mono
    ((Nat.le_mul_of_pos_left _ (φ.1.2.stage.level_pos ne)).trans (Nat.le_add_right ..)))).2

end Maps.Keys

end Pke.IndependentFactors.Shift
