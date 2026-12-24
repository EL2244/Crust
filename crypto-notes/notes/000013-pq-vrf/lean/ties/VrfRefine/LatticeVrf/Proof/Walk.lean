import VrfRefine.LatticeVrf.Proof.State
import VrfRefine.LatticeVrf.Proof.Odds
import VrfRefine.LatticeVrf.Proof.Message
/-! # The walk -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)

theorem clone_state (s : prove.state.State) : prove.state.State.Insts.CoreCloneClone.clone s = ok s := by
  have a (x : Poly) : core.array.CloneArray.clone core.clone.CloneI32 x = ok x := by
    obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 x fun _ _ => rfl)
    exact e
  have v (x : alloc.vec.Vec Poly) : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI32) x = ok x := by
    obtain ⟨_, e, h⟩ := WP.spec_imp_exists
      (Slice.clone_spec (clone := (core.clone.CloneArray 256#usize core.clone.CloneI32).clone) (s := x.slice) fun y _ => a y)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec
    (core.clone.CloneallocvecVec (core.clone.CloneArray 256#usize core.clone.CloneI32)) s.masks fun y _ => v y)
  simp [prove.state.State.Insts.CoreCloneClone.clone, expand.Response.Insts.CoreCloneClone.clone,
    prove.state.Masks.Insts.CoreCloneClone.clone, a, v, e]

theorem blocks_norm {r n : ℕ} {l : List Poly} (hl : l.length = r * n) (h : Within (-1) 1 l) :
    ∑ d, (blocks r n l d).inner (blocks r n l d) ≤ r * (n * 256) := by
  have one (d : Fin r) (i : Fin n) (k : Fin 256) : blocks r n l d i k * blocks r n l d i k ≤ 1 := by
    have := h (n * d + i) (by rw [hl]; nlinarith [d.isLt, i.isLt]) k k.isLt
    simp only [blocks, poly, Digest.Poly.of_apply]
    nlinarith
  refine (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => one d i k).trans_eq ?_
  simp
theorem norm_range {m} {S : Secrets cat1} (hm : IsState m (move S ⟨0, by decide⟩) 1 1 1 1) (hw : S.s0.inner S.s0 = 512) :
    1948492 ≤ S.norm ∧ S.norm ≤ 2971980 := by
  have l := Walk.le_norm S
  have a := blocks_norm (r := cat1.L1.ℓ + 1) (n := cat1.n1) hm.masks.l1 hm.masks.b1
  have b := blocks_norm (r := cat1.L2.ℓ + 1) (n := cat1.n2) hm.masks.l2 hm.masks.b2
  rw [hm.masks.e1] at a
  rw [hm.masks.e2] at b
  simp only [move, Walk.vinner_X, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at a b
  rw [hw] at l
  refine ⟨l, ?_⟩
  rw [Secrets.norm, hw]
  generalize ∑ d, (S.e1 d).inner (S.e1 d) + S.s1.inner S.s1 = A at *
  generalize ∑ d, (S.e2 d).inner (S.e2 d) + S.s2.inner S.s2 = B at *
  change A ≤ 7168 at a
  change B ≤ 11520 at b
  change 230 * 26 * 101 + 26 * 101 * 512 + 101 * A + 26 * B ≤ _
  omega

/-- One step of the model's walk. -/
def turn (S : Secrets cat1) (ch : Fin cat1.T → ℤ) (u : Fin cat1.T → ℕ) (y : State cat1) (j : Fin cat1.T) : Option (State cat1) :=
  if ch j = 0 then some y else
    let I := inner y (move S j); let ε : ℤ := if 0 ≤ I then 1 else -1
    match rule S.norm I (u j) with
    | .away => some (y + ε • move S j)
    | .back => some (y - ε • move S j)
    | .drop => none
/-- The first k steps. -/
def upTo (S : Secrets cat1) (ch : Fin cat1.T → ℤ) (u : Fin cat1.T → ℕ) (y : State cat1) (k : ℕ) : Option (State cat1) :=
  ((List.finRange cat1.T).take k).foldlM (turn S ch u) y
theorem upTo_succ (S ch u y) (j : Fin cat1.T) : upTo S ch u y (j + 1) = (upTo S ch u y j).bind (turn S ch u · j) := by
  rw [upTo, List.take_succ_eq_append_getElem (by simp), List.foldlM_append]
  simp [upTo]
theorem upTo_end (S ch u y) : upTo S ch u y 128 = walk rule S ch u y := by
  rw [upTo, List.take_of_length_le (by simp [cat1])]; rfl
/-- The mask c says whether the walk o has survived, and y' is then its state. -/
def Stands (c : ct.Choice) (o : Option (State cat1)) (y' : State cat1) : Prop := Is c (o ≠ none) ∧ ∀ y, o = some y → y = y'

variable [X : Ext] {g : Oracle} (V : Views X g)
theorem walk_spec {s y m S} (hs : IsState s y 32 497 2982 5467) (hm : IsState m (move S ⟨0, by decide⟩) 1 1 1 1)
    (hw : S.s0.inner S.s0 = 512) (ch : expand.message.Challenge) (t : cat1.Stream) (hch : bytes ch.val = read t 0 16)
    (st f) (h : V.At st f (16 * cat1.draws)) : prove.walk.walk s m ch st ⦃ c s' _ =>
      match walk rule S (challenge t) (fun j => coin cat1 f (cat1.draws + j)) y with
      | some y' => Is c True ∧ IsState s' y' 160 625 3110 5595
      | none => Is c False ⦄ := by
  unfold prove.walk.walk prove.walk.walk_loop
  step with inner_spec (hm.mono (by norm_num)) hm as ⟨N, hN, _⟩
  rw [Walk.inner_move] at hN
  have hr := norm_range hm hw
  rw [clone_state, bind_tc_ok, ← upTo_end]
  set u : Fin cat1.T → ℕ := fun j => coin cat1 f (cat1.draws + j) with hu
  refine range_loop _ 128 (fun k (x : prove.state.State × hash.Stream × prove.state.State × ct.Choice) =>
    V.At x.2.1 f (16 * (cat1.draws + k)) ∧ (∀ j : Fin cat1.T, j.val = k → IsState x.2.2.1 (move S j) 1 1 1 1) ∧
      ∃ y', IsState x.1 y' (32 + k) (497 + k) (2982 + k) (5467 + k) ∧ Stands x.2.2.2 (upTo S (challenge t) u y k) y')
    _ _ _ (by simp [params.TESTS]) (by simp) ⟨h, fun j hj => (Fin.ext hj : j = ⟨0, by decide⟩) ▸ hm, y, by simpa using hs,
      true_is.congr (by simp [upTo]), fun _ e => (Option.some.inj e).symm⟩ ?_ ?_
  · rintro i it it' ⟨s, st, d, c⟩ hi e ⟨hst, hd, y', hy, hc, hc'⟩
    dsimp only at hst hd hy hc hc'
    obtain ⟨j, hj⟩ : ∃ j : Fin cat1.T, i.val = j := ⟨⟨i.val, hi⟩, rfl⟩
    replace hd := hd j hj.symm
    simp only [prove.walk.walk_loop.body, e, bind_tc_ok]
    step with inner_spec (hy.mono (by omega)) hd as ⟨I, hI, bI⟩
    step with odds_spec I N (hN ▸ hr) bI as ⟨o, ho, hrule⟩
    step with coin_spec V st f _ hst (by rw [show cat1.draws = 38272 from rfl]; omega) as ⟨w, st', hw, hst'⟩
    replace hrule := hrule w.val w.hBounds
    step as ⟨v, hv⟩
    step as ⟨n, hn⟩
    step with select_spec n (-1)#i64 1#i64 hn as ⟨out, hout⟩
    replace hout : out.val = if 0 ≤ I.val then 1 else -1 := by rw [hout]; split_ifs <;> first | rfl | omega
    have : |out.val| = 1 := by rw [hout]; split_ifs <;> rfl
    have := abs_le.1 this.le
    step as ⟨a, ha⟩
    step as ⟨inw, hinw⟩
    step with select_spec a out inw ha as ⟨p, hp⟩
    step with bit_spec ch t hch i j hj as ⟨b, hb⟩
    step with not_spec b hb as ⟨nb, hnb⟩
    step as ⟨sum, hsum⟩
    step as ⟨k, hk⟩
    step with or_spec nb k hnb hk as ⟨keep, hkeep⟩
    step with and_spec c keep hc hkeep as ⟨c', hnew⟩
    step with select_spec b p 0#i64 hb as ⟨γ, hγ⟩
    replace hγ : γ.val = if challenge t j = 0 then 0 else if v.val < o.away.val then out.val else -out.val := by
      rw [hγ, hp]; split_ifs <;> first | rfl | omega
    have bγ : |γ.val| ≤ 1 := by rw [hγ, abs_le]; split_ifs <;> omega
    have := abs_le.1 bγ
    step as ⟨ε, hε⟩
    replace hε : ε.val = γ.val := by
      rw [hε, IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    step with add_multiple_spec hy hd ε (hε ▸ bγ) (by omega) as ⟨s', hs'⟩
    step with shift_spec j hd as ⟨d', hd'⟩
    refine ⟨_, rfl, hst', fun j' e => hd' j' (by omega), _, hs'.mono (by omega), ?_⟩
    have eu : u j = w.val := by rw [hw, hj]; rfl
    rw [hN, hI, ← eu] at hrule
    rw [eu, ← Odds.times, ← hv, ← eu] at hrule
    rw [hj] at hc' hnew ⊢
    rw [upTo_succ, hε, hγ, hout, hI]
    rw [hsum, ← hu] at hnew
    dsimp only
    cases eo : upTo S (challenge t) u y j with
    | none => exact ⟨hnew.congr (by simp [eo]), by simp⟩
    | some y0 =>
      obtain rfl := hc' _ eo
      simp only [Option.bind_some, turn, hrule]
      refine ⟨hnew.congr ?_, ?_⟩
      · simp only [eo]; split_ifs <;> simp <;> omega
      · split_ifs <;> simp [sub_eq_add_neg]
  · rintro it ⟨s, st, d, c⟩ e ⟨-, -, y', hy, hc, hc'⟩
    simp only [prove.walk.walk_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    dsimp only at *
    split
    · rename_i y0 e
      obtain rfl := hc' _ e
      exact ⟨hc.congr (by simp [e]), hy.mono (by norm_num)⟩
    · rename_i e
      exact hc.congr (by simp [e])
end VrfRefine.LatticeVrf
