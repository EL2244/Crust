import NodeHiding.HonestRecordsPass
import NodeHiding.NodeBounds
import NodeHiding.FieldTestsSampler
/-! Check tied to the circuits: the verifier leaves a claim on 𝖬, and honest objects pass. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding
variable {K F Id Rt Dt Z As : Type} [Field K] [Finite K] [Field F] [CharP F 2] [Finite F] [Algebra K F]
  (S : Setup K F) {e : ℕ}

/-- for every hash: on a valid input an attempt stops or gives an object (which has passed Check) -/
theorem check_passes {N : NodeFormat K F Id Rt (Rc K F Z e) Dt Z As e} {B} (h : N.ZSC S) (t : N.Tied S B) {st inp}
    (v : N.R.Valid st inp) (d₁ d₂) : (N.node S).two.res st ((N.node S).two.att st inp d₁ d₂) ≠ some none := by
  have k := fun π => typed_honest S (h.Z _ v.1) (fold_valid h.S' h.C v d₁) (N.h st.1) d₂ π
  simp only [Node.two, NodeFormat.node, t.out]
  generalize prec (iop S (N.circ st.1)) (N.h st.1) (N.R.pub st inp d₁) (N.P.table st inp d₁) d₂ = π at k
  split_ifs with g
  · have c : N.R.Check ⟨st.1, st.2, N.R.acc st.1 (N.R.pt st inp d₁), π⟩ := by
      refine ⟨(t.V ..).mpr ?_, acc_true _ _ _⟩
      have := k π rfl g
      rw [t.M, mpart_sum] at this
      simp only [Reg.val, Reg.wts, t.wt]
      exact this
    simp [Option.filter, c]
  · simp

omit [Finite K] [Finite F] [CharP F 2] in
/-- a family with a child slot that meets ZSC and is tied; checked objects of either id are valid children -/
theorem tied_family (b) (R₀ : Reg K F Bool K (Rc K F Z e) (K × K) Z e) (hn h) (h1 : ∀ i, R₀.tab (R₀.n i) 0 = 1) :
    let N := tied S b R₀ hn h
    N.ZSC S ∧ (∃ B, N.Tied S B) ∧ (∀ r, N.R.Valid (false, r) ([], r, 1)) ∧
      ∀ o dt, N.R.Check o → N.R.Valid (true, o.root) ([o], dt) := by
  refine ⟨⟨fun _ _ s r u j c => if_neg (by omega), ?_, fun st inp d _ c => (Toy.sat_iff S b
      ((tied S b R₀ hn h).R.pub st inp d) (vals' (tied S b R₀ hn h).R st inp d)).mpr (c ())⟩,
    ⟨fun _ q => if q = 0 then (Toy.circ b).M else 0, fun i => ?_, fun _ _ _ _ => Iff.rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩, fun r => ⟨trivial, .nil, (mul_one r).symm⟩, fun o dt c => ⟨trivial, .cons ⟨trivial, c⟩ .nil, rfl⟩⟩
  · rintro ⟨_ | _, r⟩ inp d s - - c
    · have : r = inp.2.1 * inp.2.2 := c
      simp [tied, vals', this]
    · exact c
  · funext s r u j
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)) fun q _ n => by simp [n]]
    exact (mul_one _).symm.trans (congrArg _ (h1 i).symm)

/-- such children exist: for some strategy no record stops -/
theorem records_end (hF : Nat.card F = 2 ^ 192) : ∃ Γ, ∀ (P : Circ F) (H : _ → _ → _ → Z) x W d,
    InCut S (prec (e := e) (iop S P) ⟨H, Γ⟩ x W d).2.2.1.2.tail := by
  obtain ⟨c, h⟩ := passing_coins S (words_card S) hF
  have a : ∀ (Pv : _ → Option (Vw K F)) n, (run Pv (fun ms => c (ms.length - 1)) n).1.length = n ∧
      Ag n c (feed (run Pv (fun ms => c (ms.length - 1)) n).2) := fun Pv n => by
    induction n with
    | zero => exact ⟨rfl, fun _ e => absurd e (Nat.not_lt_zero _)⟩
    | succ n ih =>
      refine ⟨by simp only [run, List.length_cons, ih.1], fun j e => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp e with e | rfl
      · exact (ih.2 j e).trans (feed_app [_] _ j (by rwa [run_len])).symm
      · simp [run, feed, ih.1, run_len]
  have b : ∀ (Pv : _ → Option (Vw K F)) n, InCut S (run Pv (fun ms => c (ms.length - 1)) (n + 1)).2.tail := fun Pv n => by
    simp only [run, List.tail_cons]
    rw [InCut, run_len]; exact (a Pv n).2.cut S (h n)
  refine ⟨fun _ _ _ ms => c (ms.length - 1), fun P H x W d => ?_⟩
  simp only [prec, iop_n]
  generalize (iop S P).msg x W d.1 = Pv
  rw [show 43 = 42 + 1 by norm_num]
  exact b Pv 42

omit [Finite K] [Finite F] [CharP F 2] in
/-- test: V° accepts one value of its claim at most -/
theorem claim_fixed {P : Circ F} {h x} {π : Rc K F Z e} {v v' : F} (g : InCut S π.2.2.1.2.tail)
    (l : π.2.2.1.2.tail.length = 42) (a : VTyped S P h x π v) (b : VTyped S P h x π v') : v = v' := by
  obtain ⟨-, _, -, a, -⟩ := a
  obtain ⟨-, _, -, b, -⟩ := b
  exact mul_left_cancel₀ (g.1.2.2.2.1 (by omega)).1 (add_left_cancel (a.trans b.symm))
end NodeHiding.HidingResults
