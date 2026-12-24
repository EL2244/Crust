import RandomWiring.Network.Locality

/-!
# Injecting a difference

Lemma 9.1(b): to add a difference to the state at some level, one changes only the plaintext words below the difference,
and one needs to know only the key words below it.
-/

noncomputable section
namespace RandomWiring.Network
open Complexity Function

variable {F : Type} [Words F] {a h : ℕ} {N : Network F a h} {κ κ' : RoundKeys F a h} {ℓ : ℕ} {x x' δ : State F a h}

/-- If an input of a node changes, then so does one of its outputs. -/
theorem exists_output_ne (mds : IsMDS N.M) {y : Fin h} {j : Fin a}
    (differ : N.encrypt κ ℓ x (N.W (y, j)) ≠ N.encrypt κ ℓ x' (N.W (y, j))) :
    ∃ i, N.encrypt κ (ℓ + 1) x (y, i) ≠ N.encrypt κ (ℓ + 1) x' (y, i) := by
  by_contra! same
  have inputs : (fun j => N.S (N.encrypt κ ℓ x (N.W (y, j)))) = fun j => N.S (N.encrypt κ ℓ x' (N.W (y, j))) :=
    mds.mulVec_injective (funext fun i => add_right_cancel (b := κ (ℓ + 1) (y, i)) (same i))
  exact differ (N.S.injective (congrFun inputs j))

/-- A change of a plaintext word shows in some wire above it, at every level. -/
theorem exists_above_ne (mds : IsMDS N.M) {u : Position a h} (differ : x u ≠ x' u) (κ : RoundKeys F a h) (ℓ : ℕ) :
    ∃ v, N.W.Below ℓ u v ∧ N.encrypt κ ℓ x v ≠ N.encrypt κ ℓ x' v := by
  induction ℓ with
  | zero => exact ⟨u, ⟨[], rfl, rfl⟩, fun same => differ (add_right_cancel (b := κ 0 u) same)⟩
  | succ ℓ ih =>
    obtain ⟨v, ⟨ω, length, ends⟩, differ⟩ := ih
    obtain ⟨⟨y, j⟩, rfl⟩ := N.W.surjective v
    obtain ⟨i, differ⟩ := exists_output_ne mds differ
    exact ⟨(y, i), ⟨j :: ω, congrArg (· + 1) length, ends⟩, differ⟩

theorem encrypt_bijective (mds : IsMDS N.M) (κ : RoundKeys F a h) (ℓ : ℕ) : Bijective (N.encrypt κ ℓ) :=
  Finite.injective_iff_bijective.1 fun _ _ same => funext fun _ => by_contra fun differ =>
    let ⟨v, _, ne⟩ := exists_above_ne mds differ κ ℓ
    ne (congrFun same v)

/-- The difference between two encryptions at some level depends only on the key words below that difference. -/
theorem encrypt_sub_congr (mds : IsMDS N.M)
    (agree : ∀ v, N.encrypt κ ℓ x v ≠ N.encrypt κ ℓ x' v → AgreeOn (N.W.cone ℓ v) κ κ') (v : Position a h) :
    N.encrypt κ' ℓ x v - N.encrypt κ' ℓ x' v = N.encrypt κ ℓ x v - N.encrypt κ ℓ x' v := by
  induction ℓ generalizing v with
  | zero => simp only [encrypt, Pi.add_apply]; ring
  | succ ℓ ih =>
    have active (w : Position a h) (j) (differ : N.encrypt κ ℓ x (N.W (w.1, j)) ≠ N.encrypt κ ℓ x' (N.W (w.1, j))) :
        AgreeOn (N.W.cone (ℓ + 1) w) κ κ' :=
      let ⟨i, ne⟩ := exists_output_ne mds differ
      agree (w.1, i) ne
    by_cases quiet : ∀ j, N.encrypt κ ℓ x (N.W (v.1, j)) = N.encrypt κ ℓ x' (N.W (v.1, j))
    · -- The inputs of the node do not differ, so by induction they do not differ under `κ'` either.
      have quiet' (j) : N.encrypt κ' ℓ x (N.W (v.1, j)) = N.encrypt κ' ℓ x' (N.W (v.1, j)) := by
        rw [← sub_eq_zero, ih, quiet j, sub_self]
        intro w differ
        obtain ⟨w, rfl⟩ := N.W.surjective w
        exact (Wiring.agreeOn_cone_succ.1 (active w w.2 differ) w.2).2
      simp only [encrypt_succ_apply, quiet, quiet', sub_self]
    · obtain ⟨j, differ⟩ := not_forall.1 quiet
      rw [encrypt_congr_cone (active v j differ), encrypt_congr_cone (active v j differ), add_sub_add_right_eq_sub]

variable (N) in
/-- The plaintext whose state at level `ℓ` is that of `x` plus `δ`. -/
def inject (κ : RoundKeys F a h) (ℓ : ℕ) (x δ : State F a h) : State F a h :=
  invFun (N.encrypt κ ℓ) (N.encrypt κ ℓ x + δ)

theorem encrypt_inject (mds : IsMDS N.M) : N.encrypt κ ℓ (N.inject κ ℓ x δ) = N.encrypt κ ℓ x + δ :=
  invFun_eq ((encrypt_bijective mds κ ℓ).2 _)

/-- Only the plaintext words below the difference change. -/
theorem inject_apply (mds : IsMDS N.M) {u : Position a h} (away : ∀ v, δ v ≠ 0 → ¬N.W.Below ℓ u v) :
    N.inject κ ℓ x δ u = x u := by
  by_contra differ
  obtain ⟨v, below, ne⟩ := exists_above_ne mds differ κ ℓ
  exact away v (by simpa [encrypt_inject mds] using ne) below

/-- Only the key words below the difference are needed. -/
theorem inject_congr (mds : IsMDS N.M) (agree : ∀ v, δ v ≠ 0 → AgreeOn (N.W.cone ℓ v) κ κ') :
    N.inject κ ℓ x δ = N.inject κ' ℓ x δ := by
  refine (encrypt_bijective mds κ' ℓ).1 (funext fun v => ?_)
  have same := encrypt_sub_congr (x := N.inject κ ℓ x δ) (x' := x) mds
    (fun v ne => agree v (by simpa [encrypt_inject mds] using ne)) v
  simp only [encrypt_inject mds, Pi.add_apply] at same ⊢
  linear_combination same

end RandomWiring.Network
