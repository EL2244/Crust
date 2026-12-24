import KRW.Certificates.GrothSahai

/-! # Proving and checking take a few matrix products (Lemma 12.4) -/

noncomputable section

namespace KRW.GrothSahai

open Complexity Matrix Measure

variable {α C Λ V H : Type} [Bits α] [Fintype C] [Fintype Λ] [Fintype V] [Fintype H] {M : Measure} {b d d' : ℝ}

private theorem times {X : α → Matrix C V F2} {Y : α → Matrix V Λ F2} (hV : lg (Fintype.card V) ≤ b) (hX : M.Computes d X)
    (hY : M.Computes d' Y) : M.Computes (d + d' + 2 * b + 3) fun x => X x * Y x :=
  .matMul hV (hX.mono (le_add_of_nonneg_right hY.nonneg)) (hY.mono (le_add_of_nonneg_left hX.nonneg))

private theorem plus {β : Type} [Bits β] [AddCommGroup β] [LinearBits β] {X Y : α → β} (hX : M.Computes d X)
    (hY : M.Computes d' Y) : M.Computes (d + d' + 2) fun x => X x + Y x :=
  .add (hX.mono (le_add_of_nonneg_right hY.nonneg)) (hY.mono (le_add_of_nonneg_left hX.nonneg))

private theorem equal {β : Type} [Bits β] [Faithful β] {X Y : α → β} (hβ : lg (len β) ≤ b) (hX : M.Computes d X)
    (hY : M.Computes d' Y) : M.Decides (d + d' + b + 3) fun x => X x = Y x :=
  .eq hβ (hX.mono (le_add_of_nonneg_right hY.nonneg)) (hY.mono (le_add_of_nonneg_left hX.nonneg))

private theorem transposed {X : α → Matrix C V F2} (hX : M.Computes d X) : M.Computes d fun x => (X x)ᵀ :=
  .matrix hX.nonneg fun i j => hX.entry j i

variable {A : α → Matrix C Λ F2} {v : α → C → F2} {K : α → H → Matrix V V F2}

theorem computes_prove (hΛ : lg (Fintype.card Λ) ≤ b) (hV : lg (Fintype.card V) ≤ b) (hA : M.Computes 0 A) (hv : M.Computes 0 v)
    (hK : M.Computes 0 K) (e z : V → F2) (r : Coins Λ V H) : M.Computes (8 * b + 16) fun x => prove (A x) (v x) e (K x) z r := by
  have b0 := (lg_nonneg _).trans hΛ
  have outer : M.Computes 0 fun x => vecMulVec (v x) z := .matrix le_rfl fun i j =>
    ((hv.apply i).proj_comp (z j * ·)).congr fun x => mul_comm _ _
  have Ξ := plus outer (times hΛ hA (.const le_rfl r.1))
  refine .prod (Ξ.mono (by linarith)) (.prod (.const (by linarith) _) (.pi (by linarith) fun h => .prod ?_ ?_))
  · exact (plus (times hV (times hV (.const le_rfl r.1) (hK.apply h)) (transposed Ξ))
      (times hΛ (.const le_rfl (r.2 h)) (transposed hA))).mono (by linarith)
  · exact ((plus (times hV (times hV outer (hK.apply h)) (.const le_rfl r.1ᵀ)) (times hΛ hA (.const le_rfl (-r.2 h)))).mono
      (by linarith)).congr fun x => by rw [Matrix.mul_neg, ← sub_eq_add_neg]

theorem decides_accepts {π : α → Proof C Λ V H} (hC : lg (Fintype.card C) ≤ b) (hΛ : lg (Fintype.card Λ) ≤ b)
    (hV : lg (Fintype.card V) ≤ b) (hH : lg (Fintype.card H) ≤ b) (hA : M.Computes 0 A) (hv : M.Computes 0 v)
    (hK : M.Computes 0 K) (hπ : IsProj π) (e : V → F2) : M.Decides (11 * b + 19) fun x => Accepts (A x) (v x) e (K x) (π x) := by
  have b0 := (lg_nonneg _).trans hΛ
  have Ξ : M.Computes 0 fun x => (π x).1 := .proj hπ.fst
  have square : lg (len (Matrix C C F2)) ≤ b + b := by
    rw [len_matrix, len_F2, mul_one]
    exact (lg_mul_le _ _).trans (add_le_add hC hC)
  have opening := equal (b := b) (by simpa using hC) (Ξ.mulVec hV (.const le_rfl e)) (plus hv (hA.mulVec hΛ (.proj hπ.snd.fst)))
  have pair (h : H) : IsProj fun x => (π x).2.2 h := (IsProj.apply h).comp hπ.snd.snd
  have equation (h : H) := equal square (times hV (times hV Ξ (hK.apply h)) (transposed Ξ))
    (plus (times hΛ hA (.proj (pair h).fst)) (times hΛ (.proj (pair h).snd) (transposed hA)))
  exact (Decides.and (d := 11 * b + 18) (opening.mono (by linarith))
    ((Decides.all (by linarith) hH equation).mono (by linarith))).mono (by linarith)

end KRW.GrothSahai
