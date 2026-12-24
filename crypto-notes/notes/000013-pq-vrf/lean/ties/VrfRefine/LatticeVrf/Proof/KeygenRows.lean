import VrfRefine.LatticeVrf.Proof.KeygenEncrypt
/-! # The computed rows are the model's -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
/-- The rows that the code computes are those of the model's layer. -/
theorem rows_eq {s : keys.Secrets} {i r n n' m q : ℕ} {f : cat1.Stream} {T : ℕ → ℤ} {M e : Blocks r n} {v : Vec n'}
    {A} (hT : Layer.mk (.of r n T) A = .make q (.draw r n n' q f) M e v)
    (h : rowsOf i = r * n ∧ colsOf i = n' ∧ colsOf (i + 1) = m ∧ modOf i = q)
    (hM : ∀ (b : Fin r) (j : Fin n), msgOf i ((n * b + j) / m) (poly s.s.val[i + 1]!.val[(n * b + j) % m]!) = M b j)
    (he : blocks r n s.e.val[i]!.val = e) (hv : vec _ s.s.val[i]!.val = v) {t : List Res}
    (ht : ∀ j < rowsOf i, poly t[j]! = rowOf s i (flat (uniform f 0 (modOf i)) (colsOf i)) j) : ∀ k < 256 * rowsOf i, co t k = T k := by
  obtain ⟨hr, rfl, rfl, rfl⟩ := h
  replace hT : Blocks.of r n T = _ := congrArg Layer.t hT
  intro k hk
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [hr] at hk)
  have hb : k / 256 / n < r := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hr]; omega)
  have e1 := Nat.div_add_mod (k / 256) n
  have := congrFun (congrFun (congrFun hT ⟨_, hb⟩) ⟨_, Nat.mod_lt (k / 256) hn⟩) ⟨_, Nat.mod_lt k (by norm_num)⟩
  rw [Blocks.of_apply, show 0 + 256 * n * (k / 256 / n) + 256 * (k / 256 % n) + k % 256 = k by rw [mul_assoc]; omega] at this
  rw [this, ← he, ← hv]
  refine (congrFun (ht (k / 256) (by omega)) ⟨_, Nat.mod_lt k (by norm_num)⟩).trans (congrFun ?_ _)
  simp only [rowOf, Layer.make, ← hM, blocks, e1, Mat.app, Mat.draw, Finset.sum_range, vec]
  congr 3; funext l; congr 1; ext u; simp only [flat, Digest.Poly.of_apply, Vec.of_apply]; congr 1; ring
theorem split_row {n : ℕ} (b : ℕ) (j : Fin n) : (n * b + j) / n = b ∧ (n * b + j) % n = j :=
  ⟨by rw [Nat.mul_add_div j.pos, Nat.div_eq_of_lt j.isLt, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩
theorem msg_fan {i n r τ : ℕ} (h2 : ¬ i < 2) (h6 : i < 6) (hr : r = [4, 4, 4, 2][i - 2]!) (hτ : τ = [1, 4, 16, 64][i - 2]!) {l : List Poly}
    {v : Vec n} (hv : vec n l = v) (b : Fin r) (j : Fin n) :
    msgOf i ((n * b + j) / n) (poly l[(n * b + j) % n]!) = fanMessage cat1.Δ τ r v b j := by
  rw [msgOf, if_neg h2, if_pos h6, (split_row ..).1, (split_row ..).2, ← hr, ← hτ, ← hv]; rfl
theorem msg_masked {i n : ℕ} (h2 : i < 2) (M : Masked)
    (h : ∀ d < M.ℓ, (2 : ℤ) ^ ([15, 20][i]! - (d + 1) * [2, 4][i]!) = (M.q / M.B ^ (d + 1) : ℕ)) {l : List Poly} {v : Vec n}
    (hv : vec n l = v) (b : Fin M.ℓ) (j : Fin n) : msgOf i ((n * b + j) / n) (poly l[(n * b + j) % n]!) = M.message v b j := by
  rw [msgOf, if_pos h2, (split_row ..).1, (split_row ..).2, h _ b.isLt, ← hv]; rfl
theorem shared_rows {g s S pk} (h : IsSecrets s S) (e : Head.read cat1 (sharedOf g) pk = .make (sharedOf g) S) {i : ℕ} (hi : i < 6) {t : List Res}
    (ht : ∀ j < rowsOf i, poly t[j]! = rowOf s i (flat (uniform (sharedStream g i) 0 (modOf i)) (colsOf i)) j) :
    ∀ k < 256 * rowsOf i, co t k = readT cat1 pk i k := by
  rw [Head.read, Head.make, Head.mk.injEq, sharedOf, Shared.draw] at e
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  dsimp only at e1 e2 e3 e4 e5 e6
  interval_cases i
  · exact rows_eq e1 (by decide +kernel) (msg_masked (by decide) cat1.L1 (by decide +kernel) h.s1) h.e1 h.s0 ht
  · exact rows_eq e2 (by decide +kernel) (msg_masked (by decide) cat1.L2 (by decide +kernel) h.s2) h.e2 h.s1 ht
  · exact rows_eq e3 (by decide +kernel) (msg_fan (i := 2) (by decide) (by decide) (by rfl) (by rfl) h.s3) h.e3 h.s2 ht
  · exact rows_eq e4 (by decide +kernel) (msg_fan (i := 3) (by decide) (by decide) (by rfl) (by rfl) h.s4) h.e4 h.s3 ht
  · exact rows_eq e5 (by decide +kernel) (msg_fan (i := 4) (by decide) (by decide) (by rfl) (by rfl) h.s5) h.e5 h.s4 ht
  · exact rows_eq e6 (by decide +kernel) (msg_fan (i := 5) (by decide) (by decide) (by rfl) (by rfl) h.k) h.e6 h.s5 ht
theorem binding_rows {f s S pk} (h : IsSecrets s S) (e : Binding.read cat1 f pk = .make (.draw _ _ _ cat1.q f) S) {t : List Res}
    (ht : ∀ j < rowsOf 6, poly t[j]! = rowOf s 6 (flat (uniform f 0 (modOf 6)) (colsOf 6)) j) : ∀ k < 256 * rowsOf 6, co t k = readT cat1 pk 6 k := by
  rw [Binding.read, Binding.make] at e
  exact rows_eq (m := colsOf 7) e (by decide +kernel) (fun _ _ => by rw [msgOf, if_neg (by decide), if_neg (by decide)]; rfl) h.e7 h.k ht
end VrfRefine.LatticeVrf
