import Vrf.Lattice.Proof.Altered.Coding
import Vrf.Math.Cosets.Main
/-! # Layers 1 and 2 under a uniform key -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Coding Vrf.Lattice.Streams Vrf.Math Vrf.Math.Cosets
open scoped ENNReal
variable {M : Masked} {n : ℕ} {m m' : Blocks (M.ℓ + 1) n} {φ φ' : Blocks M.ℓ n}

/-- The result reads φ modulo q alone. -/
theorem result_congr (h : ∀ d i k, φ d i k ≡ φ' d i k [ZMOD M.q]) : result M m φ = result M m φ' := by
  have r (e : ℕ) : M.running m φ e = M.running m φ' e := by
    induction e with
    | zero => rfl
    | succ e ih =>
      unfold Masked.running
      rw [ih]
      split_ifs with hd
      · funext i k
        exact congrArg (fun x => _ + _ * ((x - _) / _ % _)) ((h _ i k).sub_right _)
      · rfl
  have a : M.argument m φ (Fin.last _) = M.argument m φ' (Fin.last _) := by simp [Masked.argument, r]
  unfold result floors
  rw [r, a]
/-- A floor whose hint exists has its argument within 32·δ of its cell. -/
theorem near_cell {δ : ℕ} {W u a : ℤ} (hδ : 0 < δ) (hW : 0 < W) (even : 2 ∣ W) (h : HintExists δ W u a) :
    (u - a) / W * W - 32 * δ ≤ u ∧ u < (u - a) / W * W - 32 * δ + (W + 64 * δ) := by
  have e := Int.emod_add_ediv_mul u W
  have := Int.emod_nonneg u hW.ne'; have := Int.emod_lt_of_pos u hW
  rw [floor_eq, add_mul]
  rcases h with h | ⟨b, h⟩ <;> rw [h]
  · omega
  · have : min (u % W) (W - 1 - u % W) < 32 * δ :=
      (Int.ediv_lt_iff_lt_mul (by omega)).1 (by unfold bucket at b; omega)
    unfold way; split_ifs <;> omega
theorem share_le_of_eq {q a b : ℕ} [NeZero q] (h : q = a * b) (o : ZMod q) (lo : ℤ) (w : ℕ) :
    share a {y | o + y ∈ interval q lo w} ≤ (w ⌈/⌉ a : ℕ) / b := by
  subst h; exact (share_shift ..).trans (share_interval a b lo w)
instance (M : Masked) : Pow2 M.q := ⟨M.logq, rfl⟩
theorem cast_lift {q n : ℕ} [NeZero q] (b : Fin n → Ring q) (i) : Ring.cast (ZMod q) (liftVec b i) = b i :=
  Digest.Poly.ext fun _ => by simp [liftVec]
theorem cast_phase {q r n n' : ℕ} [NeZero q] (t : Fin r × Fin n → Ring q) (A : Cosets.Mat (Fin r × Fin n) (Fin n') 256 q) (c z a i) :
    Ring.cast (ZMod q) (Layer.phase ⟨fun a => liftVec fun i => t (a, i), liftMat fun a i => A (a, i)⟩ c z a i) =
      Ring.cast (ZMod q) c * t (a, i) + app A z (a, i) := by
  simp only [Layer.phase, Mat.app, liftMat, map_add, map_mul, map_sum, cast_lift, app]

theorem maskedGiven : MaskedGiven := fun M n n' s c z z' m _ hB hδ hs hc hx => by
  let W := M.q / M.B
  have qW : M.q = W * M.B := (Nat.div_mul_cancel (pow_dvd_pow _ hB.le)).symm
  have even : 2 ∣ W := by
    simp only [W, Masked.q, Masked.B]; rw [Nat.pow_div hB.le two_pos]; exact dvd_pow_self _ (by omega)
  let ψ (v : Fin M.ℓ × Fin n → Ring M.q) : Blocks M.ℓ n := fun a => liftVec fun i => v (a, i)
  have box := givenBox (d := 256) (q := M.q) (κ := Fin M.ℓ × Fin n) 2 s c z (z' - z) (by simpa using hc) hx
    (fun v j k => {y | (v.2 j k - ((M.q / M.B ^ (j.1.val + 1) : ℕ) * M.running m (ψ v.2) j.1 j.2 k : ℤ)) + y ∈
      interval M.q (floors M m (ψ v.2) j.1.castSucc j.2 k % M.B * W - 32 * M.step) (W + 64 * M.step)}) _
    fun _ _ _ => share_le_of_eq (b := 2 ^ (M.logq - (s + 2))) (by rw [← pow_add, Nat.add_sub_cancel' hs]; rfl) ..
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_mul] at box
  rw [show 256 * (M.ℓ * n) = 256 * n * M.ℓ by ring, ← mean_ind, mean_unif_prod, mean_comm] at box
  refine le_trans ?_ box
  simp only [Unpred.anyMat, uniformT, mean_map]
  rw [← mean_unif_congr (Equiv.curry (Fin M.ℓ) (Fin n) (Fin n' → Ring M.q))]
  refine mean_mono _ fun A _ => ?_
  rw [← mean_unif_congr (Equiv.curry (Fin M.ℓ) (Fin n) (Ring M.q))]
  refine mean_mono _ fun t _ => ind_mono ?_
  rintro ⟨m', hints, e⟩ ⟨a, i⟩ k
  let K : Layer M.ℓ n n' := ⟨fun a => liftVec fun i => t (a, i), liftMat fun a i => A (a, i)⟩
  change M.Hints m' (K.phase c z') at hints
  change result M m' (K.phase c z') = result M m (K.phase c z) at e
  let v := (view (2 ^ 2) c z t A).2
  rw [result_congr (φ := K.phase c z) (φ' := ψ v) fun d i k => (ZMod.intCast_eq_intCast_iff ..).1
    (congrFun ((cast_phase t A c z d i).trans (cast_lift (fun i => v (d, i)) i).symm) k)] at e
  have w : M.width a.castSucc = W := by simp [Masked.width, W]
  have near := near_cell hδ (width_pos hB.le _) (w ▸ Int.natCast_dvd_natCast.2 even) (hints a.castSucc i k)
  have fl := floors_mod e a.castSucc i k
  have run : M.running m' (K.phase c z') a = M.running m (ψ v) a := running_eq e a.2.le
  change floors M m' _ _ i k * _ - _ ≤ _ ∧ _ < floors M m' _ _ i k * _ - _ + _ at near
  rw [w] at near
  have arg : M.argument m' (K.phase c z') a.castSucc i k =
      (K.phase c z' a i k - (M.q / M.B ^ (a.val + 1) : ℕ) * M.running m (ψ v) a i k) % M.q := by
    simp [Masked.argument, run]
  refine ⟨M.argument m' (K.phase c z') a.castSucc i k - floors M m' (K.phase c z') a.castSucc i k / M.B * M.q, ?_, ?_, ?_⟩
  rotate_left 2
  · have := congrFun (cast_phase t A c z' a i) k
    rw [Ring.cast_apply] at this
    rw [arg, Int.cast_sub (_ % _), ZMod.intCast_mod, Int.cast_sub, this, Int.cast_mul _ (M.q : ℤ), Int.cast_natCast M.q, ZMod.natCast_self]
    have : app A z' (a, i) = app A z (a, i) + app A (z' - z) (a, i) := by
      simp [app, mul_sub]
    simp only [this, v, view, Digest.Poly.add_apply]
    ring
  all_goals
    have d := Int.emod_add_ediv_mul (floors M m' (K.phase c z') a.castSucc i k) M.B
    have q' : (M.q : ℤ) = W * M.B := by exact_mod_cast qW
    rw [← show _ = floors M m (ψ (view (2 ^ 2) c z t A).2) a.castSucc i k % M.B from fl, q']
    push_cast
    nlinarith [near.1, near.2]
end Vrf.Lattice.Altered
