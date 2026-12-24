import Agree.Fips204.Encoding

/-! FIPS 204, 7.4 to 7.6, and `Spec/MlDsa.lean`. The two agree on all inputs of ours. -/
namespace Agree.Fips204
open Standards Standards.Fips204 VG.Spec

/-! ## Algorithms 35 to 40 -/

theorem power2Round (r : Z q) : MlDsa.power2Round r = Power2Round r := by
  simp only [MlDsa.power2Round, Power2Round, mod_val, ← modPm]

section
variable [P : ParameterSet]

theorem decompose (r : Z q) : MlDsa.decompose γ₂ r = Decompose r := by
  simp only [MlDsa.decompose, Decompose, mod_val, ← modPm]; rfl

theorem highBits (r : Z q) : MlDsa.highBits γ₂ r = HighBits r := congrArg (·.1) (decompose r)
theorem lowBits (r : Z q) : MlDsa.lowBits γ₂ r = LowBits r := congrArg (·.2) (decompose r)

theorem makeHint (z r : Z q) : MlDsa.makeHint γ₂ z r = MakeHint z r := by
  simp only [MlDsa.makeHint, MakeHint, highBits]

theorem useHint (h : Bool) (r : Z q) : MlDsa.useHint γ₂ h r = UseHint h r := by
  have (x : Int) := Int.toNat_of_nonneg (Int.emod_nonneg x (Int.natCast_ne_zero.2 (NeZero.ne ((q - 1) / (2 * γ₂)))))
  simp only [MlDsa.useHint, UseHint, decompose, val_mod, this, bit_one]
end

/-! ## Algorithms 41 to 43 -/

theorem bitRev8 : ∀ m : Fin 256, MlDsa.bitRev8 m = BitRev8 m := by decide +kernel

theorem pow_ζ (e : Nat) : MlDsa.ζ ^ e = ζ ^ e mod q := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Lean.Grind.Semiring.pow_succ, ih]; ext
    simp only [Fin.val_mul, val_mod, Int.pow_succ, MlDsa.q, q, ζ, show MlDsa.ζ.val = 1753 from rfl]; omega

/-- For the 256 entries of the array. -/
theorem zetas_eq (m : Fin 256) : MlDsa.zetas m = zetas[m] := by
  rw [MlDsa.zetas, pow_ζ, bitRev8]; simp [zetas]

theorem zeta_eq (m : Nat) (h : m < 256) : MlDsa.zetas m = zeta m := by
  rw [zetas_eq ⟨m, h⟩, zeta]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt h).symm

theorem get_eq (f : Tq) (x : Nat) : f[x]! = entry f x := by
  by_cases h : x < 256 <;> simp [entry, h]; rfl

theorem entry_set! (f : Tq) (j v x) (h : j < 256) : entry (f.set! j v) x = if x = j then v else entry f x := by
  rw [set!_eq _ _ _ h, entry_set]

/-- One pass over the blocks, for any butterfly and counter. -/
theorem pass {len} (hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) (lo hi : Nat → Z q → Z q → Z q) (next : Nat → Nat)
    (m : Nat → Nat) (hm : ∀ b < 128 / len, m (b + 1) = next (m b)) (f : Tq) (step : Nat → Tq → Nat → Tq)
    (hstep : ∀ c g j x, j + len < 256 → entry (step c g j) x = if x = j then lo c (entry g j) (entry g (j + len))
      else if x = j + len then hi c (entry g j) (entry g (j + len)) else entry g x) :
    (List.range' 0 (256 / (2 * len)) (2 * len)).foldl
      (fun s start => ((List.range' start len).foldl (step (next s.2)) s.1, next s.2)) (f, m 0) =
      (layer len (lo <| m <| · + 1) (hi <| m <| · + 1) f, m (128 / len)) := by
  have pos : 0 < len := by simp at hl; omega
  rw [range'_eq _ _ _ 256 (h := starts_end hl) (by
    simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega), ← List.foldl_attach]
  refine foldl_starts hl lo hi next m hm f _ fun s start x => ?_
  rw [show List.range' start.val len = (between start (start + len - 1)).map (·.val) from
    List.ext_getElem (by simp [between]; omega) (by simp [between]), List.foldl_map]
  exact foldl_within pos _ _ _ _ (fun g j x => hstep _ _ _ _ (butterfly_lt hl (loop_cond start.2 :) j.2.2)) x

theorem layer_congr {len} (hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) {lo hi lo' hi' : Nat → Z q → Z q → Z q}
    (h : ∀ b < 128 / len, lo b = lo' b ∧ hi b = hi' b) (f) : layer len lo hi f = layer len lo' hi' f := by
  ext1 x hx
  have := h (x / (2 * len)) (by simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  simp only [layer, Vector.getElem_ofFn, this]

theorem ntt (w : Rq) : MlDsa.ntt w = NTT w := by
  simp only [MlDsa.ntt, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, NTT_eq]
  refine (?_ : ∀ F : Rq × Nat → Nat → Rq × Nat, (∀ g, ∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128],
    F (g, 128 / len - 1 + 0) len = (forward g len, 128 / len - 1 + 128 / len)) → (List.foldl F _ _).1 = _) _
    fun g len hl => ?_
  · intro F h
    simp only [List.foldl]
    rw [h w 128 (by simp), h _ 64 (by simp), h _ 32 (by simp), h _ 16 (by simp), h _ 8 (by simp), h _ 4 (by simp),
      h _ 2 (by simp), h _ 1 (by simp)]
  · refine (Prod.eta _).trans ((pass hl (fun m x y => x + MlDsa.zetas m * y) (fun m x y => x - MlDsa.zetas m * y)
      (· + 1) (128 / len - 1 + ·) (fun _ _ => rfl) g
      (fun c g j => let t := MlDsa.zetas c * g[j + len]!; let g := g.set! (j + len) (g[j]! - t)
        g.set! j (g[j]! + t)) fun c g j x h => ?_).trans ?_)
    rotate_left
    rw [forward, layer_congr hl fun b hb => ?_]
    rotate_left
    · have : 0 < len := by simp at hl; omega
      simp only [get_eq, entry_set! _ _ _ _ h, entry_set! _ _ _ _ (show j < 256 by omega)]; grind
    · rw [show 128 / len - 1 + (b + 1) = 128 / len + b by omega, zeta_eq _ (by
        have := Nat.div_le_self 128 len; omega)]
      exact ⟨rfl, rfl⟩

theorem nttInv (ŵ : Tq) : MlDsa.nttInv ŵ = NTTinv ŵ := by
  simp only [MlDsa.nttInv, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, NTTinv_eq,
    Fin.mul_comm (8347681 : Z q)]
  refine congrArg _ ?_
  refine (?_ : ∀ F : Rq × Nat → Nat → Rq × Nat, (∀ g, ∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128],
    F (g, 256 / len - 0) len = (backward g len, 256 / len - 128 / len)) → (List.foldl F _ _).1 = _) _
    fun g len hl => ?_
  · intro F h
    simp only [List.foldl]
    rw [h ŵ 1 (by simp), h _ 2 (by simp), h _ 4 (by simp), h _ 8 (by simp), h _ 16 (by simp), h _ 32 (by simp),
      h _ 64 (by simp), h _ 128 (by simp)]
  · refine (Prod.eta _).trans ((pass hl (fun _ x y => x + y) (fun m x y => -MlDsa.zetas m * (x - y))
      (· - 1) (256 / len - ·) (fun _ _ => rfl) g
      (fun c g j => let t := g[j]!; let g := g.set! j (t + g[j + len]!); let g := g.set! (j + len) (t - g[j + len]!)
        g.set! (j + len) (-MlDsa.zetas c * g[j + len]!)) fun c g j x h => ?_).trans ?_)
    rotate_left
    rw [backward, layer_congr hl fun b hb => ?_]
    rotate_left
    · have : 0 < len := by simp at hl; omega
      simp only [get_eq, entry_set! _ _ _ _ h, entry_set! _ _ _ _ (show j < 256 by omega)]; grind
    · rw [zeta_eq _ (by have := Nat.div_le_self 256 len; omega)]; exact ⟨rfl, rfl⟩

/-! ## Algorithms 44 to 48, and sums and differences of vectors -/

theorem add (a b : Tq) : MlDsa.add a b = AddNTT a b := (AddNTT_eq a b).symm
theorem sub (a b : Tq) : MlDsa.sub a b = a - b := rfl
theorem neg (a : Rq) : MlDsa.neg a = -a := rfl
theorem multiplyNTT (a b : Tq) : MlDsa.multiplyNTT a b = MultiplyNTT a b := by ext; simp [MlDsa.multiplyNTT]

variable {k ℓ : Nat}

theorem addVec (v w : Vector Tq ℓ) : MlDsa.addVec v.toList w.toList = (AddVectorNTT v w).toList :=
  List.ext_getElem (by simp [MlDsa.addVec]) (by simp [MlDsa.addVec, add])

theorem subVec (v w : Vector Tq ℓ) : MlDsa.subVec v.toList w.toList = (v - w).toList :=
  List.ext_getElem (by simp [MlDsa.subVec]) (by simp [MlDsa.subVec, sub])

theorem scalarVectorNTT (c : Tq) (v : Vector Tq ℓ) : MlDsa.scalarVectorNTT c v.toList = (ScalarVectorNTT c v).toList :=
  List.ext_getElem (by simp [MlDsa.scalarVectorNTT]) (by simp [MlDsa.scalarVectorNTT, multiplyNTT])

/-- A matrix as the list of its rows. -/
def rows (Â : Vector (Vector Tq ℓ) k) : List (List Tq) := Â.toList.map Vector.toList

theorem matrixVectorNTT (Â : Vector (Vector Tq ℓ) k) (v) :
    MlDsa.matrixVectorNTT (rows Â) v.toList = (MatrixVectorNTT Â v).toList := by
  refine List.ext_getElem (by simp [MlDsa.matrixVectorNTT, rows]) fun i _ hi => ?_
  have hi : i < k := by simpa using hi
  have : List.zipWith MlDsa.multiplyNTT Â[i].toList v.toList =
      (List.finRange ℓ).map fun j => MultiplyNTT Â[i][j] v[j] :=
    List.ext_getElem (by simp) (by simp [multiplyNTT])
  simp only [MlDsa.matrixVectorNTT, rows, List.getElem_map, Vector.getElem_toList, this, List.foldl_map,
    getElem_MatrixVectorNTT]
  rfl

end Agree.Fips204
