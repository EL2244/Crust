import Agree.Fips204.Encoding
import Wychelean.Signatures.MLDSA.NTT
import Wychelean.Signatures.MLDSA.Round

/-! FIPS 204, 7.4 to 7.6. The two agree on all inputs, with vectors of length `k` in 7.4. -/
namespace Agree.Fips204
open Standards Standards.Fips204 Wychelean.Signatures

/-! ## Algorithms 35 to 40 -/

theorem val_eq (r : Z q) : (ZMod.val (n := q) r : Int) = (r.val mod q).val := by
  have := r.isLt
  show (r.val : Int) = _
  simp only [val_mod, q] at *; omega

/-- Algorithm 35, on all inputs. -/
theorem power2Round (r : Z q) : MLDSA.Power2Round r = Power2Round r := by
  simp only [MLDSA.Power2Round, Power2Round, val_eq, modPM_eq]

section
variable (p : MLDSA.ParameterSet)

/-- Algorithm 36, on all inputs. -/
theorem decompose (r : Z q) : MLDSA.Decompose p r = Decompose (P := params p) r := by
  simp only [MLDSA.Decompose, Decompose, val_eq, ← modPM_eq]
  exact apply_ite Id.run ..

/-- Algorithms 37 and 38, on all inputs. -/
theorem highBits (r : Z q) : MLDSA.HighBits p r = HighBits (P := params p) r := congrArg (·.1) (decompose p r)
theorem lowBits (r : Z q) : MLDSA.LowBits p r = LowBits (P := params p) r := congrArg (·.2) (decompose p r)

/-- Algorithm 39, on all inputs. -/
theorem makeHint (z r : Z q) : MLDSA.MakeHint p z r = MakeHint (P := params p) z r := by
  simp only [MLDSA.MakeHint, MakeHint, ← highBits]; rfl

/-- Algorithm 40, on all inputs. -/
theorem useHint (h : Bool) (r : Z q) : MLDSA.UseHint p h r = UseHint (P := params p) h r := by
  simp only [MLDSA.UseHint, UseHint, decompose, val_mod]
  cases p <;> (rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; rfl)

variable (z r : Vector MLDSA.Rq (MLDSA.k p)) (h : Vector MLDSA.R₂ (MLDSA.k p))

/-- 7.4, the functions applied to the coefficients of vectors. -/
theorem power2Round_vec :
    (MLDSA.PolyVector.Power2Round r).map polys polys = Power2Round.vec (P := params p) (r.map rq) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [MLDSA.PolyVector.Power2Round, MLDSA.Polynomial.Power2Round,
    MLDSA.Polynomial.map, Power2Round.vec, ← power2Round, rq] <;> rfl

theorem highBits_vec : polys (MLDSA.PolyVector.HighBits p r) = HighBits.vec (P := params p) (r.map rq) := by
  ext; simp [MLDSA.PolyVector.HighBits, MLDSA.Polynomial.HighBits, MLDSA.Polynomial.map, HighBits.vec, ← highBits]; rfl

theorem lowBits_vec : polys (MLDSA.PolyVector.LowBits p r) = LowBits.vec (P := params p) (r.map rq) := by
  ext; simp [MLDSA.PolyVector.LowBits, MLDSA.Polynomial.LowBits, MLDSA.Polynomial.map, LowBits.vec, ← lowBits]; rfl

theorem makeHint_vec :
    polys (MLDSA.PolyVector.MakeHint p z r) = MakeHint.vec (P := params p) (z.map rq) (r.map rq) := by
  ext; simp [MLDSA.PolyVector.MakeHint, MLDSA.Polynomial.MakeHint, MLDSA.Polynomial.zipWith, MakeHint.vec,
    ← makeHint]; rfl

theorem useHint_vec :
    polys (MLDSA.PolyVector.UseHint p h r) = UseHint.vec (P := params p) (polys h) (r.map rq) := by
  ext; simp [MLDSA.PolyVector.UseHint, MLDSA.Polynomial.UseHint, MLDSA.Polynomial.zipWith, UseHint.vec, ← useHint]; rfl
end

/-- The number of ones in a hint, as in step 28 of Algorithm 7. -/
theorem numberOfOnes {m} (h : Vector MLDSA.R₂ m) : MLDSA.PolyVector.numberOfOnes h = ones (polys h) := by
  have (f : R₂) : (f.map Bool.toNat).sum = f.count 1 := by
    rw [← Vector.sum_toList, ← Vector.count_toList, Vector.toList_map]
    induction f.toList with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all [Nat.add_comm]
  simp only [MLDSA.PolyVector.numberOfOnes, ones, polys, this, Vector.map_map, Function.comp_def]

/-! ## Algorithms 41 to 43 -/

/-- Algorithm 43, for every byte. -/
theorem bitRev8 : ∀ m : Fin 256, Wychelean.bitRev 8 m = BitRev8 m := by
  simp only [Wychelean.bitRev, Nat.bitsn, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero]; decide +kernel

/-- 7.5, for every value of their counter. -/
theorem zeta_eq (m : Nat) : MLDSA.ζ ^ Wychelean.bitRev 8 m = zeta m := by
  have : Wychelean.bitRev 8 m = BitRev8 (.ofNat 256 m) := by
    rw [← bitRev8, show 8 = 0 + 8 from rfl, Wychelean.bitRev_add]; simp [Wychelean.bitRev_zero]
  rw [this, zeta, zetas, Fin.getElem_fin, Vector.getElem_ofFn]
  exact (Int.cast_pow (R := MLDSA.Zq) ζ _).symm.trans (Fin.ext (Int.natCast_inj.1
    ((ZMod.val_intCast (n := q) _).trans (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm)))

/-- One pass over the blocks, for any butterfly and counter. -/
theorem pass {len} (hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) (lo hi : Nat → Z q → Z q → Z q) (next : Nat → Nat)
    (m : Nat → Nat) (hm : ∀ b < 128 / len, m (b + 1) = next (m b)) (f : Tq)
    (step : Nat → Tq → (j : Nat) → j + len < 256 → Tq)
    (hstep : ∀ c g j h x, entry (step c g j h) x = if x = j then lo c (entry g j) (entry g (j + len))
      else if x = j + len then hi c (entry g j) (entry g (j + len)) else entry g x) {pos}
    (lt : ∀ {s j}, s ∈ Std.Legacy.Range.mk 0 256 (2 * len) pos → j ∈ [s:s + len] → j + len < 256) :
    (forIn' (m := Id) (Std.Legacy.Range.mk 0 256 (2 * len) pos) (f, m 0) fun s hs r => do
      let g ← forIn' [s:s + len] r.1 fun j hj g => pure (.yield (step (next r.2) g j (lt hs hj)))
      pure (.yield (g, next r.2))) = (layer len (lo <| m <| · + 1) (hi <| m <| · + 1) f, m (128 / len)) := by
  rw [forIn'_loop _ (h := starts_end hl)]
  simp only [fun s => forIn'_between (m := Id) (β := Tq) (a := s) _ (show s + len = s + len - 1 + 1 by omega),
    List.forIn_pure_yield_eq_foldl, pure_bind, List.forIn'_pure_yield_eq_foldl]
  exact foldl_starts hl lo hi next m hm f _ fun _ _ => foldl_within (by omega) _ _ _ _ fun _ _ => hstep _ _ _ _

/-- Algorithm 41, on all inputs. -/
theorem ntt (w : MLDSA.Rq) : tq w.NTT = NTT (rq w) := by
  simp only [MLDSA.Polynomial.NTT, NTT_eq, zeta_eq]
  refine (?_ : ∀ F : (len : Nat) → len ∈ _ → Rq × Nat → Id _, (∀ len h g,
    F len h (g, 128 / len - 1 + 0) = pure (.yield (forward g len, 128 / len - 1 + 128 / len))) →
    (forIn' _ (rq w, 0) F).1 = _) _ fun len h g => ?_
  · intro F h
    iterate 8 rw [List.forIn'_cons, h, pure_bind]; dsimp only
    rfl
  · have hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by grind
    refine (congrArg (fun s : Rq × Nat => ForInStep.yield (s.1, s.2)) (pass hl (fun m x y => x + zeta m * y)
      (fun m x y => x - zeta m * y) (· + 1) (128 / len - 1 + ·) (fun _ _ => rfl) g (fun c g j _ =>
        let t := zeta c * g[j + len]; let g := g.set (j + len) (g[j] - t); g.set j (g[j] + t))
      (fun c g j _ x => ?_) (MLDSA.NTT.idx_lt (.inl h)))).trans ?_
    · simp only [← entry_eq, entry_set]; have := MLDSA.NTT.len_pos (.inr hl); grind
    · simp only [forward, show ∀ b, 128 / len - 1 + (b + 1) = 128 / len + b by
        have := Nat.div_pos (a := 128) (b := len) (by simp at hl; omega) (by simp at hl; omega); omega]
      exact rfl

/-- Algorithm 42, on all inputs. -/
theorem nttInv (ŵ : MLDSA.Tq) : rq ŵ.NTTInv = NTTinv (tq ŵ) := by
  have scale (s : Vector MLDSA.Zq 256) : (List.finRange 256).foldl (fun v i => v.set i (8347681 * v[i.val])) s =
      s.map (8347681 * ·) := by
    have := foldl_set (fun _ x => 8347681 * x) s
    simp only [Fin.getElem_fin] at this
    rw [this]; ext; simp
  simp only [MLDSA.Tq.NTTInv, NTTinv_eq, zeta_eq, forIn'_finRange, List.forIn_pure_yield_eq_foldl, pure_bind, scale]
  refine congrArg (Vector.map ((8347681 : Z q) * ·)) ?_
  refine (?_ : ∀ F : (len : Nat) → len ∈ _ → Rq × Nat → Id _, (∀ len h g,
    F len h (g, 256 / len - 0) = pure (.yield (backward g len, 256 / len - 128 / len))) →
    (forIn' _ (tq ŵ, 256) F).1 = _) _ fun len hl g => ?_
  · intro F h
    iterate 8 rw [List.forIn'_cons, h, pure_bind]; dsimp only
    rfl
  · refine (congrArg (fun s : Rq × Nat => ForInStep.yield (s.1, s.2)) (pass hl (fun _ x y => x + y)
      (fun m x y => -zeta m * (x - y)) (· - 1) (256 / len - ·) (fun _ _ => rfl) g (fun c g j _ =>
        let t := g[j]; let g := g.set j (t + g[j + len]); let g := g.set (j + len) (t - g[j + len])
        g.set (j + len) (-zeta c * g[j + len])) (fun c g j _ x => ?_) (MLDSA.NTT.idx_lt (.inr hl)))).trans
      (by rw [backward]; exact rfl)
    simp only [← entry_eq, entry_set]; have := MLDSA.NTT.len_pos (.inr hl); grind

variable {k ℓ : Nat}

/-- 2.5, the transforms of vectors. -/
theorem ntt_vec (v : Vector MLDSA.Rq ℓ) : (MLDSA.PolyVector.NTT v).map tq = (v.map rq).map NTT := by
  ext1; simp [MLDSA.PolyVector.NTT, ntt]

theorem nttInv_vec (v : Vector MLDSA.Tq ℓ) : (MLDSA.NTTVector.NTTInv v).map rq = (v.map tq).map NTTinv := by
  ext1; simp [MLDSA.NTTVector.NTTInv, nttInv]

/-! ## Algorithms 44 to 48 -/

/-- Algorithm 44, on all inputs. -/
theorem addNTT (a b : MLDSA.Tq) : tq (MLDSA.AddNTT a b) = AddNTT (tq a) (tq b) := by
  simp only [MLDSA.AddNTT, forIn'_finRange, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, tq]
  exact foldl_set (fun i _ => a[i.val] + b[i.val]) _

/-- Algorithm 45, on all inputs. -/
theorem multiplyNTT (a b : MLDSA.Tq) : tq (MLDSA.MultiplyNTT a b) = MultiplyNTT (tq a) (tq b) := by
  simp only [MLDSA.MultiplyNTT, forIn'_finRange, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, tq]
  exact foldl_set (fun i _ => a[i.val] * b[i.val]) _

/-- Algorithm 46, on all inputs. -/
theorem addVectorNTT (v w : Vector MLDSA.Tq ℓ) :
    (MLDSA.AddVectorNTT v w).map tq = AddVectorNTT (v.map tq) (w.map tq) := by
  simp only [MLDSA.AddVectorNTT, forIn'_finRange, List.forIn_pure_yield_eq_foldl]
  refine (congrArg _ (foldl_set (fun i _ => MLDSA.AddNTT v[i.val] w[i.val]) _)).trans ?_
  ext1; simp [addNTT]

/-- Algorithm 47, on all inputs. -/
theorem scalarVectorNTT (c : MLDSA.Tq) (v : Vector MLDSA.Tq ℓ) :
    (MLDSA.ScalarVectorNTT c v).map tq = ScalarVectorNTT (tq c) (v.map tq) := by
  simp only [MLDSA.ScalarVectorNTT, forIn'_finRange, List.forIn_pure_yield_eq_foldl]
  refine (congrArg _ (foldl_set (fun i _ => MLDSA.MultiplyNTT c v[i.val]) _)).trans ?_
  ext1; simp [multiplyNTT]

/-- Algorithm 48, on all inputs. -/
theorem matrixVectorNTT (Â : Vector (Vector MLDSA.Tq ℓ) k) (v : Vector MLDSA.Tq ℓ) :
    (MLDSA.MatrixVectorNTT Â v).map tq = MatrixVectorNTT (rows Â) (v.map tq) := by
  simp only [MLDSA.MatrixVectorNTT, MatrixVectorNTT, forIn'_finRange, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure]
  rw [show (0 : Vector Tq k) = (Vector.replicate k 0).map tq by ext1; simp; rfl]
  refine (List.foldl_hom _ fun _ _ => List.foldl_hom _ fun _ _ => ?_).symm
  simp [Vector.map_set, addNTT, multiplyNTT, rows]

/-- 2.3 and 2.5: their `+` and `∘` over `T_q` are Algorithms 44, 45, 47 and 48. -/
theorem circ (a b : MLDSA.Tq) (v : Vector MLDSA.Tq ℓ) (Â : Wychelean.Utils.Linear.Mat MLDSA.Tq k ℓ) :
    tq (a + b) = AddNTT (tq a) (tq b) ∧ tq (MLDSA.Circ.circ a b) = MultiplyNTT (tq a) (tq b) ∧
      (MLDSA.Circ.circ a v).map tq = ScalarVectorNTT (tq a) (v.map tq) ∧
      (MLDSA.Circ.circ Â v).map tq = MatrixVectorNTT (rows Â) (v.map tq) :=
  ⟨addNTT .., multiplyNTT .., scalarVectorNTT .., matrixVectorNTT ..⟩

end Agree.Fips204
