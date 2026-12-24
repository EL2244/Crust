import Standards.Fips204.Lemmas
import Words.Ball
import HintDecompose
/-! The relation R against the verifier of FIPS 204, for the parameter sets with γ₂ = (q - 1) / 32. -/
namespace HiddenSigRelation
open Standards Standards.Fips204 Words.Ball
variable [P : ParameterSet] (hγ : γ₂ = (q - 1) / 32)

example : ML_DSA_65.γ₂ = (q - 1) / 32 ∧ ML_DSA_87.γ₂ = (q - 1) / 32 := ⟨rfl, rfl⟩

/-- An expanded key. -/
structure Expanded where
  tr : 𝔹 64
  Â : Vector (Vector Tq ℓ) k
  t₁ : Vector R k

/-- Exp(pk), if ExpandA ends. -/
def expand (pk : PublicKey) : IfEnds Expanded :=
  (ExpandA (pkDecode pk).1).map fun Â => ⟨H pk 64, Â, (pkDecode pk).2⟩

/-- r = A z - 2^d c t₁. -/
def Expanded.r (x : Expanded) (z : Vector R ℓ) (c : R) : Vector Rq k :=
  (MatrixVectorNTT x.Â ((cast z).map NTT) -
    ScalarVectorNTT (NTT c.cast) ((cast (x.t₁.map (·.map (· * 2 ^ d)))).map NTT)).map NTTinv

/-- The hint bits that E encodes. -/
def big (E : Vector R k) : Vector R₂ k := E.map (·.map fun e => decide (e > 4190208 ∨ e < -4190208))

/-- c~ = H(μ || w1Encode(w₁)), with μ = H(tr || M') and w₁ = (-E) mod 16. -/
def challenge (x : Expanded) (M' : Bits) (E : Vector R k) : 𝔹 (lam / 4) :=
  H (H.bits (BytesToBits x.tr ++ M') 64 ++ w1Encode (E.map (·.map fun e => -e % 16))
    fun i j => by simp [hγ, q]; omega) (lam / 4)

/-- The integers E of a hint and a vector r. -/
def integers (h : Vector R₂ k) (r : Vector Rq k) : Vector R k := .ofFn fun i => .ofFn fun j => toE h[i][j] r[i][j].val

/-- The relation R on (z, E), where n bytes of the stream follow the eight bytes of signs. -/
def R (n : Nat) (x : Expanded) (M' : Bits) (z : Vector R ℓ) (E : Vector R k) : Prop :=
  (∀ (i : Fin k) (j : Fin 256), -qq < E[i][j] ∧ E[i][j] ≤ qq) ∧ ones (big E) ≤ ω ∧ ‖z‖∞ < γ₁ - β ∧
  ∃ c, capped n (challenge hγ x M' E) = some c ∧
    ∀ (i : Fin k) (j : Fin 256), (16 * ((x.r z c)[i][j].val : Int) - E[i][j]) % qq = 0

/-- The verifier's test, once key and signature are decoded. -/
theorem verify_iff {pk x M' σ ct z h} (e : expand pk = some x) (dec : sigDecode σ = (ct, z, some h)) :
    ML_DSA.Verify_internal pk M' σ = some true ↔ ∃ c, SampleInBall ct = some c ∧ ‖z‖∞ < γ₁ - β ∧
      ct = challenge hγ x M' (integers h (x.r z c)) := by
  obtain ⟨Â, hA, rfl⟩ := Option.map_eq_some_iff.1 e
  have w (r) : UseHint.vec h r = (integers h r).map (·.map fun e => -e % 16) := by
    ext i hi j hj
    simp only [UseHint.vec, integers, Vector.getElem_map, Vector.getElem_ofFn, Words.Rounding.UseHint_eq hγ]
    exact (toE_spec _ _ 0).2
  simp only [ML_DSA.Verify_internal, ML_DSA.Verify_μ, dec, hA, w, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, decide_eq_true_eq]
  rfl

/-- (KF) for R. -/
theorem R_sound {n pk x M' z E} (e : expand pk = some x) (h : R hγ n x M' z E) :
    ∃ ok, ML_DSA.Verify_internal pk M' (sigEncode (challenge hγ x M' E) z (big E) ok) = some true := by
  obtain ⟨hE, hw, hz, c, hc, hr⟩ := h
  refine ⟨⟨fun i j => ?_, hw⟩, (verify_iff hγ e (sigDecode_sigEncode ..)).2 ⟨c, of_capped hc, hz, congrArg _ ?_⟩⟩
  · have : z[i][j].natAbs ≤ _ := Nat.le_trans (le_norm z[i] j) (le_norm z i)
    omega
  · ext i hi j hj
    simp only [integers, Vector.getElem_ofFn]
    exact (toE_spec ..).1.2 ⟨(hE ⟨i, hi⟩ ⟨j, hj⟩).1, (hE ⟨i, hi⟩ ⟨j, hj⟩).2, hr ⟨i, hi⟩ ⟨j, hj⟩, by simp [big]⟩

/-- (KC) for R: if the verifier accepts, the decoded z and the integers toE are a witness for every n within which
the sampler stops. -/
theorem R_complete {pk M' σ} (v : ML_DSA.Verify_internal pk M' σ = some true) :
    ∃ x ct z h c, expand pk = some x ∧ sigDecode σ = (ct, z, some h) ∧ SampleInBall ct = some c ∧
      ∀ n, capped n ct = some c → R hγ n x M' z (integers h (x.r z c)) := by
  obtain ⟨ct, z, h, dec⟩ : ∃ ct z h, sigDecode σ = (ct, z, h) := ⟨_, _, _, rfl⟩
  obtain _ | h := h
  · simp [ML_DSA.Verify_internal, ML_DSA.Verify_μ, dec] at v
  obtain ⟨x, e⟩ : ∃ x, expand pk = some x := by
    cases hA : ExpandA (pkDecode pk).1
    · simp [ML_DSA.Verify_internal, ML_DSA.Verify_μ, dec, hA] at v
    · exact ⟨_, by rw [expand, hA]; rfl⟩
  obtain ⟨c, hc, hz, hH⟩ := (verify_iff hγ e dec).1 v
  have sp (i : Fin k) (j : Fin 256) := (toE_spec h[i][j] (x.r z c)[i][j].val _).1.1 rfl
  have hb : big (integers h (x.r z c)) = h := by
    ext i hi j hj
    simp only [big, integers, Vector.getElem_map, Vector.getElem_ofFn]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (sp ⟨i, hi⟩ ⟨j, hj⟩).2.2.2.symm
  refine ⟨x, ct, z, h, c, e, dec, hc, fun n hn => ⟨fun i j => ?_, ?_, hz, c, hH ▸ hn, fun i j => ?_⟩⟩
  · simp only [integers, Fin.getElem_fin, Vector.getElem_ofFn]; exact ⟨(sp i j).1, (sp i j).2.1⟩
  · rw [hb]; exact (sigEncode_sigDecode dec).1.2
  · simp only [integers, Fin.getElem_fin, Vector.getElem_ofFn]; exact (sp i j).2.2.1

end HiddenSigRelation
#print axioms HiddenSigRelation.R_sound
#print axioms HiddenSigRelation.R_complete
