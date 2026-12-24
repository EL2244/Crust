import Games.N000010.Cpa
import Games.N000010.Range
import Games.VCVio.Cpa
import Games.VCVio.Rational
/-! The single-party games of note 000010 in VCVio's terms. The answers of the oracle are uniform on a list of all values of a finite type. -/
open OracleSpec References.Oracle Games.Rational
namespace Games.N000010
noncomputable local instance (priority := high) sameAs {α : Type} : DecidableEq α := fun a b => Classical.propDecidable (a = b)

section
variable {In HX : Type} {n : ℕ} [NeZero n] (ι : Fin n → ℕ) (gen : Skel.Dist (ℤ × ℤ × ℤ)) (enc : ℕ × ℕ → In → HX)
  (k₀ : (ℕ × ℕ) × ℤ × ℤ × ℤ) (s₀ : ℕ)

/-- RSA-FDH, whose hash values the note types as numbers: with values uniform on a list of `n` numbers, every forger of the note is an
adversary of VCVio with at least its success. -/
theorem rsa_toVCVio (o₀ B) : ENNReal.ofReal (Frm.cma (Frm.Ev.fdh gen enc) (Frm.Ev.rsaVf enc) (List.ofFn ι) B : ℚ) ≤
    (⟨fun pk => VCVio.ofForger (toDice tag o₀ (along (Sum.map ι id) (B pk)))⟩ : ((rsaFdh ι gen enc).alg k₀ s₀).unforgeableAdv).advantage
      (romRuntime HX (Fin n)) := by
  rw [List.ofFn_eq_map, rsa_eq]
  exact euf_toVCVio _ k₀ s₀ _ (List.nodup_finRange n) List.mem_finRange o₀ _

/-- And the advantage of every adversary of VCVio is the success of a forger of the note, if the numbers are distinct. -/
theorem rsa_ofVCVio (hι : ι.Injective) (hg : gen.mass = 1) (A : ((rsaFdh ι gen enc).alg k₀ s₀).unforgeableAdv) :
    A.advantage (romRuntime HX (Fin n)) = .ofReal (Frm.cma (Frm.Ev.fdh gen enc) (Frm.Ev.rsaVf enc) (List.ofFn ι)
      fun pk => along (Sum.map ι.invFun id) (ofDice untag (VCVio.forger (A.main pk))) : ℚ) := by
  rw [List.ofFn_eq_map, rsa_eq, euf_ofVCVio _ k₀ s₀ _ (List.nodup_finRange n) List.mem_finRange (rsa_total ι hg enc)]
  simp only [along_back (ι := Sum.map ι id) (ρ := Sum.map ι.invFun (id : ℕ → ℕ))
    (by rintro (_ | _) <;> simp [Function.leftInverse_invFun hι _])]
end

variable {K Pb In Out HX HY : Type} [Fintype HY] [Nonempty HY]
  [∀ t : (hs fun _ : HX => HY).Domain, SampleableType ((hs fun _ : HX => HY).Range t)] (u : List HY) (hn : u.Nodup) (ha : ∀ y, y ∈ u)
include hn ha

section
variable (F : Frm.Alg K Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool) (k₀ : Pb × K) (s₀ : Out)

/-- VCVio's EUF-CMA advantage is `Frm.cma`, for every adversary of VCVio and every scheme whose coins do not stop the run. -/
theorem cma_ofVCVio (h : (scheme F vf).Total) (A : ((scheme F vf).alg k₀ s₀).unforgeableAdv) :
    A.advantage (romRuntime HX HY) = .ofReal (Frm.cma F vf u fun pk => ofDice untag (VCVio.forger (A.main pk)) : ℚ) :=
  cma_eq F vf u _ ▸ euf_ofVCVio _ k₀ s₀ u hn ha h A

/-- If the scheme stops under some keys, the advantage exceeds `Frm.cma` by at most the chance of such a key. -/
theorem cma_nearVCVio (hg : F.gen.mass = 1) (A : ((scheme F vf).alg k₀ s₀).unforgeableAdv) :
    let p : ℚ := Frm.cma F vf u fun pk => ofDice untag (VCVio.forger (A.main pk))
    A.advantage (romRuntime HX HY) ∈ Set.Icc (.ofReal p) (.ofReal p + .ofReal ((scheme F vf).stops u : ℚ)) := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary HY))
  have := cma_near_euf F vf u hu k₀ s₀ hg fun pk => VCVio.forger (A.main pk)
  rw [entry_eq u hu hn ha] at this
  rw [VCVio.euf_rom (alg_same _ k₀ s₀)]
  exact this

/-- Every forger of the note is an adversary of VCVio with at least its success. -/
theorem cma_toVCVio (o₀ : In × Out) (B) : ENNReal.ofReal (Frm.cma F vf u B : ℚ) ≤
    (⟨fun pk => VCVio.ofForger (toDice tag o₀ (B pk))⟩ : ((scheme F vf).alg k₀ s₀).unforgeableAdv).advantage (romRuntime HX HY) :=
  cma_eq F vf u B ▸ euf_toVCVio _ k₀ s₀ u hn ha o₀ B
end

/-- The encryption scheme of a key holder's algorithm, in VCVio. -/
def encAlg {C M : Type} (F : Frm.Alg K Pb C (Option M) HX HY) (enc : Pb → M → Prog HX HY C) (k₀ : Pb × K) (c₀ : C) :
    AsymmEncAlg (OracleComp (unifSpec + hs fun _ : HX => HY)) M Pb K C where
  keygen := VCVio.ofDice (toDice (fun _ => id) k₀ (.coin F.gen fun k => .ret (F.pub k, k)))
  encrypt p m := VCVio.ofDice (toDice (fun _ => id) c₀ (enc p m))
  decrypt k c := VCVio.ofDice (toDice (fun _ => id) none (F.eval k c))

/-- The advantage in `Frm.Sec.cca` is the IND-CCA advantage of an explicit adversary of VCVio. -/
theorem cca_toVCVio {C M : Type} (F : Frm.Alg K Pb C (Option M) HX HY) (enc : Pb → M → Prog HX HY C) (k₀ c₀)
    (he : ∀ p m, Rational.Total (enc p m)) (hd : ∀ k c, Rational.Total (F.eval k c)) (hg : F.gen.mass = 1) (m₀) (B : Pb → Guesser HX HY C M) :
    AsymmEncAlg.IND_CCA_Advantage (encAlg := encAlg F enc k₀ c₀) (romRuntime HX HY)
        ⟨_, fun p => VCVio.ofForger (first m₀ (B p) []), fun t c => VCVio.ofForger (t c)⟩ =
      |((Frm.Sec.cca F.pub enc).single F u B true - (Frm.Sec.cca F.pub enc).single F u B false : ℚ)| := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary HY))
  have e : VCVio.cipher (encAlg F enc k₀ c₀) = cipher F enc k₀ c₀ := by
    simp only [VCVio.cipher, encAlg, cipher, ← VCVio.dice_toDice, VCVio.toDice_ofDice]
  have h := fun b => cca_eq F enc k₀ c₀ u hu he hd b hg m₀ B
  have nn : ∀ b, (0 : ℝ) ≤ ((Frm.Sec.cca F.pub enc).single F u B b : ℚ) := fun b =>
    Rat.cast_nonneg.2 (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
  rw [entry_eq u hu hn ha] at h
  refine (VCVio.cca_rom _ _).trans ?_
  simp only [e, VCVio.forger_ofForger]
  erw [← h, ← h, ENNReal.toReal_ofReal (nn _), ENNReal.toReal_ofReal (nn _)]
  push_cast; rfl

/-- The advantage in `Frm.Sec.cpa` is the one-time IND-CPA advantage of an explicit adversary of VCVio. -/
theorem cpa_toVCVio {C M : Type} (F : Frm.Alg K Pb C (Option M) HX HY) (enc : Pb → M → Prog HX HY C) (k₀ c₀)
    (he : ∀ p m, Rational.Total (enc p m)) (hg : F.gen.mass = 1) (m₀) (B : Pb → Guesser HX HY C M) :
    AsymmEncAlg.IND_CPA_OneTime_biasAdvantage (encAlg F enc k₀ c₀) (romRuntime HX HY)
        ⟨_, fun p => VCVio.ofDice (before m₀ (B p)), fun t c => VCVio.ofDice (t c)⟩ =
      |((Frm.Sec.cpa F.pub enc).single F u B true - (Frm.Sec.cpa F.pub enc).single F u B false : ℚ)| := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary HY))
  have e : VCVio.cipher (encAlg F enc k₀ c₀) = cipher F enc k₀ c₀ := by
    simp only [VCVio.cipher, encAlg, cipher, ← VCVio.dice_toDice, VCVio.toDice_ofDice]
  obtain ⟨r, h⟩ := cpa_eq F enc k₀ c₀ u hu he hg m₀ B
  have nn : ∀ b, (0 : ℝ) ≤ ((Frm.Sec.cpa F.pub enc).single F u B b : ℚ) := fun b =>
    Rat.cast_nonneg.2 (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
  rw [entry_eq u hu hn ha] at h
  have fin : r ≠ ⊤ := (ENNReal.add_ne_top.1 (h true ▸ ENNReal.ofReal_ne_top)).2
  have h' := fun b => (ENNReal.toReal_ofReal (nn b)).symm.trans ((congrArg ENNReal.toReal (h b)).trans (ENNReal.toReal_add (PMF.apply_ne_top _ _) fin))
  refine (VCVio.cpa_rom _ _).trans ?_
  simp only [e, ← VCVio.dice_toDice, VCVio.toDice_ofDice]
  push_cast
  rw [h', h', add_sub_add_right_eq_sub]

variable {X Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y] (S : Frm.Sig.Sigma K X Y In HX HY) (k₀ : Y × X) (s₀ : Y × X)

/-- The same for `Frm.Sig.ko` and VCVio's EUF-NMA experiment. -/
theorem ko_toVCVio (o₀) (B) : ENNReal.ofReal (Frm.Sig.ko S u B : ℚ) ≤
    (⟨fun y => VCVio.ofDice (toDice (fun _ => id) o₀ (B y))⟩ : ((sigma S).alg k₀ s₀).eufNmaAdv).advantage (romRuntime HX HY) :=
  ko_eq u S B ▸ nma_toVCVio _ k₀ s₀ u hn ha o₀ B

theorem ko_ofVCVio (h : (sigma S).Total) (A : ((sigma S).alg k₀ s₀).eufNmaAdv) :
    A.advantage (romRuntime HX HY) = .ofReal (Frm.Sig.ko S u fun y => ofDice (fun _ => some) (VCVio.toDice (A.main y)) : ℚ) :=
  ko_eq u S _ ▸ nma_ofVCVio _ k₀ s₀ u hn ha h A

end Games.N000010
