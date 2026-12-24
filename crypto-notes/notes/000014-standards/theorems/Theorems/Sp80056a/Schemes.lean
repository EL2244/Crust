import Theorems.Sp80056a.ECC
import Theorems.Sp80056a.FFC

/-! Section 6: with valid domain parameters and matching key pairs, both parties derive the same keying material,
whichever method of validation each uses. In the Diffie-Hellman schemes no error occurs before the key derivation. -/
namespace Standards.Sp80056a
variable {L : ℕ} (KDM : KeyDerivation L) (KDM' : Bits → KeyDerivation L)

section
variable {D : FFC} [D.Valid] (m m' : D.Method) {sU sV eU eV : D.KeyPair}

/-- Table 9. -/
theorem dhHybrid1.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) (heV : eV.Matches) :
    dhHybrid1 KDM D m sU.x sV.y eU (some eV.y.val) =
      dhHybrid1 KDM D m' sV.x sU.y eV (some eU.y.val) := by
  simp only [dhHybrid1, FFC.Method.validate_matches _ heU, FFC.Method.validate_matches _ heV,
    FFC.DH_comm hsU hsV, FFC.DH_comm heU heV, Option.bind_eq_bind, Option.bind_some]

/-- Table 11. -/
theorem MQV2.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) (heV : eV.Matches) :
    MQV2 KDM D m sU.x sV.y eU (some eV.y.val) =
      MQV2 KDM D m' sV.x sU.y eV (some eU.y.val) := by
  simp only [MQV2, FFC.MQV.MQV2, FFC.Method.validate_matches _ heU, FFC.Method.validate_matches _ heV,
    FFC.MQV_comm hsU hsV heU heV, Option.bind_eq_bind, Option.bind_some]

/-- Table 13. -/
theorem dhEphem.agree (heU : eU.Matches) (heV : eV.Matches) :
    dhEphem KDM D m eU (some eV.y.val) =
      dhEphem KDM D m' eV (some eU.y.val) := by
  simp only [dhEphem, FFC.Method.validate_matches _ heU, FFC.Method.validate_matches _ heV,
    FFC.DH_comm heU heV, Option.bind_eq_bind, Option.bind_some]

/-- Table 15. -/
theorem dhHybridOneFlow.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) :
    dhHybridOneFlow.U KDM D sU.x sV.y eU =
      dhHybridOneFlow.V KDM D m sV.x sU.y (some eU.y.val) := by
  simp only [U, V, FFC.Method.validate_matches _ heU, FFC.DH_comm hsU hsV, FFC.DH_comm heU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Table 17. -/
theorem MQV1.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) :
    MQV1.U KDM D sU.x sV.y eU =
      MQV1.V KDM D m sV sU.y (some eU.y.val) := by
  simp only [U, V, FFC.MQV.MQV1U, FFC.MQV.MQV1V, FFC.Method.validate_matches _ heU,
    FFC.MQV_comm hsU hsV heU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Table 19. -/
theorem dhOneFlow.agree (hsV : sV.Matches) (heU : eU.Matches) :
    dhOneFlow.U KDM D sV.y eU =
      dhOneFlow.V KDM D m sV.x (some eU.y.val) := by
  simp only [U, V, FFC.Method.validate_matches _ heU, FFC.DH_comm heU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Table 21. -/
theorem dhStatic.agree (NonceU : Bits) (hsU : sU.Matches) (hsV : sV.Matches) :
    dhStatic.U KDM' D sU.x sV.y NonceU =
      dhStatic.V KDM' D sV.x sU.y (some NonceU) := by
  simp only [U, V, FFC.DH_comm hsU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Tables 9, 13, 15, 19 and 21. -/
theorem FFC.no_error (NonceU : Bits) (hsV : sV.Matches) (heV : eV.Matches) :
    let Z (A B : D.KeyPair) := D.byteString (D.g ^ (A.x.val * B.x.val))
    dhHybrid1 KDM D m sU.x sV.y eU (some eV.y.val) = KDM (Z eU eV ++ Z sU sV) ∧
    dhEphem KDM D m eU (some eV.y.val) = KDM (Z eU eV) ∧
    dhHybridOneFlow.U KDM D sU.x sV.y eU = KDM (Z eU sV ++ Z sU sV) ∧
    dhOneFlow.U KDM D sV.y eU = KDM (Z eU sV) ∧
    dhStatic.U KDM' D sU.x sV.y NonceU = KDM' NonceU (Z sU sV) := by
  simp [dhHybrid1, dhEphem, dhHybridOneFlow.U, dhOneFlow.U, dhStatic.U, FFC.Method.validate_matches _ heV,
    FFC.DH_matches _ hsV, FFC.DH_matches _ heV]
end

section
variable {K : Fq} {D : Domain K} [K.Valid] [D.Valid] (m m' : ECC.Method D) {sU sV eU eV : ECC.KeyPair D}

/-- Table 10. -/
theorem fullUnified.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) (heV : eV.Matches) :
    fullUnified KDM D m sU.d sV.Q eU (some (Point.val (some eV.Q))) =
      fullUnified KDM D m' sV.d sU.Q eV (some (Point.val (some eU.Q))) := by
  simp only [fullUnified, ECC.Method.validate_matches _ heU, ECC.Method.validate_matches _ heV,
    ECC.CDH_comm hsU hsV, ECC.CDH_comm heU heV, Option.bind_eq_bind, Option.bind_some]

/-- Table 12. -/
theorem fullMQV.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) (heV : eV.Matches) :
    fullMQV KDM D m sU.d sV.Q eU (some (Point.val (some eV.Q))) =
      fullMQV KDM D m' sV.d sU.Q eV (some (Point.val (some eU.Q))) := by
  simp only [fullMQV, ECC.MQV.full, ECC.Method.validate_matches _ heU, ECC.Method.validate_matches _ heV,
    ECC.MQV_comm hsU hsV heU heV, Option.bind_eq_bind, Option.bind_some]

/-- Table 14. -/
theorem ephemeralUnified.agree (heU : eU.Matches) (heV : eV.Matches) :
    ephemeralUnified KDM D m eU (some (Point.val (some eV.Q))) =
      ephemeralUnified KDM D m' eV (some (Point.val (some eU.Q))) := by
  simp only [ephemeralUnified, ECC.Method.validate_matches _ heU, ECC.Method.validate_matches _ heV,
    ECC.CDH_comm heU heV, Option.bind_eq_bind, Option.bind_some]

/-- Table 16. -/
theorem onePassUnified.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) :
    onePassUnified.U KDM D sU.d sV.Q eU =
      onePassUnified.V KDM D m sV.d sU.Q (some (Point.val (some eU.Q))) := by
  simp only [U, V, ECC.Method.validate_matches _ heU, ECC.CDH_comm hsU hsV, ECC.CDH_comm heU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Table 18. -/
theorem onePassMQV.agree (hsU : sU.Matches) (hsV : sV.Matches) (heU : eU.Matches) :
    onePassMQV.U KDM D sU.d sV.Q eU =
      onePassMQV.V KDM D m sV sU.Q (some (Point.val (some eU.Q))) := by
  simp only [U, V, ECC.MQV.onePassU, ECC.MQV.onePassV, ECC.Method.validate_matches _ heU,
    ECC.MQV_comm hsU hsV heU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Table 20. -/
theorem onePassDH.agree (hsV : sV.Matches) (heU : eU.Matches) :
    onePassDH.U KDM D sV.Q eU =
      onePassDH.V KDM D m sV.d (some (Point.val (some eU.Q))) := by
  simp only [U, V, ECC.Method.validate_matches _ heU, ECC.CDH_comm heU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Table 22. -/
theorem staticUnified.agree (NonceU : Bits) (hsU : sU.Matches) (hsV : sV.Matches) :
    staticUnified.U KDM' D sU.d sV.Q NonceU =
      staticUnified.V KDM' D sV.d sU.Q (some NonceU) := by
  simp only [U, V, ECC.CDH_comm hsU hsV, Option.bind_eq_bind, Option.bind_some]

/-- Tables 10, 14, 16, 20 and 22. -/
theorem ECC.no_error (hn : ¬D.n ∣ D.h) (NonceU : Bits) (hsV : sV.Matches) (heV : eV.Matches) : ∃ Zee Zes Zss,
    (CDH D eU.d eV.Q = some Zee ∧ CDH D eU.d sV.Q = some Zes ∧ CDH D sU.d sV.Q = some Zss) ∧
    fullUnified KDM D m sU.d sV.Q eU (some (Point.val (some eV.Q))) = KDM (Zee ++ Zss) ∧
    ephemeralUnified KDM D m eU (some (Point.val (some eV.Q))) = KDM Zee ∧
    onePassUnified.U KDM D sU.d sV.Q eU = KDM (Zes ++ Zss) ∧
    onePassDH.U KDM D sV.Q eU = KDM Zes ∧
    staticUnified.U KDM' D sU.d sV.Q NonceU = KDM' NonceU Zss := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (CDH_ne_none hn eU.d heV)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (CDH_ne_none hn eU.d hsV)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (CDH_ne_none hn sU.d hsV)
  exact ⟨a, b, c, ⟨ha, hb, hc⟩, by simp [fullUnified, ephemeralUnified, onePassUnified.U, onePassDH.U, staticUnified.U,
    ECC.Method.validate_matches _ heV, ha, hb, hc]⟩
end

end Standards.Sp80056a
