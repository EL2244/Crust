import Theorems.Sp800133.Entropy
import Theorems.Sp80090b.Table2

/-! Table 1, Appendices B, E and F, and the min-entropy of SP 800-133. -/
namespace Standards.Sp80090b
open Sp80090a
variable (H : ApprovedHash) (E : BlockCipher) (h : IsAES E)

theorem table1 (bits K hK) (Key : Vector Bool E.keylen) :
    [Vetted.HMAC H bits K hK, Vetted.CMAC E Key h, Vetted.CBC_MAC E Key h, Vetted.Hash H, Vetted.Hash_df H,
      Vetted.Block_Cipher_df E h].map (fun C => (C.nw, C.n_out)) =
    [(H.outlen, H.outlen), (128, 128), (128, 128), (H.outlen, H.outlen), (H.outlen, H.outlen), (E.keylen, E.keylen)] := by
  simp [Vetted.HMAC, Vetted.CMAC, Vetted.CBC_MAC, Vetted.Hash, Vetted.Hash_df, Vetted.Block_Cipher_df,
    Vetted.Block_Cipher_df.returning, h.blocklen]

/-- CBC-MAC is the function `BCC` of SP 800-90A. -/
theorem CBC_MAC_eq_BCC (Key X h) : CBC_MAC E Key X h = BCC E Key X h.2 := rfl

/-- The example of Appendix B. -/
def glossaryExample (x : Bits) (h : len(x) < 2 ^ 64) : Vector Bool 162 := Fips180.SHA1 x h ++ #v[false, true]

/-- The output depends on 160 bits only. -/
theorem glossaryExample_width :
    ∃ g : Vector Bool 160 → Vector Bool 162, ∀ x h, glossaryExample x h = g (Fips180.SHA1 x h) :=
  ⟨(· ++ #v[false, true]), fun _ _ => rfl⟩

/-- The example of Appendix E. -/
def F (X : Bits) (h : len(X) < 2 ^ 64) : Vector Bool 128 :=
  -- 1.
  let h₁ : Bits := MSB 64 (Fips180.SHA256 X h)
  -- 2.
  MSB 128 (Fips180.SHA256 (h₁ ++ h₁) (by simp [h₁]))

/-- The output depends on 64 bits only. -/
theorem F_width : ∃ g : Vector Bool 64 → Vector Bool 128, ∀ X h, F X h = g (MSB 64 (Fips180.SHA256 X h)) :=
  ⟨fun h₁ => MSB 128 (Fips180.SHA256 (h₁.toList ++ h₁.toList) (by simp)), fun _ _ => rfl⟩

theorem minEntropy_eq_Sp800133 {k : ℕ} (p : PMF (Fin k)) (h) :
    minEntropy (List.ofFn fun i => (p i).toReal) h = Sp800133.minEntropy p := by
  have ⟨a, b⟩ := (List.min_eq_iff _).1 (show minEntropy _ h = _ from rfl)
  simp only [List.map_ofFn, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at a b
  refine ((Sp800133.minEntropy_isGreatest p).unique ⟨fun x _ => b x, fun m hm => ?_⟩).symm
  obtain ⟨x, e⟩ := a
  exact e ▸ hm x fun e => by simpa [e] using h.2 _ (List.mem_ofFn.2 ⟨x, rfl⟩)

end Standards.Sp80090b
