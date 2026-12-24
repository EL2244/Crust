import EarlyWarning.Definitions.Exchange
import EarlyWarning.Background.RandomCode
import EarlyWarning.Programs.Words

/-! # The parameters of the exchange, and the sizes of its data -/

namespace EarlyWarning

theorem J_eq : J = 15 := J_def
theorem M_eq : M = 757 := M_def
theorem K_eq : K = 16 := K_def

instance : IsModulus q := ⟨by norm_num [q_eq], by norm_num [q_eq]⟩
instance : IsModulus k := ⟨by norm_num [k_eq], by norm_num [k_eq]⟩
instance : IsModulus M := ⟨by norm_num [M_eq], by norm_num [M_eq]⟩

/-- An input of the hash function `F`. -/
abbrev HashInput := PublicKey × Body × Secret

theorem size_publicKey : size PublicKey = 491536 := by
  simp only [size_prod, size_fun, size_fin, size_zmod, Fintype.card_fin]
  norm_num [J_eq, k_eq]

theorem size_body : size Body = 491745 := by
  simp only [size_prod, size_fun, size_zmod, Fintype.card_fin]
  norm_num [J_eq, k_eq]

theorem size_secret : size Secret = 16 := by rw [size_fun, size_zmod, Fintype.card_fin, K_eq]

theorem size_ciphertext : size Ciphertext = 491777 := by
  rw [size_prod, size_body, size_fun, size_fin, Fintype.card_fin]

theorem size_hashInput : size HashInput = 983297 := by rw [size_prod, size_publicKey, size_prod, size_body, size_secret]

end EarlyWarning
