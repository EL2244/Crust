import Gen.Others
import Witness.CodeText

namespace HashToGroup.Code.Text
open Standards Sp800186 Vectors

set_option Elab.async false

theorem derive_b_384 : derive384.head?.any fun r => compresses B384 (meaning B384 P384.p) "derive_b_affine" r.1 r.2.2.2 := by
  rw [quick]; decide +kernel

theorem derive_c_384 : derive384.head?.any fun r => compresses B384 (meaning B384 P384.p) "derive_c_affine" r.1 r.2.2.2 := by
  rw [quick]; decide +kernel

theorem fourth_root_384 : fourthRoot384.head?.any fun r => compresses B384 (meaning B384 P384.p) "fourth_root_forward_affine" r.1 r.2 := by
  rw [quick]; decide +kernel

theorem sswu_384 : Others.rfc9380_384.head?.any fun r => gives B384 (meaning B384 P384.p) "sswu_hash_affine" r.1 r.2 := by
  rw [quick]; decide +kernel

theorem derive_b_521 : derive521.head?.any fun r => compresses B521 (meaning B521 P521.p) "derive_b_affine" r.1 r.2.2.2 := by
  rw [quick]; decide +kernel

theorem derive_c_521 : derive521.head?.any fun r => compresses B521 (meaning B521 P521.p) "derive_c_affine" r.1 r.2.2.2 := by
  rw [quick]; decide +kernel

theorem fourth_root_521 : fourthRoot521.head?.any fun r => compresses B521 (meaning B521 P521.p) "fourth_root_forward_affine" r.1 r.2 := by
  rw [quick]; decide +kernel

theorem sswu_521 : Others.rfc9380_521.head?.any fun r => gives B521 (meaning B521 P521.p) "sswu_hash_affine" r.1 r.2 := by
  rw [quick]; decide +kernel

theorem lanes_384 : derive384.head?.any fun r => compresses B384Lanes (meaning B384Lanes P384.p) "derive_b_affine" r.1 r.2.2.2 := by
  rw [quick]; decide +kernel

theorem lanes_521 : derive521.head?.any fun r => compresses B521Lanes (meaning B521Lanes P521.p) "derive_b_affine" r.1 r.2.2.2 := by
  rw [quick]; decide +kernel

end HashToGroup.Code.Text
