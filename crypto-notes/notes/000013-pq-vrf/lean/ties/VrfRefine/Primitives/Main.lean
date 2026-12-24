import VrfRefine.Primitives.Proof.Shake8
import VrfRefine.Primitives.Proof.Shake
import VrfRefine.Primitives.Proof.Aes
import VrfRefine.Primitives.Proof.AesVectors
import VrfRefine.Primitives.Proof.Field
import VrfRefine.Primitives.Proof.AsconVector
import VrfRefine.Primitives.Proof.Sizes
/-! # The crate vrf-primitives: top theorems -/
namespace VrfRefine.Primitives
theorem shake_refines : Shake := shake
theorem shake8_refines : Shake8 := shake8
theorem aes_refines : Aes := aesAll
theorem aes_vectors : AesVectors := aesVectors
theorem field_refines : Field := fieldAll
theorem ascon_refines : Ascon := asconAll
theorem ascon_vector : AsconVector := asconVector
theorem constants_fixed : Constants := constants
theorem sizes_refused : Refuses := refuses
theorem clones_copy : Clones := clones
end VrfRefine.Primitives
