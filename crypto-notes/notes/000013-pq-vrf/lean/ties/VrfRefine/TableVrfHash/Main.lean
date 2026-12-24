import VrfRefine.TableVrfHash.Proof.Joins
import Vrf.Hash.ChainTree.Proof.Bytes
import Vrf.Hash.Lottery.Proof.Fixed
namespace VrfRefine.TableVrfHash
open Aeneas.Std.WP
theorem compresses : Compresses := ⟨single_standard, lanes_spec⟩
theorem digests : Digests := fun m => spec_bind (new_spec one) fun _ h =>
  spec_mono (finish_with_spec h (by simp) m) fun _ h => by simpa [one_map] using h ()
theorem joins : Joins := ⟨sha256_length, computes⟩
theorem separates : Separates := ⟨Vrf.Hash.separated, Vrf.Hash.Lottery.encoded⟩
end VrfRefine.TableVrfHash
