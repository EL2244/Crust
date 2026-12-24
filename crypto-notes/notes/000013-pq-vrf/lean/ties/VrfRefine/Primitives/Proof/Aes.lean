import VrfRefine.Primitives.Proof.AesKeys
import VrfRefine.Primitives.Proof.AesPortable
/-! # AES: all claims -/
namespace VrfRefine.Primitives
open AesProof
theorem aesAll : Aes where
  portable := portable
  key128 _ _ _ k hI := key128_spec hI k
  key256 _ _ _ low high hI := key256_spec hI low high
  parallel _ _ _ _ _ _ _ x hI h hN := parallel_spec hI h x hN
  encrypt _ _ _ _ _ _ x hI h := encrypt_spec hI h x
  counters _ _ _ _ _ _ x hI h := counters_spec hI h x
  fill _ _ _ _ _ _ x out hI h := fill_spec hI h x out
end VrfRefine.Primitives
