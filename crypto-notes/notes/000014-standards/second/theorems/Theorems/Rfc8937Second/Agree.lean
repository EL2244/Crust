import Standards.Rfc8937
import Theorems.Rfc8937Second

/-! The two texts of RFC 8937 agree. -/
namespace Standards.Rfc8937Second.Agree
open Rfc8937 (Wrapper Invocation)
variable {SK Message : Type} (W : Wrapper SK Message)

/-- The first text has `Sig` and `H` in one structure with `Extract` and `Expand`. -/
def kdf : KDF W.H.L W.L := ⟨W.Extract, W.Takes, W.Expand⟩

theorem exists_wrapper {L} (H : Hash) (Sig : SK → Message → Bytes) (F : KDF H.L L) :
    ∃ W : Wrapper SK Message, W.H = H ∧ W.Sig = Sig ∧ W.L = L ∧ kdf W ≍ F :=
  ⟨⟨Sig, H, L, F.Extract, F.Takes, F.Expand⟩, rfl, rfl, rfl, .rfl⟩

/-- An invocation is a request with a draw. -/
def invocation : Request (kdf W) × RBG W.L ≃ Invocation W where
  toFun c := ⟨c.2, c.1.tag2, c.1.n, c.1.taken, c.1.bounded⟩
  invFun c := (⟨c.tag2, c.n, c.bounded, c.takes⟩, c.G)

theorem G' (sk tag1) (r : Request (kdf W)) (G h) :
    G' W.H W.Sig (kdf W) sk tag1 r G h = W.G' sk tag1 G r.tag2 r.n ⟨h, r.taken⟩ r.bounded := rfl

theorem HKDF (Sig : SK → Message → Bytes) (H Hash : Hash) (h) : HKDF Hash H.L h = kdf (.HKDF Sig H Hash h) := rfl

theorem TLS (Sig : SK → Message → Bytes) (H Hash : Hash) (hM sk tag1) (r : Request (Rfc8937Second.HKDF Hash H.L hM))
    (G h) : Rfc8937Second.G' H Sig _ sk tag1 r G h =
      Rfc8937.TLS.G' Sig H Hash sk tag1 G r.tag2 r.n ⟨h, hM, r.taken⟩ r.bounded := rfl

def use {L} : Use SK Message L ≃ Rfc8937.Use SK Message L where
  toFun u := ⟨u.G, u.tag1, u.sk, u.tag2⟩
  invFun u := ⟨u.G, u.tag1, u.sk, u.tag2⟩

theorem nonce {L} (run : List (Use SK Message L)) : Nonce run ↔ Rfc8937.Nonces (run.map use) := by
  simp [Nonce, List.pairwise_map, use]

theorem apart {L} (run run' : List (Use SK Message L)) :
    ApartInPair run run' ↔ Rfc8937.Apart (run.map use) (run'.map use) := by
  simp only [ApartInPair, Rfc8937.Apart, List.forall_mem_map]; rfl

/-- The first text asks here that the tags are nonces. -/
theorem concatenated (sk tag1) (calls : List (Request (kdf W) × RBG W.L)) (h unique) :
    concatenated _ (salt W.H W.Sig sk tag1 h) calls = W.concatenated sk tag1 (calls.map (invocation W)) h unique := by
  simp only [Rfc8937Second.concatenated, Wrapper.concatenated, List.mapM_map]
  congr 2; ext1 ⟨r, _ | g⟩ <;> rfl

end Standards.Rfc8937Second.Agree
