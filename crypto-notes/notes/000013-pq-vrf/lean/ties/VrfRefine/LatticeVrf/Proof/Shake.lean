import VrfRefine.LatticeVrf.Statement.Shake
import VrfRefine.Primitives.Steps
import Vrf.Lattice.Proof.Bytes.Hash
/-! # The hash module -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust Vrf.Lattice VrfRefine.Primitives Fips204.Keccak lattice_vrf_hash Aeneas.Std.WP
theorem sponge_spec (tag : U8) : hash.sponge tag ⦃ x => Took x 168 (xofIn cat1 (byte tag) []) ⦄ := by
  unfold hash.sponge
  step as ⟨x, hx⟩; step as ⟨s, hs⟩
  step with with_spec x s hx as ⟨y, hy⟩
  step as ⟨t, ht⟩
  refine spec_mono (with_spec y t hy) fun z hz => ?_
  convert hz using 1
  simp [hs, ht, hash.NAME, hash.CATEGORY, Array.make, xofIn, bytes]
  decide
theorem toLE_eq (n a : ℕ) : toLE n a = Rust.le n a := List.ext_getElem (by simp [toLE]) fun i _ _ => by simp [toLE, Rust.le]
def shakeViews : Views crate shake where
  At s f i := ∃ M, f = shake M ∧ Gives s (shake128 M) i
  Keyed h pk := Took h 168 (xofIn cat1 3 pk)
  Given h pk x := Took h 168 (xofIn cat1 3 (pk ++ toLE 8 x.1.length ++ x.1))
  xof tag data := by
    show hash.xof tag data ⦃ _ ⦄
    unfold hash.xof
    step with sponge_spec tag as ⟨x, hx⟩
    step with with_spec x data hx as ⟨y, hy⟩
    step with finish_spec y hy as ⟨s, hs⟩
    exact ⟨_, by simp [xofIn], hs⟩
  keyHash pk := by
    show hash.KeyHash.new pk ⦃ _ ⦄
    unfold hash.KeyHash.new
    step with sponge_spec hash.KEYED as ⟨x, hx⟩
    step with with_spec x pk hx as ⟨y, hy⟩
    convert hy using 1
    simp [xofIn, hash.KEYED]; rfl
  withInput h pk x hh := by
    show hash.KeyHash.with_input h x ⦃ _ ⦄
    unfold hash.KeyHash.with_input
    step as ⟨n, hn⟩; step as ⟨l, hl⟩; step as ⟨c, hc⟩; step as ⟨s, hs⟩
    step with with_spec c s (hc ▸ hh) as ⟨y, hy⟩
    step with with_spec y x hy as ⟨z, hz⟩
    convert hz using 1
    rw [hs, to_slice_val, hl, show bytes (List.map UScalar.mk n.bv.toLEBytes) = Rust.le 8 n.val from toLE_bytes 8 n.bv, hn, usize_cast_u64]
    simp [xofIn, input, toLE_eq]
  stream h pk x tag data hh := by
    show hash.InputHash.stream h tag data ⦃ _ ⦄
    unfold hash.InputHash.stream
    step as ⟨c, hc⟩; step as ⟨s, hs⟩
    step with with_spec c s (hc ▸ hh) as ⟨y, hy⟩
    step with with_spec y data hy as ⟨z, hz⟩
    step with finish_spec z hz as ⟨t, ht⟩
    exact ⟨_, by simp [hashIn, xofIn, hs, Array.make], ht⟩
  fill := by
    rintro s _ i out ⟨M, rfl, hs⟩ hi
    show hash.Stream.fill s out ⦃ _ ⦄
    unfold hash.Stream.fill
    step with squeeze_spec s out hs as ⟨t, y, _, hy, ht⟩
    refine ⟨⟨M, rfl, ht⟩, hy.trans (congrArg List.ofFn (funext fun k => ?_))⟩
    rw [dif_pos (show i + k.val < cat1.stream from (by omega : i + k.val < 2 ^ 21))]; rfl
theorem joins : Joins := ⟨⟨shakeViews⟩, fun _ => rfl⟩
theorem separates : Separates := ⟨fun _ _ _ _ => xofIn_inj.1, fun _ _ _ _ _ _ _ _ h => (hashIn_inj h).1, fun t ht _ _ _ _ _ =>
  xofIn_ne_hashIn (by
    simp only [lattice_vrf.hash.SHARED_MATRIX, lattice_vrf.hash.SECRETS, lattice_vrf.hash.BINDING_MATRIX, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide), by
  simp only [lattice_vrf.hash.SHARED_MATRIX, lattice_vrf.hash.SECRETS, lattice_vrf.hash.BINDING_MATRIX]; decide, by
  simp only [lattice_vrf.hash.INPUT, lattice_vrf.hash.CHALLENGE, lattice_vrf.hash.OUTPUT, lattice_vrf.hash.COINS]; decide⟩
end VrfRefine.LatticeVrf
