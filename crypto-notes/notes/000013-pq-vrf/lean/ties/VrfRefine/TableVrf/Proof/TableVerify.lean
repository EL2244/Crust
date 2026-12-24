import VrfRefine.TableVrf.Proof.Table
/-! The verifier and the parsers of table.rs. -/
namespace VrfRefine.TableVrf.Table
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash table
open Common (Bytes)
open Classical in
theorem verify_if {Msg : Type} (g : Point Table.Key Half Msg → Node) (h pk c m π) : Table.verify (M := Id) g h pk c m π =
    if π.2.length = h ∧ Table.root (M := Id) g h pk c π = pk.root then some (Table.output (M := Id) g h pk c π.1 m) else none := by
  rw [Table.verify_eq]; exact if_congr (Table.opens_iff g h pk c π) rfl rfl
theorem judges : Judges := by
  intro g X hX k c h m p hp
  simp only [PublicKey.verify, hash.leaf]
  have w := hX.leaf
  step with w as ⟨x, hx⟩
  have w := climb_chains hX.chains
  step with w as ⟨r, hr⟩
  have root : Table.root (M := Id) (onTable g) 20 (pub k) ⟨c.val, h⟩ (proof p) = full r := by
    rw [hr, hx, ← Table.salt_append (half k.salt) (full k.root)]; rfl
  rw [node_ne, verify_if, root, show (pub k).root = full k.root from Table.root_append ..]
  simp only [bind_tc_ok]
  by_cases e : full r = full k.root
  · rw [if_pos (c := _ ∧ _) ⟨by simpa [proof] using hp, e⟩, if_neg (by simp [e])]
    simp only [PublicKey.output, hash.table_output, then_ok]
    have w := hX.tableOutput
    step with w as ⟨y, hy⟩
    exact ⟨y, rfl, hy⟩
  · rw [if_neg (c := _ ∧ _) (e ·.2), if_pos (by simp [e])]
    exact WP.spec_ok _ |>.2 rfl
theorem key_parses (b : Slice U8) : Parses (PublicKey.from_bytes b) b 48 fun k => bytes b.val = .ofFn (pub k) := by
  have := half_val; have := bytes_val
  have size : PublicKey.BYTES ⦃ n => n.val = 48 ⦄ := by unfold PublicKey.BYTES; step as ⟨n, hn⟩; omega
  unfold Parses PublicKey.from_bytes
  step with size as ⟨n, hn⟩
  rw [check_length_eq]
  split <;> rename_i c
  · simp only [bind_tc_ok, branch_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨by omega, ?_⟩
    rw [ofFn_pub, hx, hy, ← bytes_append, half_val, List.take_of_length_le (l := b.val.drop 16) (by simp; omega)]; simp
  · simp only [bind_tc_ok, branch_err, residual_eq, WP.spec_ok]
    exact ⟨by omega, _, _, rfl, hn, by simp⟩
theorem proof_parses (b : Slice U8) :
    Parses (Proof.from_bytes b) b 656 fun p => p.path.val.length = 20 ∧ bytes b.val = wire (proof p) := by
  have := half_val; have := bytes_val; have := height_val
  have size : Proof.BYTES ⦃ n => n.val = 656 ⦄ := by
    unfold Proof.BYTES; step as ⟨i, hi⟩; rw [height_val, bytes_val] at hi; step as ⟨n, hn⟩; omega
  unfold Parses Proof.from_bytes
  step with size as ⟨n, hn⟩
  rw [check_length_eq]
  split <;> rename_i c
  · simp only [bind_tc_ok, branch_ok]
    step as ⟨x, hx⟩
    step as ⟨y, h1, hy⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [wire_proof, hx, hy, ← bytes_append, half_val, List.take_of_length_le (l := b.val.drop 16) (by simp; omega)]; simp
  · simp only [bind_tc_ok, branch_err, residual_eq, WP.spec_ok]
    exact ⟨by omega, _, _, rfl, hn, by simp⟩
theorem parsers : Parsers := by
  have := half_val
  refine ⟨fun b => ⟨key_parses b, WP.spec_mono (proof_parses b) fun r h => ?_⟩, fun k => ?_, fun p hp => ?_⟩
  · cases r; exacts [⟨h.1, h.2.2⟩, h]
  · unfold PublicKey.to_bytes
    step as ⟨s, back, h1, h2⟩
    have hs : s.val.length = 48 := h1 ▸ Aeneas.Std.Array.property _
    step as ⟨w, hw⟩
    have hw' : w.val.length = 4 := by simp [hw]
    step as ⟨u, g1, g2⟩
    step as ⟨s', back', h3, h4⟩
    rw [h2, Array.from_slice_val _ _ (by exact g1.trans hs)] at h3
    have hs' : s'.val.length = 48 := by rw [h3]; omega
    step as ⟨v, hv⟩
    have hv' : v.val.length = 8 := by simp [hv]
    step as ⟨r, g3, g4⟩
    rw [h4, Array.from_slice_val _ _ (by exact g3.trans hs'), g4, bytes_take, h3, g2, half_val, ofFn_pub,
      List.drop_of_length_le (l := u.val) (by omega), hw, hv]
    simp [List.take_left']
  · unfold Proof.to_bytes
    step as ⟨s, back, h1, h2⟩
    have hs : s.val.length = 656 := h1 ▸ Aeneas.Std.Array.property _
    step as ⟨w, hw⟩
    have hw' : w.val.length = 4 := by simp [hw]
    step as ⟨u, g1, g2⟩
    step as ⟨s', back', h3, h4⟩
    rw [h2, Array.from_slice_val _ _ (by exact g1.trans hs)] at h3
    have hs' : s'.val.length = 656 := by rw [h3]; omega
    step as ⟨r, g3, g4⟩
    rw [h4, Array.from_slice_val _ _ (by exact g3.trans hs'), g4, bytes_take, h3, g2, half_val, wire_proof,
      List.drop_of_length_le (l := u.val) (by omega), hw]
    simp [List.take_left']
theorem verifies : Verifies := by
  intro g X hX pk c m π
  unfold check
  rcases (key_parses pk).cases with ⟨k, e, -, hk⟩ | ⟨_, e, hk⟩
  swap
  · rw [given_err e]; simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    rintro y ⟨k, p, _, h, -⟩; exact hk (by simpa using congrArg List.length h)
  rw [given_ok e]
  by_cases h : c.val < 2 ^ 20
  swap
  · rw [given_err ((slot_new c).trans (congrArg ok (if_neg h)))]; simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    rintro y ⟨k, p, h', -⟩; exact h h'
  rw [given_ok ((slot_new c).trans (congrArg ok (if_pos h)))]
  rcases (proof_parses π).cases with ⟨p, e, -, hl, hp⟩ | ⟨_, e, hp⟩
  · rw [given_ok e]
    refine WP.spec_mono (verdict_bytes (judges g X hX k c h m p hl)) fun r hr y => ⟨fun u => ⟨_, _, h, hk, hp, hr ▸ u⟩, ?_⟩
    rintro ⟨k', p', _, h1, h2, h3⟩
    rw [hr, List.ofFn_injective (hk.symm.trans h1), wire_inj (hp.symm.trans h2), h3]
  · rw [given_err e]; simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    rintro y ⟨k, p, _, -, h2, h3⟩
    rw [verify_if] at h3
    split at h3
    · rename_i u
      have := congrArg List.length h2
      rw [wire_length, u.1] at this
      exact hp (by simpa using this)
    · cases h3
end VrfRefine.TableVrf.Table
