import VrfRefine.TableVrf.Proof.Chains
/-! The chain tree of chain_tree.rs. -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash
open Common (Bytes)
theorem wire_length {a : ℕ} (π : Str a × List Node) : (wire π).length = a + 32 * π.2.length := by
  simp only [wire, List.length_append, List.length_ofFn, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
theorem wire_inj {a : ℕ} {π π' : Str a × List Node} (h : wire π = wire π') : π = π' := by
  obtain ⟨x, l⟩ := π; obtain ⟨x', l'⟩ := π'
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  refine Prod.ext (List.ofFn_injective h1) ?_
  dsimp only at h2 ⊢; clear h h1
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => simpa using congrArg List.length h2
  | cons y l ih => cases l' with
    | nil => simpa using congrArg List.length h2
    | cons y' l' =>
      obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
      rw [List.ofFn_injective h3, ih _ h4]
/-- From a verdict on values to the claim on bytes. -/
theorem verdict_bytes {c : Result (core.result.Result types.Output error.Error)} {v : Option Node} (h : c ⦃ r => Verdict r v ⦄) :
    given c (fun y => types.Output.to_bytes y >>= fun b => ok (some b)) ⦃ r => r.map (fixed 32 ·.val) = v ⦄ := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists h
  cases v with
  | none => rw [given_err (e.trans (congrArg ok h))]; simp
  | some y =>
    obtain ⟨u, rfl, rfl⟩ := h
    rw [given_ok e, types.Output.to_bytes]
    step as ⟨b, hb⟩
    exact congrArg some (fixed_of hb)
theorem slots : Slots := fun c => ⟨slot_new c, rfl⟩

namespace Chain
open chain_tree
theorem places : Places := fun l => (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => by
  have h1 := congrArg (·.1.val) h; have h2 := congrArg (·.2.val) h
  cases l <;> simp only [place] at h1 h2 <;> omega, by
  show Fintype.card (Fin (2 ^ 20)) = Fintype.card (Fin (2 ^ 10) × Fin 1024); simp⟩
@[step] theorem chains_spec : CHAINS ⦃ n => n.val = 1024 ⦄ := by
  unfold CHAINS HEIGHT; step as ⟨n, h⟩; rw [h]; simp [U32.size, U32.numBits]
@[step] theorem length_spec : CHAIN_LENGTH ⦃ n => n.val = 1024 ⦄ := by
  unfold CHAIN_LENGTH; step*
theorem height_val : HEIGHT.val = 10 := by simp [HEIGHT]
theorem position_spec (l : Layout) (c : U32) (h : c.val < 2 ^ 20) : l.position c ⦃ p =>
    p.chain.val = (place l ⟨c.val, h⟩).1 ∧ p.step.val = (place l ⟨c.val, h⟩).2 + 1 ⦄ := by
  unfold Layout.position
  cases l <;> simp only [place] <;> step*

open Classical in
theorem verify_if {Msg : Type} (g : Point Node Node Msg → Node) (s pk p m π) : ChainTree.verify (M := Id) g s pk p m π =
    if π.2.length = s.h ∧ ChainTree.root (M := Id) g s p π = pk then some (ChainTree.output (M := Id) g s pk p π.1 m) else none := by
  rw [ChainTree.verify_eq]; exact if_congr (ChainTree.opens_iff g s pk p π) rfl rfl
theorem judges : Judges := by
  intro g X hX k c h m p hp
  unfold PublicKey.verify
  step with position_spec as ⟨q, h1, h2⟩
  have w := walk_spec hX.chains
  step with w as ⟨x, hx⟩
  have w := climb_chains hX.chains
  step with w as ⟨r, hr⟩
  have root : ChainTree.root (M := Id) (onChains g) shape (place k.layout ⟨c.val, h⟩) (proof p) = full r := by
    rw [hr, hx, h1, h2, ← ChainTree.down_eq]; rfl
  rw [node_ne, verify_if, root]
  simp only [bind_tc_ok]
  by_cases e : full r = full k.root
  · rw [if_pos (c := _ ∧ _) ⟨by simpa [proof, shape] using hp, e⟩, if_neg (by simp [e])]
    simp only [PublicKey.output, hash.chain_output, then_ok]
    have w := hX.chainOutput
    step with w as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, index_eq h1, index_eq h2]; rfl⟩
  · rw [if_neg (c := _ ∧ _) (e ·.2), if_pos (by simp [e])]
    exact WP.spec_ok _ |>.2 rfl
theorem key_parses (b : Slice U8) (l : Layout) :
    Parses (PublicKey.from_bytes b l) b 32 fun k => bytes b.val = .ofFn (full k.root) ∧ k.layout = l := by
  have : PublicKey.BYTES.val = 32 := by simp [PublicKey.BYTES, bytes_val]
  unfold Parses PublicKey.from_bytes
  rw [check_length_eq]
  split <;> rename_i c
  · simp only [bind_tc_ok, branch_ok]
    step as ⟨x, hx⟩
    exact ⟨by omega, by rw [ofFn_full, hx, List.take_of_length_le (by simp; omega)]; rfl⟩
  · simp only [bind_tc_ok, branch_err, residual_eq, WP.spec_ok]
    exact ⟨by omega, _, _, rfl, this, by simp⟩
theorem proof_parses (b : Slice U8) :
    Parses (Proof.from_bytes b) b 352 fun p => p.path.val.length = 10 ∧ bytes b.val = wire (proof p) := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (read_spec b HEIGHT (by simp [height_val]))
  unfold Parses Proof.from_bytes
  rw [e]; rw [height_val] at h
  cases r <;> simpa only [bind_tc_ok, branch_ok, branch_err, residual_eq, WP.spec_ok] using h
theorem parsers : Parsers := by
  refine ⟨fun b => ⟨key_parses b, WP.spec_mono (proof_parses b) fun r h => ?_⟩, fun k => to_bytes_spec _, fun p hp => ?_⟩
  · cases r; exacts [⟨h.1, h.2.2⟩, h]
  · unfold Proof.to_bytes
    step as ⟨s, back, h1, h2⟩
    have hs : s.val.length = 352 := h1 ▸ Aeneas.Std.Array.property _
    have w := write_spec p s (by omega)
    step with w as ⟨r, h3, h4⟩
    rw [h2, Array.from_slice_val _ _ (by exact h3.trans hs), h4]
theorem verifies : Verifies := by
  intro g X hX l pk c m π
  unfold check
  rcases (key_parses pk l).cases with ⟨k, e, -, hk, rfl⟩ | ⟨_, e, hk⟩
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
      exact hp (by simpa [shape] using this)
    · cases h3

theorem owns : Owns := by
  intro g X hX seed l s pk
  have hC := hX.chains
  refine ⟨fun k => k.layout = l ∧ Good (onChains g) shape s k.chains, ?_, ?_⟩
  · simp only [types.Seed.from_bytes, then_ok, SecretKey.generate]
    step as ⟨x, hx⟩
    step as ⟨n, hn⟩
    step as ⟨L, hL⟩
    have w := generate_spec (s := shape) hC x n L hn hL (by decide)
    step with w as ⟨k, hk⟩
    rwa [hx] at hk
  rintro k ⟨rfl, hk⟩
  have pub (k' : SecretKey) (h' : Good (onChains g) shape s k'.chains) :
      k'.public_key ⦃ u => u.layout = k'.layout ∧ full u.root = pk ⦄ := by
    unfold SecretKey.public_key
    have w := root_spec h'
    step with w as ⟨y, hy⟩
    exact hy
  refine ⟨pub k hk, fun c h => ?_⟩
  intro p
  have sec (q : chains.Position) (h1 : q.chain.val = p.1) (h2 : q.step.val = p.2 + 1) : k.secret q ⦃ y k' =>
      full y = ChainTree.secret (M := Id) (onChains g) shape s p.1 (p.2 + 1) ∧ k'.layout = k.layout ∧
        Good (onChains g) shape s k'.chains ⦄ := by
    have := p.2.2
    unfold SecretKey.secret
    split <;> rename_i e
    · have w := cached_secret_spec hC hk q (by omega) (by omega)
      step with w as ⟨y, k', h3, h4⟩
      exact ⟨h1 ▸ h2 ▸ h3, e.symm, h4⟩
    · have w := secret_spec hC hk q (by omega)
      step with w as ⟨y, h3⟩
      exact ⟨h1 ▸ h2 ▸ h3, hk⟩
  refine ⟨fun m => ?_, ?_⟩
  · unfold SecretKey.evaluate
    step with position_spec as ⟨q, h1, h2⟩
    have w := sec q h1 h2
    step with w as ⟨x, k', h3, h4, h5⟩
    have w := pub k' h5
    step with w as ⟨u, h7, h6⟩
    simp only [PublicKey.output, hash.chain_output, then_ok]
    have w := hX.chainOutput
    step with w as ⟨y, hy⟩
    refine ⟨h4, h5, WP.spec_mono (to_bytes_spec y) fun b hb => ?_⟩
    rw [fixed_of hb, hy, h6, h3, index_eq h1, index_eq h2]; rfl
  · unfold SecretKey.prove
    step with position_spec as ⟨q, h1, h2⟩
    have w := sec q h1 h2
    step with w as ⟨x, k', h3, h4, h5⟩
    have w := open_spec h5 q.chain (h1 ▸ p.1.2) x
    step with w as ⟨o, ho⟩
    exact ⟨h4, h5, by rw [ho, h3, h1]; rfl⟩
end Chain
end VrfRefine.TableVrf
