import VrfRefine.TableVrf.Proof.Merkle
import VrfRefine.TableVrf.Statement.Trees
/-! The chains of chains.rs, for the chain tree and the lottery alike. -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash
open Common (Bytes)
variable {Msg : Type}
/-- The calls that chains.rs makes compute H. -/
structure Chained (H : Point Node Node Msg → Node) (X : Ext) : Prop where
  chainEnd : ∀ s c, X.hash_chain_end s c ⦃ y => full y = H (.secret (full s) (index c)) ⦄
  chainEnds : ∀ s c, X.hash_chain_end_lanes s c ⦃ y => ∀ i < 16, full (lane y i) = H (.secret (full s) (index c.val[i]!)) ⦄
  step : ∀ x, X.hash_step x ⦃ y => full y = H (.step (full x)) ⦄
  steps : ∀ x, X.hash_step_lanes x ⦃ y => ∀ i < 16, full (lane y i) = H (.step (full (lane x i))) ⦄
  parent : ∀ l r, X.hash_parent l r ⦃ y => full y = H (.parent (full l) (full r)) ⦄
theorem Computes.chains {g X} (h : Computes g X) : Chained (onChains g) X := ⟨h.chainEnd, h.chainEnds, h.step, h.steps, h.parent⟩
theorem Computes.lottery {g X} (h : Computes g X) : Chained (onDraws g) X := ⟨h.chainEnd, h.chainEnds, h.step, h.steps, h.parent⟩
variable {H : Point Node Node Msg → Node} [X : Ext] (hX : Chained H X) {s : ChainTree.Shape} {seed : Node}
abbrev hop (H : Point Node Node Msg → Node) (x : Node) : Node := H (.step x)
abbrev join (H : Point Node Node Msg → Node) (l r : Node) : Node := H (.parent l r)
abbrev head (H : Point Node Node Msg → Node) (s : ChainTree.Shape) (seed : Node) (c : ℕ) : Node := ChainTree.secret (M := Id) H s seed c 0
include hX

theorem walk_spec (x : node.Node U32) (n : U32) : chains.walk x n ⦃ y => full y = (hop H)^[n.val] (full x) ⦄ := by
  unfold chains.walk chains.walk_loop
  refine span_loop steps32 _ (fun k y => full y = (hop H)^[k] (full x)) _ _ _ _ rfl ?_ ?_
  · intro i it it' y _ _ e hy
    simp only [chains.walk_loop.body, e, bind_tc_ok, hash.step]
    have call := hX.step; step with call as ⟨z, hz⟩
    exact .inl ⟨_, rfl, by rw [Function.iterate_succ_apply', ← hy, hz]⟩
  · intro it it' y e hy
    simp only [chains.walk_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, by simpa using hy⟩
theorem walk_lanes_spec (x : node.Node node.Lanes) (n : U32) :
    chains.walk_lanes x n ⦃ y => ∀ i < 16, full (lane y i) = (hop H)^[n.val] (full (lane x i)) ⦄ := by
  unfold chains.walk_lanes chains.walk_lanes_loop
  refine span_loop steps32 _ (fun k y => ∀ i < 16, full (lane y i) = (hop H)^[k] (full (lane x i))) _ _ _ _ (fun _ _ => rfl) ?_ ?_
  · intro i it it' y _ _ e hy
    simp only [chains.walk_lanes_loop.body, e, bind_tc_ok, hash.step_lanes]
    have call := hX.steps; step with call as ⟨z, hz⟩
    exact .inl ⟨_, rfl, fun j hj => by rw [Function.iterate_succ_apply', ← hy j hj, hz j hj]⟩
  · intro it it' y e hy
    simp only [chains.walk_lanes_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, by simpa using hy⟩
theorem climb_chains (π : Row) (c : U32) (x : node.Node U32) :
    merkle.Path.climb π c x ⦃ y => full y = climbI (ChainTree.par (M := Id) H) 0 c.val (full x) (π.val.map full) ⦄ :=
  climb_spec (p := join H) hX.parent π c x

/-- The cache holds the secrets of its chain, from the last one down. -/
def Cached (H : Point Node Node Msg → Node) (L : ℕ) (seed : Node) (k : chains.CachedChain) : Prop := k.secrets.val.length = L ∧
  ∀ i < L, full k.secrets.val[i]! = (hop H)^[i] (H (.secret seed (index k.chain)))
theorem derive_spec (sd : types.Seed) (c n : U32) (hn : 0 < n.val) :
    chains.CachedChain.derive sd c n ⦃ k => k.chain = c ∧ Cached H n.val (full sd) k ⦄ := by
  have big := usize_big
  have : n.val < 2 ^ 32 := by scalar_tac
  unfold chains.CachedChain.derive
  simp only [hash.chain_end]
  have call := hX.chainEnd; step with call as ⟨x, hx⟩
  step as ⟨u, hu⟩
  have : (alloc.vec.Vec.with_capacity (node.Node U32) u).val.length < Usize.max := by simp; omega
  step as ⟨v, hv⟩
  have loop : chains.CachedChain.derive_loop ⟨1#u32, n⟩ x v ⦃ r => r.val.length = n.val ∧
      ∀ i < n.val, full r.val[i]! = (hop H)^[i] (full x) ⦄ := by
    unfold chains.CachedChain.derive_loop
    refine span_loop (σ := node.Node U32 × Row) steps32 _ (fun k y => y.2.val.length = k ∧ full y.1 = (hop H)^[k - 1] (full x) ∧
      ∀ i < k, full y.2.val[i]! = (hop H)^[i] (full x)) _ _ _ _ ⟨by simp [hv], rfl, fun i hi => ?_⟩ ?_ ?_
    · obtain rfl : i = 0 := by simpa using hi
      simp [hv]
    · rintro i it it' ⟨y, r⟩ h1 h2 e ⟨g1, g2, g3⟩
      have h1 : 1 ≤ i.val := h1
      dsimp only at g1 g2 g3
      simp only [chains.CachedChain.derive_loop.body, e, bind_tc_ok, hash.step]
      have call := hX.step; step with call as ⟨z, hz⟩
      step as ⟨r', hr⟩
      have hz : full z = (hop H)^[i.val] (full x) := by
        rw [hz, g2, show i.val = i.val - 1 + 1 by omega, Function.iterate_succ_apply']; rfl
      refine .inl ⟨_, rfl, by simp [hr, g1], hz, fun j hj => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [← g3 j c, hr, getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega), List.getElem_append_left]
      · rw [← hz, hr, ← g1]; simp
    · rintro it it' ⟨y, r⟩ e ⟨g1, _, g3⟩
      simp only [chains.CachedChain.derive_loop.body, e, bind_tc_ok]
      have : max (1#u32).val n.val = n.val := max_eq_right hn
      exact WP.spec_ok _ |>.2 ⟨_, rfl, this ▸ g1, this ▸ g3⟩
  step with loop as ⟨r, h1, h2⟩
  exact ⟨h1, hx ▸ h2⟩
theorem heads_spec (sd : types.Seed) (n L : U32) (hn : n.val ≤ 2 ^ 20) : chains.heads sd n L ⦃ r => r.val.length = n.val ∧
    ∀ c < n.val, full r.val[c]! = (hop H)^[L.val] (H (.secret (full sd) (ix c))) ⦄ := by
  have big := usize_big
  have l16 := lanes_val
  unfold chains.heads
  step as ⟨u, hu⟩
  unfold chains.heads_loop
  refine loop.spec_decr_nat (fun x : types.Seed × Row × U32 => n.val - x.2.2.val) (fun x => x.1 = sd ∧ x.2.2.val < n.val + 16 ∧
    x.2.1.val.length = min x.2.2.val n.val ∧
    ∀ c < x.2.1.val.length, full x.2.1.val[c]! = (hop H)^[L.val] (H (.secret (full sd) (ix c)))) _ _ _ ?_ (by simp)
  rintro ⟨_, r, f⟩ ⟨rfl, g1, g2, g3⟩
  dsimp only at g1 g2 g3
  simp only [chains.heads_loop.body, hash.chain_end_lanes]
  split
  · rename_i hf
    have hf : f.val < n.val := by scalar_tac
    step as ⟨l, hl⟩
    have call := hX.chainEnds; step with call as ⟨e, he⟩
    step as ⟨i, hi⟩
    step as ⟨left, hleft⟩
    have hleft : left.val = n.val - f.val := by scalar_tac
    have pick : (if left < node.LANES then ok left else ok node.LANES : Result Usize) ⦃ k => k.val = min (n.val - f.val) 16 ⦄ := by
      split <;> rename_i c <;> simp only [WP.spec_ok, UScalar.lt_equiv] at c ⊢ <;> omega
    step with pick as ⟨k, hk⟩
    step with walk_lanes_spec hX as ⟨y, hy⟩
    step as ⟨r', hr⟩
    step as ⟨j, hj⟩
    have hj : j.val = 16 := by scalar_tac
    step as ⟨f', hf'⟩
    have len : r'.val.length = f.val + k.val := by simp [hr]; omega
    refine ⟨by omega, by omega, fun c hc => ?_, by omega⟩
    rw [getElem!_pos _ c hc]
    simp only [hr]
    by_cases b : c < r.val.length
    · rw [List.getElem_append_left b, ← g3 c b, getElem!_pos _ c b]
    · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range, hy _ (by omega), he _ (by omega),
        index_eq (hl _ (by omega))]
      congr 4; simp; omega
  · rename_i hf
    have hf : n.val ≤ f.val := by scalar_tac
    exact WP.spec_ok _ |>.2 ⟨by omega, fun c hc => g3 c (by omega)⟩

/-- The owner's chains are those of the seed. -/
structure Good (H : Point Node Node Msg → Node) (s : ChainTree.Shape) (seed : Node) (k : chains.Chains) : Prop where
  root : full k.seed = seed
  length : k.length.val = s.L
  low : s.h ≤ 20
  tree : IsTree (join H) (fun _ : Unit => full) s.h (fun _ => head H s seed) k.tree
  cache : k.cached.secrets.val = [] ∨ Cached H s.L seed k.cached
theorem generate_spec (sd : types.Seed) (n L : U32) (hn : n.val = 2 ^ s.h) (hL : L.val = s.L) (hh : s.h ≤ 20) :
    chains.Chains.generate sd n L ⦃ Good H s (full sd) ⦄ := by
  have big := usize_big
  have := s.hL
  have : 2 ^ s.h ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hh
  have grow (v : Row) (hv : v.val.length = 2 ^ s.h) (hl : ∀ i < 2 ^ s.h, full v.val[i]! = head H s (full sd) i) :=
    tree_new (p := join H) (rd := fun _ : Unit => full) (leaf := fun _ => head H s (full sd)) node.NodeU32.Insts.Table_vrfMerkleBranch
      (fun a b => WP.spec_mono (hX.parent a b) fun _ h _ => h) v hh hv fun _ => hl
  unfold chains.Chains.generate
  split
  · rename_i h1
    have h1 : 2 ^ s.h = 1 := by rw [← hn, h1]; rfl
    simp only [hash.step]
    step with derive_spec as ⟨k, hc, hk⟩
    have := hk.1
    step as ⟨i, hi⟩
    have hi : i.val = L.val := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    have call := hX.step; step with call as ⟨y, hy⟩
    step as ⟨v, hv⟩
    have := grow v (by simp [hv, h1]) fun c hc' => by
      obtain rfl : c = 0 := by omega
      have := hk.2 j.val (by omega)
      rw [getElem!_pos _ _ (by omega), ← hx, hc] at this
      rw [head, ChainTree.secret_eq, show s.L - 0 = j.val + 1 by omega, Function.iterate_succ_apply']
      simp only [hv]; exact hy.trans (congrArg (hop H) this)
    step with this as ⟨t, ht⟩
    exact ⟨rfl, hL, hh, ht, .inr (hL ▸ hk)⟩
  · step with heads_spec hX as ⟨v, h1, h2⟩
    have := grow v (by omega) fun c hc => by rw [h2 c (by omega), head, ChainTree.secret_eq, hL]; rfl
    step with this as ⟨t, ht⟩
    exact ⟨rfl, hL, hh, ht, .inl rfl⟩
omit hX in
theorem root_spec {k : chains.Chains} (hk : Good H s seed k) : k.root ⦃ y => full y = ChainTree.key (M := Id) H s seed ⦄ :=
  WP.spec_mono (tree_root _ hk.tree) fun _ h => h ()
theorem secret_spec {k : chains.Chains} (hk : Good H s seed k) (p : chains.Position) (hp : p.step.val ≤ s.L) :
    k.secret p ⦃ y => full y = ChainTree.secret (M := Id) H s seed p.chain.val p.step.val ⦄ := by
  have := hk.length
  unfold chains.Chains.secret
  simp only [hash.chain_end]
  have call := hX.chainEnd; step with call as ⟨x, hx⟩
  step as ⟨i, hi⟩
  step with walk_spec hX as ⟨y, hy⟩
  rw [hy, hx, hk.root, ChainTree.secret_eq, hi, this]; rfl
theorem cached_secret_spec {k : chains.Chains} (hk : Good H s seed k) (p : chains.Position) (h1 : 1 ≤ p.step.val)
    (hp : p.step.val ≤ s.L) : k.cached_secret p ⦃ y k' =>
      full y = ChainTree.secret (M := Id) H s seed p.chain.val p.step.val ∧ Good H s seed k' ⦄ := by
  have := hk.length
  have new : chains.CachedChain.derive k.seed p.chain k.length ⦃ c => c.chain = p.chain ∧ Cached H s.L seed c ⦄ :=
    hk.root ▸ this ▸ derive_spec hX k.seed p.chain k.length (by omega)
  unfold chains.Chains.cached_secret
  step as ⟨b, hb⟩
  have pick : (if b then chains.CachedChain.derive k.seed p.chain k.length else
      if k.cached.chain != p.chain then chains.CachedChain.derive k.seed p.chain k.length else ok k.cached)
      ⦃ c => c.chain = p.chain ∧ Cached H s.L seed c ⦄ := by
    split_ifs with c1 c2
    exacts [new, new, WP.spec_ok _ |>.2 ⟨UScalar.eq_of_val_eq (by simpa using c2), hk.cache.resolve_left fun e => c1 (by simp [hb, e])⟩]
  step with pick as ⟨c, hc, hc'⟩
  have := hc'.1
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hj : j.val = s.L - p.step.val := by scalar_tac
  step as ⟨y, hy⟩
  refine ⟨?_, hk.root, hk.length, hk.low, hk.tree, .inr hc'⟩
  have := hc'.2 j.val (by omega)
  rw [getElem!_pos _ _ (by omega), ← hy, hc] at this
  rw [this, ChainTree.secret_eq, hj]; rfl
omit hX in
theorem open_spec {k : chains.Chains} (hk : Good H s seed k) (c : U32) (hc : c.val < 2 ^ s.h) (x : node.Node U32) :
    k.open c x ⦃ o => Chain.proof o = (full x, siblingsI (ChainTree.par (M := Id) H) (head H s seed) s.h c.val) ⦄ := by
  unfold chains.Chains.open
  step with tree_siblings _ hk.tree hk.low as ⟨w, r, h1, _, h2⟩
  simp only [Chain.proof, h1]; exact congrArg _ h2

omit hX X
theorem wire_proof (o : chains.Opening) : wire (Chain.proof o) = spell o.secret.val ++ flat o.path.val := by
  rw [← ofFn_full]; rfl
theorem size_spec (n : Usize) (hn : n.val ≤ 32) : chains.Opening.size n ⦃ u => u.val = 32 * (1 + n.val) ⦄ := by
  have big := usize_big
  have := bytes_val
  unfold chains.Opening.size
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi, this]
theorem write_spec (o : chains.Opening) (b : Slice U8) (hb : b.val.length = 32 * (1 + o.path.val.length)) :
    o.write b ⦃ r => r.val.length = b.val.length ∧ bytes r.val = wire (Chain.proof o) ⦄ := by
  have := bytes_val
  unfold chains.Opening.write
  step as ⟨w, hw⟩
  have hw' : w.val.length = 8 := by simp [hw]
  step as ⟨u, h1, h2⟩
  step as ⟨v, h3, h4⟩
  refine ⟨by omega, ?_⟩
  rw [h4, bytes_take, h2, this, wire_proof, List.drop_of_length_le (l := u.val) (by omega), hw]
  simp [List.take_left']
theorem read_spec (b : Slice U8) (n : Usize) (hn : n.val ≤ 32) : Parses (chains.Opening.read b n) b (32 * (1 + n.val))
    fun o => o.path.val.length = n.val ∧ bytes b.val = wire (Chain.proof o) := by
  have := bytes_val
  unfold Parses chains.Opening.read
  step with size_spec as ⟨u, hu⟩
  rw [check_length_eq]
  split <;> rename_i c
  · simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨x, hx⟩
    step as ⟨p, h1, h2⟩
    refine ⟨by omega, h1, ?_⟩
    rw [wire_proof, hx, h2, ← bytes_append, this, List.take_of_length_le (l := b.val.drop 32) (by simp; omega)]; simp
  · simp only [bind_tc_ok, branch_err, residual_eq, WP.spec_ok]
    exact ⟨by omega, _, _, rfl, hu, by simp⟩
end VrfRefine.TableVrf
