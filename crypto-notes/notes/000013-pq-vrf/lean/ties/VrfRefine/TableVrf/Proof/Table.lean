import VrfRefine.TableVrf.Proof.ChainTree
/-! The Merkle table of table.rs. -/
namespace VrfRefine.TableVrf.Table
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash table
open Common (Bytes)
theorem half_val : HALF_BYTES.val = 16 := by simp [HALF_BYTES]
theorem height_val : HEIGHT.val = 20 := by simp [HEIGHT]
theorem subtree_val : SUBTREE_SLOTS.val = 1024 := by simp [SUBTREE_SLOTS]
@[step] theorem lane_slots_spec : Subtree.LANE_SLOTS ⦃ n => n.val = 64 ⦄ := by
  have := lanes_val; have := subtree_val
  unfold Subtree.LANE_SLOTS
  step as ⟨i, hi⟩
  have hi : i.val = 16 := by scalar_tac
  step as ⟨j, hj⟩
  rw [hj, hi, subtree_val]
theorem ofFn_pub (k : PublicKey) : List.ofFn (pub k) = spell k.salt.val ++ spell k.root.val := by
  rw [← ofFn_half, ← ofFn_full]; exact List.ofFn_fin_append _ _
theorem wire_proof (p : Proof) : wire (proof p) = spell p.secret.val ++ flat p.path.val := by rw [← ofFn_half]; rfl

section
variable {g : Bytes → Node} [X : Ext] (hX : Computes g X)
/-- The leaves of the table, and the parent of two nodes. -/
abbrev leaves (g : Bytes → Node) (seed : Node) (salt : Half) : ℕ → Node := Table.leaf (M := Id) (onTable g) seed salt
abbrev up (g : Bytes → Node) : Node → Node → Node := join (onChains g)
/-- The subtree over the slots from 1024 c on. -/
def Sub (f : ℕ → Node) (p : Node → Node → Node) (c : ℕ) (t : Subtree) : Prop :=
  IsTree p (fun (i : Fin 16) x => full (lane x i)) 6 (fun i j => f (c * 2 ^ 10 + (i * 2 ^ 6 + j))) t.lower ∧
  IsTree p (fun _ : Unit => full) 4 (fun _ => nodeI (par p) (fun j => f (c * 2 ^ 10 + j)) 6) t.upper
include hX
theorem plain (v : Row) {h : ℕ} (hh : h ≤ 20) (hv : v.val.length = 2 ^ h) {f : ℕ → Node} (hl : ∀ i < 2 ^ h, full v.val[i]! = f i) :
    merkle.Tree.new node.NodeU32.Insts.Table_vrfMerkleBranch v ⦃ IsTree (up g) (fun _ : Unit => full) h fun _ => f ⦄ :=
  tree_new (p := up g) (rd := fun _ : Unit => full) (leaf := fun _ => f) _ (fun a b => WP.spec_mono (hX.parent a b) fun _ h _ => h) v hh hv fun _ => hl
theorem build_spec (sd : types.Seed) (t : Words 4#usize) (c : U32) (hc : c.val < 1024) :
    Subtree.build sd t c ⦃ Sub (leaves g (full sd) (half t)) (up g) c.val ⦄ := by
  have big := usize_big
  have := subtree_val; have := lanes_val
  unfold Subtree.build
  step as ⟨a, ha⟩
  rw [subtree_val] at ha
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨n, hn⟩
  have loop (v : alloc.vec.Vec (node.Node node.Lanes)) (hv : v.val = []) : Subtree.build_loop ⟨0#u32, n⟩ sd t a v ⦃ r =>
      r.val.length = 64 ∧ ∀ k : Fin 16, ∀ j < 64,
        full (lane r.val[j]! k) = leaves g (full sd) (half t) (c.val * 2 ^ 10 + (k * 2 ^ 6 + j)) ⦄ := by
    unfold Subtree.build_loop
    refine span_loop (σ := types.Seed × alloc.vec.Vec (node.Node node.Lanes)) steps32 _ (fun u y => y.1 = sd ∧ y.2.val.length = u ∧
      ∀ k : Fin 16, ∀ j < u, full (lane y.2.val[j]! k) = leaves g (full sd) (half t) (c.val * 2 ^ 10 + (k * 2 ^ 6 + j))) _ _ _ _
      (by simp [hv]) ?_ ?_
    · rintro o it it' ⟨_, r⟩ - h2 e ⟨rfl, g1, g2⟩
      dsimp only at g1 g2
      simp only [Subtree.build_loop.body, e, bind_tc_ok, hash.table_secret_lanes, hash.leaf_lanes]
      step as ⟨b, hb⟩
      step as ⟨d, hd⟩
      step as ⟨l, hl⟩
      have w := hX.secrets
      step with w as ⟨x, hx⟩
      have w := hX.leaves
      step with w as ⟨y, hy⟩
      step as ⟨r', hr⟩
      refine .inl ⟨_, rfl, rfl, by simp [hr, g1], fun k j hj => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with u | rfl
      · rw [← g2 k j u, hr, getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega), List.getElem_append_left]
      · rw [show r'.val[o.val]! = y by rw [hr, ← g1]; simp, hy k k.2, hx k k.2,
          index_eq (n := c.val * 2 ^ 10 + (k * 2 ^ 6 + o.val)) (by rw [hl k k.2, hd]; omega)]
        rfl
    · rintro it it' ⟨_, r⟩ e ⟨-, g1, g2⟩
      simp only [Subtree.build_loop.body, e, bind_tc_ok]
      have : max (0#u32).val n.val = 64 := by simp [hn]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, this ▸ g1, this ▸ g2⟩
  have w := loop (alloc.vec.Vec.with_capacity _ j) rfl
  step with w as ⟨v, h1, h2⟩
  have w := tree_new (p := up g) (h := 6) (rd := fun (i : Fin 16) x => full (lane x i)) node.NodeLanes.Insts.Table_vrfMerkleBranch
    (fun a b => WP.spec_mono (hX.parents a b) fun _ h k => h k k.2) v (by decide) h1 h2
  step with w as ⟨lo, hlo⟩
  have w := tree_root node.NodeLanes.Insts.Table_vrfMerkleBranch hlo
  step with w as ⟨x, hx⟩
  have w := append_lanes_spec x node.LANES (alloc.vec.Vec.with_capacity _ node.LANES) (by omega) (by simp; omega)
  step with w as ⟨u, hu⟩
  have w := plain hX u (h := 4) (by decide) (by simp [hu, lanes_val])
    (f := nodeI (par (up g)) (fun j => leaves g (full sd) (half t) (c.val * 2 ^ 10 + j)) 6) fun k hk => by
      have := nodeI_sub (p := up g) (fun j => leaves g (full sd) (half t) (c.val * 2 ^ 10 + j)) 6 k 6 0 le_rfl
      rw [Nat.sub_self, pow_zero, mul_one, Nat.add_zero] at this
      rw [← this, ← hx ⟨k, hk⟩, hu, lanes_val, getElem!_pos _ k (by simpa using hk)]; simp
  step with w as ⟨hi, hhi⟩
  exact ⟨hlo, hhi⟩
omit hX
theorem sub_root {f p c t} (h : Sub f p c t) : t.root ⦃ y => full y = nodeI (par p) f 10 c ⦄ :=
  WP.spec_mono (tree_root _ h.2) fun y hy => by rw [hy (), nodeI_over, nodeI_sub f 10 c 10 0 le_rfl]; simp
theorem sub_siblings {f p c t} (h : Sub f p c t) (a : U32) (ha : a.val < 1024) (v : Row) (hv : v.val = []) :
    t.append_siblings a v ⦃ r => r.val.map full = siblingsI (par p) (fun j => f (c * 2 ^ 10 + j)) 10 a.val ⦄ := by
  have big := usize_big
  unfold Subtree.append_siblings
  step as ⟨i, hi⟩
  step as ⟨l, hl⟩
  step as ⟨j, hj⟩
  step as ⟨o, ho⟩
  rw [hi] at hl; rw [hj] at ho
  have w := tree_siblings node.NodeLanes.Insts.Table_vrfMerkleBranch h.1 (by decide) o (by omega) (alloc.vec.Vec.new _) (by simp)
  step with w as ⟨lo, u, h1, h2, h3⟩
  have h1 : u.val = lo := by simpa using h1
  have loop : Subtree.append_siblings_loop ⟨0#usize, u.len⟩ v l u ⦃ r => r.val = lo.map (lane · l.val) ⦄ := by
    unfold Subtree.append_siblings_loop
    refine index_loop _ (fun k (r : Row) => r.val = (lo.take k).map (lane · l.val)) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
    · intro k it it' r hk e hr
      have hk : k.val < lo.length := by simpa [h1] using hk
      have : r.val.length < Usize.max := by simp [hr]; omega
      simp only [Subtree.append_siblings_loop.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨b, hb⟩
      have hb : b.val = l.val := hb ▸ U32.cast_Usize_val_eq l
      step as ⟨y, hy⟩
      step as ⟨r', hr'⟩
      exact ⟨_, rfl, by rw [hr', hr, List.take_add_one, List.getElem?_eq_getElem hk, hy, hx, hb, List.map_append]; simp only [h1]; rfl⟩
    · intro it it' r e hr
      simp only [Subtree.append_siblings_loop.body, e, bind_tc_ok]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, by simpa [h1] using hr⟩
  step with loop as ⟨r, hr⟩
  refine WP.spec_mono (tree_siblings _ h.2 (by decide) l (by omega) r (by simp [hr, h2])) ?_
  rintro r' ⟨hi, g1, -, g2⟩
  have := h3 ⟨l.val, by omega⟩
  rw [g1, List.map_append, g2 (), hr, List.map_map, show 10 = 6 + 4 from rfl, siblingsI_split, hl]
  exact congrArg (· ++ _) (by dsimp only at this; rw [hl, ho] at this; exact this)
end

theorem owns : Owns := by
  intro g X hX seed s pk
  have big := usize_big
  have := subtree_val
  simp only [types.Seed.from_bytes, then_ok]
  step as ⟨sd, hsd⟩
  simp only [SecretKey.generate, hash.salt]
  have w := hX.salt
  step with w as ⟨t, ht⟩
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hn : n.val = 1024 := by rw [hn, hi, subtree_val]; norm_num
  have loop : SecretKey.generate_loop ⟨0#u32, n⟩ sd t (alloc.vec.Vec.new _) ⦃ r => r.val.length = 2 ^ 10 ∧
      ∀ c < 2 ^ 10, full r.val[c]! = nodeI (par (up g)) (leaves g (full sd) (half t)) 10 c ⦄ := by
    unfold SecretKey.generate_loop
    refine span_loop steps32 _ (fun u (r : Row) => r.val.length = u ∧
      ∀ c < u, full r.val[c]! = nodeI (par (up g)) (leaves g (full sd) (half t)) 10 c) _ _ _ _ (by simp) ?_ ?_
    · rintro c it it' r - h2 e ⟨g1, g2⟩
      simp only [SecretKey.generate_loop.body, e, bind_tc_ok]
      have w := build_spec hX sd t c (by omega)
      step with w as ⟨u, hu⟩
      have w := sub_root hu
      step with w as ⟨y, hy⟩
      step as ⟨r', hr⟩
      refine .inl ⟨_, rfl, by simp [hr, g1], fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with u | rfl
      · rw [← g2 j u, hr, getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega), List.getElem_append_left]
      · rw [← hy, hr, ← g1]; simp
    · rintro it it' r e ⟨g1, g2⟩
      simp only [SecretKey.generate_loop.body, e, bind_tc_ok]
      have : max (0#u32).val n.val = 2 ^ 10 := by simp [hn]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, this ▸ g1, this ▸ g2⟩
  step with loop as ⟨v, h1, h2⟩
  have w := plain hX v (by decide) h1 h2
  step with w as ⟨top, htop⟩
  have w := tree_root node.NodeU32.Insts.Table_vrfMerkleBranch htop
  step with w as ⟨r, hr⟩
  have hs : full sd = s := hsd
  have hk : Fin.append (half t) (full r) = pk := by rw [hr, nodeI_over, ht, hs]; rfl
  have salt : half t = pk.salt := by rw [← hk]; exact (Table.salt_append ..).symm
  refine ⟨WP.spec_ok _ |>.2 hk, fun c h => ⟨fun m => ?_, ?_⟩⟩
  · simp only [SecretKey.evaluate, PublicKey.output, hash.table_secret, hash.table_output, then_ok]
    have w := hX.secret
    step with w as ⟨x, hx⟩
    have w := hX.tableOutput
    step with w as ⟨y, hy⟩
    refine WP.spec_mono (to_bytes_spec y) fun b hb => ?_
    rw [fixed_of hb, hy, hk, hx, hs]; rfl
  · simp only [SecretKey.prove, hash.table_secret]
    step as ⟨a, ha⟩
    step as ⟨l, hl⟩
    rw [subtree_val] at ha hl
    have w := build_spec hX sd t a (by omega)
    step with w as ⟨u, hu⟩
    have w := sub_siblings hu l (by omega) (alloc.vec.Vec.with_capacity _ HEIGHT) rfl
    step with w as ⟨p, hp⟩
    have w := tree_siblings node.NodeU32.Insts.Table_vrfMerkleBranch htop (by decide) a (by omega) p (by
      have := congrArg List.length hp; rw [List.length_map, siblingsI_length] at this; omega)
    step with w as ⟨q, p', g1, g3, g2⟩
    have w := hX.secret
    step with w as ⟨x, hx⟩
    have := siblingsI_split (p := up g) (leaves g s pk.salt) 10 10 c.val
    rw [proof, hx, g1, List.map_append, hp, g2, hs, salt, ha, hl]
    exact Prod.ext rfl this.symm
end VrfRefine.TableVrf.Table
