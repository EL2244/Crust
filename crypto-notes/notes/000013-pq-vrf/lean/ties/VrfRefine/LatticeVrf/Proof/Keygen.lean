import VrfRefine.LatticeVrf.Proof.Keys
import VrfRefine.LatticeVrf.Proof.KeygenSecrets
import VrfRefine.LatticeVrf.Proof.KeygenRows
import VrfRefine.LatticeVrf.Proof.State
/-! # Key generation -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
/-- The key that the owner keeps has the layers that its bytes parse to. -/
theorem keyOf_reads (g : Oracle) (seed : Seed) : let k := keyOf g seed
    KeyOk cat1 k.pk ∧ Head.read cat1 (sharedOf g) k.pk = k.K ∧
      Binding.read cat1 (g (xofIn cat1 2 (k.pk.take (cat1.offset 6)))) k.pk = k.K7 := by
  obtain ⟨a, b, c, d⟩ := keyOf_ok (P := cat1) (by decide) seed (g (xofIn cat1 1 (List.ofFn seed))) (sharedOf g)
    (g (xofIn cat1 2 (keyOf g seed).K.bytes))
  exact ⟨a, c, (congrArg (fun x => Binding.read cat1 (g (xofIn cat1 2 x)) (keyOf g seed).pk) b).trans d⟩
theorem pack_join {w : ℕ} {a b : List ℕ} (h8 : 8 ∣ a.length * w) (h8' : 8 ∣ b.length * w) (ha : ∀ x ∈ a, x < 2 ^ w) (hb : ∀ x ∈ b, x < 2 ^ w) :
    Vrf.Lattice.pack w (a ++ b) = Vrf.Lattice.pack w a ++ Vrf.Lattice.pack w b := by
  refine le_inj (by simp only [pack_length, List.length_append, add_mul]; omega) ?_
  rw [le_append, le_pack h8 ha, le_pack h8' hb, le_pack (by rw [List.length_append, add_mul]; omega) (List.forall_mem_append.2 ⟨ha, hb⟩),
    Nat.ofDigits_append, pack_length, pow_256, Nat.mul_div_cancel' h8, ← pow_mul, mul_comm w]
/-- The code appends layer i + 1 of a key that parses. -/
theorem append_spec {pk : Bytes} (ok : KeyOk cat1 pk) (b : alloc.vec.Vec U8) (i : Usize) (hi : i.val < 7) (t : Slice Res)
    (hb : bytes b.val = pk.take (cat1.offset i.val)) (lt : t.val.length = rowsOf i.val)
    (ht : ∀ k < 256 * rowsOf i.val, co t.val k = readT cat1 pk i.val k) :
    keys.append_layer b i t ⦃ m b' => IsMatrix m (rowsOf i.val) 1 (flat (readT cat1 pk i.val) 1) ∧
      bytes b'.val = pk.take (cat1.offset (i.val + 1)) ⦄ := by
  obtain ⟨r1, -, -, -, q1, -, b1, -, o⟩ := sizes _ hi
  set T : ℕ → ℕ := unpack (bits (modOf i.val)) (pk.drop (cat1.offset i.val))
  have hT (k) : T k < 2 ^ bits (modOf i.val) := unpack_lt ..
  have lb : b.val.length ≤ 323328 := by
    rw [← bytes_length, hb, List.length_take]; exact (min_le_left ..).trans ((Params.offset_mono i.val.le_succ).trans o)
  have : keys.append_layer_loop ⟨0#usize, t.len⟩ b i t ⦃ b' =>
      bytes b'.val = bytes b.val ++ Vrf.Lattice.pack (bits (modOf i.val)) ((List.range (256 * rowsOf i.val)).map T) ⦄ := by
    unfold keys.append_layer_loop
    refine index_loop _ (fun n (r : alloc.vec.Vec U8) =>
      bytes r.val = bytes b.val ++ Vrf.Lattice.pack (bits (modOf i.val)) ((List.range (256 * n)).map T)) _ _ _ _ (Nat.zero_le _)
      (by simp [Vrf.Lattice.pack, toLE]) ?_ ?_
    · intro j it it' r hj en h
      rw [Slice.len_val, Slice.length, lt] at hj
      unfold keys.append_layer_loop.body
      simp only [en, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨x, hx⟩
      step with shapes_spec as ⟨sh, _, _, _, h4⟩
      have lx : x.val.length = 256 := by rw [hx, to_slice_val]; exact a.property
      have ex (u) (hu : u < x.val.length) : x.val[u].val = T (256 * j.val + u) := by
        have := ht (256 * j.val + u) (by omega)
        rw [co, show (256 * j.val + u) / 256 = j.val by omega, show (256 * j.val + u) % 256 = u by omega, getElem!_pos _ j.val (by omega), ← ha] at this
        rw [← getElem!_pos, hx, to_slice_val]; exact this
      have lr := congrArg List.length h
      simp only [bytes_length, List.length_append, pack_length, List.length_map, List.length_range] at lr
      have : 256 * j.val * bits (modOf i.val) ≤ 256 * 72 * 48 := Nat.mul_le_mul (by omega) b1
      step with pack_spec r x sh.bits (by omega) (by rw [lx]; omega) (fun y hy => by
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hy
        rw [ex u hu, h4]; exact ⟨Int.natCast_nonneg _, mod_cast hT _⟩) (by rw [lx]; omega) as ⟨r', hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr, h, List.append_assoc, h4, mul_add_one 256, List.range_add, List.map_append, pack_join
        (by rw [List.length_map, List.length_range, mul_assoc]; omega) (by simp; omega) (by simp [hT]) (by simp [hT])]
      congr 3
      refine List.ext_getElem (by simp [lx]) fun u hu _ => ?_
      simp only [List.getElem_map, List.getElem_range, ex, Int.toNat_natCast]
    · intro it it' r en h
      unfold keys.append_layer_loop.body
      simp only [en, bind_tc_ok]
      rw [Slice.len_val, Slice.length, lt] at h
      exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  unfold keys.append_layer
  step with this as ⟨b', hb'⟩
  step with matrix_flat t 1#usize (rowsOf i.val) (readT cat1 pk i.val) (by simp) (by simp) r1 (by simpa using lt) q1
    (within_iff.2 fun k hk => by
      rw [lt] at hk; rw [ht k hk]; exact ⟨Int.natCast_nonneg _, Int.le_sub_one_of_lt (ok.2 _ hi k hk)⟩) (lt ▸ ht) as ⟨m, hm⟩
  refine ⟨hm, ?_⟩
  rw [hb', hb, take_offset_succ (r := 1) hi (ok.1 ▸ Params.offset_mono hi) (one_mul _).symm, encodeT, Blocks.list_of, mul_one, List.map_map]
  simp only [zero_add]; rfl
theorem flat_small {L} (f : Stream L) {M : ℕ} (hM : 0 < M) (c j l u) : |flat (uniform f 0 M) c j l u| ≤ M :=
  (abs_of_nonneg (uniform_nonneg ..)).trans_le (uniform_lt _ _ hM _).le
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem from_secrets_spec (hD : Cached X D) {seed s} (h : IsSecrets s (keyOf g seed).S) :
    keys.PublicKey.from_secrets s ⦃ k => IsKey V k (keyOf g seed).K (keyOf g seed).K7 (keyOf g seed).pk ⦄ := by
  obtain ⟨ok, e, e7⟩ := keyOf_reads g seed
  have c : ∀ i < 7, [24, 36, 36, 36, 36, 72, 8][i]! = rowsOf i ∧ 0 < modOf i := by decide
  have hs := fun (i : ℕ) (hi : i < 6) t => shared_rows h e hi (t := t)
  have h7 (t : List Res) := binding_rows (t := t) h (e7.trans (by rw [show (keyOf g seed).pk.take _ = _ from take_keyBytes ..]; rfl))
  rw [← e, ← e7]
  generalize (keyOf g seed).pk = pk at *
  unfold keys.PublicKey.from_secrets keys.PublicKey.from_secrets_loop
  simp only [hash.KeyHash.new]
  refine WP.spec_bind (index_loop _ (fun i (x : alloc.vec.Vec U8 × alloc.vec.Vec ring.Matrix) => bytes x.1.val = pk.take (cat1.offset i) ∧
    x.2.val.length = i ∧ ∀ j < i, IsMatrix x.2.val[j]! (rowsOf j) 1 (flat (readT cat1 pk j) 1)) (fun x => bytes x.1.val = pk.take (cat1.offset 6) ∧
    x.2.val.length = 6 ∧ ∀ j < 6, IsMatrix x.2.val[j]! (rowsOf j) 1 (flat (readT cat1 pk j) 1)) _ _ _ (Nat.zero_le _) ⟨rfl, rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨b, t⟩ hi en ⟨hb, lt, ht⟩
    have hi : i.val < 6 := hi
    dsimp only at hb lt ht
    unfold keys.PublicKey.from_secrets_loop.body keys.Secrets.encrypt_shared
    simp only [en, bind_tc_ok, bind_assoc]
    step with shared_spec V hD as ⟨a, ha⟩
    step with encrypt_spec s i (by omega) h.ls h.le h.ts ((c i.val (by omega)).1 ▸ h.te i.val (by omega)) ha
      (flat_small _ (c i.val (by omega)).2 _) as ⟨v, lv, hv⟩
    step with append_spec ok b i (by omega) v.deref hb (by simpa using lv) (by simpa using hs _ hi _ hv) as ⟨m, b', hm, hb'⟩
    step as ⟨t', ht'⟩
    exact ⟨_, rfl, hb', by simp [ht', lt], ht' ▸ forall_push (P := fun j m => IsMatrix m (rowsOf j) 1 (flat (readT cat1 pk j) 1)) lt ht hm⟩
  · rintro it it' ⟨b, t⟩ en h
    unfold keys.PublicKey.from_secrets_loop.body
    simp only [en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨b, t⟩ ⟨hb, lt, ht⟩
  dsimp only at hb lt ht ⊢
  step with binding_spec V as ⟨a, ha⟩
  rw [deref_val, hb] at ha
  step with encrypt_spec s 6#usize (by simp) h.ls h.le h.ts (h.te 6 (by omega)) ha (flat_small _ (c 6 (by omega)).2 _) as ⟨v, lv, hv⟩
  step with append_spec ok b 6#usize (by simp) v.deref hb (by simpa using lv) (by simpa using h7 _ hv) as ⟨m, b', hm, hb'⟩
  step as ⟨t', ht'⟩
  step with V.keyHash _ as ⟨kh, hh⟩
  rw [List.take_of_length_le ok.1.le] at hb'
  rw [deref_val, hb'] at hh
  exact Stored.isKey V hD ⟨by simp [ht', lt], ht' ▸ forall_push (P := fun j m => IsMatrix m (rowsOf j) 1 (flat (readT cat1 pk j) 1)) lt ht hm, ha⟩
    ok hb' hh
theorem from_seed_spec (hD : Cached X D) (seed : Word) :
    keys.SecretKey.from_seed seed ⦃ k => IsSecretKey V k (keyOf g (fixed 32 seed.val)) ⦄ := by
  unfold keys.SecretKey.from_seed
  step with secrets_new_spec V as ⟨s, hs⟩
  step with from_secrets_spec V hD hs as ⟨p, hp⟩
  step with movement_spec hs as ⟨m, hm⟩
  have := hs.ls
  step as ⟨v, hv⟩
  step with elements_copy as ⟨k, hk⟩
  rw [deref_val, hv, ← getElem!_pos] at hk
  exact ⟨rfl, hk ▸ hs.ts 6 (by omega), hk ▸ hs.k, hm, hs.weight, hp⟩
end VrfRefine.LatticeVrf
