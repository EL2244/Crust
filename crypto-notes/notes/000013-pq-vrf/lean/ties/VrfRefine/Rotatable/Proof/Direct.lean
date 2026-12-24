import VrfRefine.Rotatable.Proof.Keys
import VrfRefine.Rotatable.Proof.Encoding
/-! # The relations of direct proofs -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
open Finset
set_option maxRecDepth 8000
variable {cap : ℕ} {g : Table cap} {long : Bool} {R : Type} {I : vole.ring.Ring R} {v : R → K} {deg : R → ℕ} {n : ℕ}

theorem stringBits_le (long : Bool) : 512 ≤ stringBits long ∧ stringBits long ≤ 520 ∧ stringBits long % 8 = 0 := by
  cases long <;> decide
theorem sum_reqs {X R J W M : Type} {z : Size} (L : Lists K X R J W z) [AddCommMonoid M] (f : L.Req → M) :
    ∑ k, f k = ∑ b, f (.base b) + ∑ d, f (.product d) + f .last + f .format := by
  let e : (L.NH ⊕ Fin z.top) ⊕ Bool ≃ L.Req :=
    ⟨fun | .inl (.inl b) => .base b | .inl (.inr d) => .product d | .inr false => .last | .inr true => .format,
      fun | .base b => .inl (.inl b) | .product d => .inl (.inr d) | .last => .inr false | .format => .inr true,
      by rintro ((_ | _) | (_ | _)) <;> rfl, by rintro (_ | _ | _ | _) <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool, add_comm (f (e (.inr true))), ← add_assoc]; rfl
theorem lookup_key (b : Bool) (a : Lifted long) : (lookup (cap := cap) long n b).at' (.inl ((), a)) = a.val := by
  show a.val + stringBits long * 0 = a.val; rfl
theorem lookup_mid (b : Bool) (i : Fin n) (a : Fin 320) :
    (lookup (cap := cap) long n b).at' (.inr (i, a)) = stringBits long + 320 * i + a := by
  show 1 * stringBits long + (a.val + 320 * i.val) = _; omega
theorem numbered (b : Bool) (hn : n ≤ 65536) : Numbered g (lookup long n b) (704 + 640 * n) := by
  have := stringBits_le long
  refine ⟨by show (1 * stringBits long + n * 320) % 8 = 0; omega, by show 1 * stringBits long + n * 320 ≤ _; omega, Nat.zero_le _,
    by omega, (inferInstance : IsEmpty Empty), fun s sent h x χ f => ?_⟩
  intro l hf
  have last : (lookups long n).rel.high s () l .last x = 0 := (zero_add _).trans (sum_of_isEmpty _)
  have format : (lookups long n).rel.high s () l .format x = 0 := if_pos ⟨fun _ _ => rfl, trivial⟩
  rw [sum_reqs, last, format, sum_of_isEmpty (s := (univ : Finset (Fin 0))), mul_zero, mul_zero, add_zero, add_zero, add_zero,
    sum_range_add, add_comm]
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) rfl ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)))
  · rw [← Fin.sum_univ_eq_sum_range fun i => χ i * f i]
    refine Fintype.sum_equiv (Equiv.punitProd _) _ _ fun k => ?_
    rw [← hf _ (show k.2.val < _ by have : k.2.val < 704 := k.2.2; omega)]; rfl
  · rw [mul_comm, ← Fin.sum_univ_eq_sum_range fun i => χ (704 + i) * f (704 + i)]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun k => ?_
    have e : (lookup (cap := cap) long n b).con (.base (.inr (.inr k))) = 704 + (finProdFinEquiv k).val := by
      show 704 + 640 * k.1.val + k.2.val = 704 + (k.2.val + 640 * k.1.val); omega
    rw [← hf _ (by have := (finProdFinEquiv k).2; omega), e]

@[step] theorem direct_shape_spec (k : Usize) (hk : k.val ≤ 65536) :
    direct.shape (size long) k ⦃ h => h.witness_bits.val = 1 * stringBits long + k.val * 320 ∧ h.pads.val = 0 ⦄ := by
  have ⟨_, _, _⟩ := stringBits_le long
  unfold direct.shape ascon.constraints.MIDPOINT_BITS
  step*
theorem Appends.nth {N : ℕ} {l : List R} {f} (h : Appends v deg N [] l f) :
    l.length = N ∧ (∀ a ∈ l, deg a ≤ 9) ∧ ∀ i < N, nth v l i = f i := by
  obtain ⟨m, rfl, h⟩ := h
  exact ⟨h.tab.1, h.2, fun i hi => (nth_eq (h.tab.1 ▸ hi)).trans (h.tab.2 i (h.tab.1 ▸ hi)).1⟩
variable (g long) in
/-- The value x holds the public key p, and the points and labels of s. -/
structure IsLookup (x : direct.Lookup) (p : Pub) (s : Fin n → F320 × F320) : Prop where
  key : IsPub g long x.key p
  pairs : pairs x.pairs.val = List.ofFn fun i => (num320 (p.α * (s i).1 + p.β), num320 (s i).2)
theorem IsLookup.length {x p} {s : Fin n → F320 × F320} (h : IsLookup g long x p s) : x.pairs.val.length = n := by
  simpa [Rotatable.pairs] using congrArg List.length h.pairs
theorem call_spec {x p} {s : Fin n → F320 × F320} (h : IsLookup g long x p s) (i : Usize) (hi : i.val < n) :
    direct.Lookup.call x i ⦃ r => e320 r.1 = (asconCall p (s ⟨_, hi⟩)).1 ∧ e320 r.2 = (asconCall p (s ⟨_, hi⟩)).2 ⦄ := by
  have := h.length
  have e := List.getElem_of_eq h.pairs (i := i.val) (by simpa [pairs, this])
  simp only [pairs, List.getElem_map, List.getElem_ofFn, Prod.mk.injEq] at e
  rw [getElem!_pos _ _ (by simp), getElem!_pos _ _ (by simp)] at e
  unfold direct.Lookup.call
  step as ⟨a, ha⟩
  step as ⟨a0, h0⟩
  step as ⟨b, hb⟩
  step as ⟨b1, h1⟩
  have e0 : e320 a0 = p.α * (s ⟨_, hi⟩).1 + p.β := by rw [← el_num320 (_ + _), ← e.1, h0, ha]
  have e1 : e320 b1 = (s ⟨_, hi⟩).2 := by rw [← el_num320 (s _).2, ← e.2, h1, hb]
  refine spec_bind (parity_spec h.key) fun r hr => ?_
  subst hr
  unfold asconCall
  cases p.odd
  · exact (spec_ok _).2 ⟨e0, e1⟩
  · exact (spec_ok _).2 ⟨e1, e0⟩

variable [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (hI : Graded I v deg)
include hX hc hI
theorem implements_key {pk p} (h : IsPub g long pk p) : Implements g (direct.Knowledge.Insts.Rotatable_vrfVoleRelation I) v deg ⟨pk⟩
    (lookup long 0 true) (704 + 640 * 0) (p, nofun) where
  shape := by
    simp only [direct.Knowledge.Insts.Rotatable_vrfVoleRelation.shape, keys.PublicKey.key_size, bind_tc_ok, h.size]
    exact direct_shape_spec 0#usize (by simp)
  first f hf := by
    have := hX.key pk.seed pk.image f hf
    rwa [← pair_eq h] at this
  constraints w rc hw hd _ _ _ _ := by
    simp only [direct.Knowledge.Insts.Rotatable_vrfVoleRelation.constraints]
    refine spec_bind (check_opening_spec hX hc hI h w (hw.trans (by omega : 1 * stringBits long + 0 * 320 = _)) hd _ (by simp)) fun c hc => (spec_ok _).2 ?_
    obtain ⟨h1, h2, h3⟩ := hc.nth
    refine ⟨rfl, h1, h2, ?_⟩
    rintro ((k | k | ⟨⟨_, a⟩, _⟩) | ⟨_, a⟩ | _ | _) l
    · exact absurd l (Nat.not_lt.2 (Nat.le_add_right ..))
    · refine (h3 _ k.2.2).trans ((dif_pos k.2.2).trans (congrArg _ (funext fun a => ?_)))
      exact congrArg (nth v w.val) (lookup_key true a).symm
    · cases a
    · cases a
    all_goals exact absurd l (Nat.not_lt.2 (Nat.le_add_right ..))
theorem implements_lookup {x p} {s : Fin n → F320 × F320} (h : IsLookup g long x p s) (hn : n ≤ 65536) :
    Implements g (direct.Lookup.Insts.Rotatable_vrfVoleRelation I) v deg x (lookup long n false) (704 + 640 * n) (p, s) where
  shape := by
    simp only [direct.Lookup.Insts.Rotatable_vrfVoleRelation.shape, keys.PublicKey.key_size, bind_tc_ok, h.key.size]
    exact spec_mono (direct_shape_spec _ (by simpa [h.length])) fun r hr => ⟨hr.1.trans (by rw [Rust.vec_len_val, h.length]; rfl), hr.2⟩
  first f hf := by
    have := hX.lookup x.key.seed x.key.image (alloc.vec.Vec.deref x.pairs) f hf
    rwa [← pair_eq h.key, deref_val, h.pairs] at this
  constraints w rc hw hd _ _ _ _ := by
    replace hw : w.val.length = 1 * stringBits long + n * 320 := hw
    have ⟨_, _, _⟩ := stringBits_le long
    have ⟨_, _⟩ := keyBits_range long
    have hs : stringBits long = keyBits long + 64 + 320 := rfl
    simp only [direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints, keys.PublicKey.key_size, bind_tc_ok, h.key.size]
    step as ⟨a, ha⟩
    step as ⟨o, ho, lo⟩
    replace ho : o.val = (w.val.drop 0).take (stringBits long) := by rw [ho, ha]; rfl
    refine spec_bind (check_opening_spec hX hc hI h.key o (by simpa [ha] using lo) (mem_slice ho hd) _ (by simp)) fun c hc => ?_
    step as ⟨b, hb⟩
    step as ⟨l, hl, ll⟩
    replace hl : l.val = (w.val.drop 0).take (keyBits long + 64) := by rw [hl, hb]; rfl
    replace ll : l.val.length = keyBits long + 64 := by simpa [hb] using ll
    obtain ⟨e1, e2⟩ := words_eq hl (fun k : Lifted long => nth v w.val k) fun _ => rfl
    let f (m : ℕ) : K := if hm : m < 704 then (keys long).keyCheck p ⟨m, hm⟩ fun k : Lifted long => nth v w.val k else
      if hm : (m - 704) / 640 < n then (keys long).check p (s ⟨_, hm⟩) ⟨(m - 704) % 640, Nat.mod_lt _ (by decide)⟩
        (fun k : Lifted long => nth v w.val k) fun k : Fin 320 => nth v w.val (stringBits long + 320 * ((m - 704) / 640) + k) else 0
    have loop : direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop I ⟨0#usize, x.pairs.len⟩ x.key x.pairs w (size long) c l
        ⦃ r => Appends v deg (704 + 640 * n) [] r.val f ⦄ := by
      unfold direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop
      refine index_loop _ (fun k (r : alloc.vec.Vec R) => Appends v deg (704 + 640 * k) [] r.val f) _ _ _ _ (by simp) (hc.congr fun i hi => ?_) ?_ ?_
      · simp only [f, hi, ↓reduceDIte]
        refine congrArg _ (funext fun k => ?_)
        rw [nth_slice ho k.2, zero_add]
      · intro i it it' r hi e hr
        have hi : i.val < n := by simpa [h.length] using hi
        have := hr.length
        simp only [direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop.body, e, bind_tc_ok, ascon.constraints.MIDPOINT_BITS]
        refine spec_bind (call_spec h i hi) fun ⟨y, y'⟩ ⟨hy, hy'⟩ => ?_
        step as ⟨i1, d1⟩
        step as ⟨i2, d2⟩
        step as ⟨i3, d3⟩
        step as ⟨i4, d4⟩
        step as ⟨m, hm, _⟩
        replace hm : m.val = (w.val.drop (stringBits long + 320 * i.val)).take 320 := by
          rw [hm, List.slice, d4, d3, d2, d1, mul_comm, Nat.add_sub_cancel_left]
        refine spec_bind (check_call_spec hI l (by omega) (mem_slice hl hd) y y' m
          (St.slice (n := 320) (b := 0) hm (by omega) hd le_rfl (add_zero _)) r (by simp at this; omega)) fun t ht =>
          (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [e1, e2, la, la, hy, hy'] at ht
        refine Appends.trans (n := 704 + 640 * i.val) (m := 640) hr (ht.congr fun j hj => ?_)
        have q1 : (704 + 640 * i.val + j - 704) / 640 = i.val := by omega
        have q2 : (704 + 640 * i.val + j - 704) % 640 = j := by omega
        simp only [f, q1, q2, hi, ↓reduceDIte, show ¬ 704 + 640 * i.val + j < 704 by omega]
        rfl
      · intro it it' r e hr
        simp only [direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [h.length] using hr⟩
    refine spec_bind loop fun r hr => (spec_ok _).2 ?_
    obtain ⟨h1, h2, h3⟩ := hr.nth
    have key : ∀ u, Task.keyPart (keys long) (point (lookup (cap := cap) long n false) (nth v w.val) u ∘ .inl) () =
      fun k : Lifted long => nth v w.val k := fun u => funext fun a => congrArg (nth v w.val) (lookup_key false a)
    refine ⟨rfl, h1, h2, ?_⟩
    rintro ((k | k | ⟨i, j⟩) | ⟨_, a⟩ | _ | _) l
    · exact absurd l (Nat.not_lt.2 (Nat.le_add_right ..))
    · exact (h3 _ l).trans ((dif_pos k.2.2).trans (congrArg _ (key _).symm))
    · have hj : j.val < 640 := j.2
      refine (h3 _ l).trans ?_
      show f (704 + 640 * i.val + j.val) = (keys long).check p (s i) j (Task.keyPart _ _ ()) _
      have q1 : (704 + 640 * i.val + j.val - 704) / 640 = i.val := by omega
      have q2 : (704 + 640 * i.val + j.val - 704) % 640 = j.val := by omega
      simp only [f, q1, q2, i.2, ↓reduceDIte, show ¬ 704 + 640 * i.val + j.val < 704 by omega]
      rw [key]
      exact congrArg _ (funext fun a => congrArg (nth v w.val) (lookup_mid false i a).symm)
    · cases a
    all_goals exact absurd l (Nat.not_lt.2 (Nat.le_add_right ..))
omit hI hc
theorem lookup_new_spec {T : Type} {J : core.convert.AsRef T (Slice U8)} {f} (hJ : Reads J f) {pk p} (h : IsPub g long pk p)
    (xs : Slice T) (ys : Slice keys.Label) (e : xs.val.length = ys.val.length) : direct.Lookup.new J pk xs ys ⦃ x => IsLookup g long x p
      fun i : Fin xs.val.length => (val g (input (f xs.val[i])), lab (ys.val[i.val]'(e ▸ i.2))) ⦄ := by
  unfold direct.Lookup.new direct.Lookup.new_loop
  refine spec_bind (push_loop _ (fun x : Array (Array U64 5#usize) 2#usize => (num x.val[0]!.val, num x.val[1]!.val))
    (fun i => if hi : i < xs.val.length then (num320 (p.α * val g (input (f xs.val[i])) + p.β), num320 (lab (ys.val[i]'(e ▸ hi)))) else 0)
    (fun _ => True) _ _ rfl ?_ ?_) fun r ⟨h2, _⟩ => ?_
  · intro i it it' x hi e hx
    have hi : i.val < xs.val.length := by simpa using hi
    have := xs.property
    simp only [direct.Lookup.new_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    refine spec_bind (hJ t) fun s hs => spec_bind (point_spec hX h s) fun a ha => ?_
    step as ⟨y, hy⟩
    step as ⟨b, hb, _⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun o ho => (spec_ok _).2 ⟨_, _, rfl, ho, ?_⟩
    rw [dif_pos hi, ← ht, ← hs, ← ha, ← hy, ← hb, num320_e320, num320_e320]; rfl
  · intro it it' x e
    simp only [direct.Lookup.new_loop.body, e, bind_tc_ok]; rfl
  · simp only [keys.PublicKey.copied, bind_tc_ok]
    refine (spec_ok _).2 ⟨h, ?_⟩
    show pairs r.val = _
    rw [pairs, h2]
    exact List.ext_getElem (by simp) fun i a b => by
      have : i < xs.val.length := by simpa using a
      simp [this]
end VrfRefine.Rotatable
