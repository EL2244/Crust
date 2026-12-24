import VrfRefine.AsconVrfHash.Statement
import VrfRefine.Primitives.Steps
import VrfRefine.Vole.Words
/-! # The hashes -/
namespace VrfRefine.AsconVrfHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204 Fips204.Keccak ascon_vrf_hash Vrf.Symmetric.Coded VrfRefine.Primitives
open Refine.Mldsa (read)
open AsconVrf (text)

@[step] theorem start_spec (t : U8) : oracle.start t ⦃ x => Took x 136 [byte t] ⦄ := by
  unfold oracle.start
  step*
  simp_all
theorem lane_succ (x : Bytes) (i : Fin 8) (k : ℕ) :
    ((List.range (k + 1)).flatMap fun q => (x.drop (64 * q + 8 * i)).take 8) =
      ((List.range k).flatMap fun q => (x.drop (64 * q + 8 * i)).take 8) ++ (x.drop (64 * k + 8 * i)).take 8 := by
  simp [List.range_succ]
theorem absorb_all (x : Slice U8) (n : Usize) (hn : n.val = x.val.length / 64) (s) (h : Took8 s fun _ => []) :
    oracle.digest_loop0 ⟨0#usize, n⟩ x s ⦃ t => Took8 t (lane (text x)) ⦄ := by
  have hx : x.val.length ≤ Usize.max := x.property
  unfold oracle.digest_loop0
  refine index_loop _ (fun k t => Took8 t fun i => (List.range k).flatMap fun q => ((text x).drop (64 * q + 8 * i)).take 8)
    _ _ _ _ (by simp) h ?_ ?_
  · intro k it it' t hk e ht
    unfold oracle.digest_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    step as ⟨b, b1, b2⟩
    step as ⟨c, hc⟩
    step with absorb_stripe_spec _ t _ portable_permutes ht as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    convert hu using 2 with r
    have : (back c).val = (x.val.drop (64 * k.val)).take 64 := by
      rw [hb, hc, Array.from_slice_val _ _ (by scalar_tac), b1, hi, hl, hj]; simp [List.slice]
    have hr := r.2
    rw [lane_succ, this, bytes_take, bytes_drop, part, List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]; rfl
  · intro it it' t e ht
    unfold oracle.digest_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    unfold Vrf.Symmetric.Coded.lane
    simpa only [hn, text, bytes_length] using ht
theorem digest_spec (x : Slice U8) : oracle.digest x ⦃ r => ∀ q < 4, ∀ i : Fin 8, ∀ j < 8,
    (bytes r.val).getD (64 * q + 8 * i + j) 0 = shake128 (lane (text x) i) (8 * q + j) ⦄ := by
  unfold oracle.digest
  step as ⟨s, hs⟩
  step as ⟨n, hn⟩
  step with absorb_all x n (by simpa using hn) s hs as ⟨t, ht⟩
  step as ⟨u, hu⟩
  unfold oracle.digest_loop1
  refine index_loop _ (fun k (z : vrf_primitives.keccak8.Stream8 × Array U8 256#usize) => Gives8 z.1 (fun i => shake128 (lane (text x) i)) k ∧
    ∀ q < k, ∀ i : Fin 8, ∀ j < 8, byte z.2.val[64 * q + 8 * i + j]! = shake128 (lane (text x) i) (8 * q + j)) _ _ _ _ (by simp)
    ⟨hu, fun _ h => absurd h (by simp)⟩ ?_ ?_
  · rintro k it it' ⟨v, d⟩ hk e ⟨h1, h2⟩
    unfold oracle.digest_loop1.body
    simp only [e, bind_tc_ok]
    step with squeeze_stripe_spec _ v portable_permutes h1 as ⟨b, v', b1, b2⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    step as ⟨a, back, a1, a2, a3⟩
    step as ⟨c, hc⟩
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, b2, fun q hq r m hm => ?_⟩
    have hr := r.2
    have hk' : k.val < 4 := hk
    rw [a3, hc', hc]
    by_cases o : q < k.val
    · rw [← h2 q o r m hm, List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · obtain rfl : q = k.val := by omega
      have := congrArg (·[m]?) (b1 r)
      simp only [part, Refine.Mldsa.read, List.getElem?_take, List.getElem?_drop, List.getElem?_ofFn, hm, if_true, dif_pos, bytes, List.getElem?_map] at this
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), show 64 * k.val + 8 * r.val + m - i.val = 8 * r.val + m by omega,
        Array.val_to_slice, getElem!_pos _ _ (by simp; omega)]
      rw [List.getElem?_eq_getElem (by simp; omega)] at this
      exact Option.some.inj this
  · rintro it it' ⟨v, d⟩ e ⟨-, h⟩
    unfold oracle.digest_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun q hq i j hj => ?_⟩
    have hi := i.2
    rw [← h q hq i j hj, getElem!_pos _ _ (by simp; omega)]
    exact Fin.ext (bytes_getD (by simp; omega))
theorem digests : Digests where
  point a := by unfold oracle.key_point; step*; simp_all [Reads, string, tag, text, byte]
  first a := by unfold oracle.first_matrix; step*; simp_all [Reads, string, tag, text, byte]
  second a := by unfold oracle.second_matrix; step*; simp_all [Reads, string, tag, text, byte]
  input k x := by unfold oracle.input_point; step*; simp_all [Reads, string, tag, text, byte]
  output k x y := by unfold oracle.output; step*; simp_all [Reads, string, tag, text, byte]
  salt a k x y := by unfold oracle.salt; step*; simp_all [Reads, string, tag, text, byte]
  coins a δ := by unfold oracle.coins; step*; simp_all [Reads, string, tag, byte]
  one a d m := by unfold oracle.first_message; step*; simp_all [Reads, string, tag, text, byte]
  two h m := by unfold oracle.second_message; step*; simp_all [Reads, string, tag, text, byte]
  three h m := by unfold oracle.third_message; step*; simp_all [Reads, string, tag, text, byte]
  delta h i := by unfold oracle.challenge; step*; simp_all [Reads, string, tag, byte]
  digest := digest_spec
theorem separates : Separates := by
  rintro ⟨u, x⟩ ⟨v, y⟩ h
  have : ∀ u v, tag u = tag v → u = v := fun u v => by cases u <;> cases v <;> simp [tag]
  exact Prod.ext (this _ _ (List.cons.inj h).1) (List.cons.inj h).2
end VrfRefine.AsconVrfHash
