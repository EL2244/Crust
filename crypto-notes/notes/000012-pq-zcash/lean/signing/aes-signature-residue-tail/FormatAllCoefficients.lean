import ShownKeyForms
/-! Soundness of the format for all coefficients that evaluate to the forms (the format's own among them). -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL linInv pack16 wL frob unpack wd
attribute [local irreducible] evF tblS pack om xin fcl fL' fB fC in
/-- For ALL byte coefficients xc, fc that evaluate to the input and claim forms,
the forms of fmt_weights on the shown-key layout meet Compiles for the unpacked public words, meet the support
hypotheses of layS, and hold on every tape of an honest key. -/
theorem format_all (N l : ℕ) (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) (cf : Cube 3 → ℕ → K)
    (xc fc : ℕ → US × Fin 8 → B) (sx : ∀ u b, b.1 ∉ WcS Unit → xc u b = 0) (sf : ∀ u b, b.1 ∉ WcS Unit → fc u b = 0)
    (hx : ∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, xc u b * byt tw b = xin (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u)
    (hf : ∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, fc u b * byt tw b = fcl (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u) :
      ∃ sA sB sC sL ly, ∀ wv (pw : Cube 3 → K), pw (bits 4) = 1 →
      let z := layS wv (fun (_ : Unit) j => algebraMap K LL (pw j))
        (fun t b h => lvS (t, b, h) • fL' fun β => eL (xc (ixS (t, b, h)) β))
        (fun t b h => lvS (t, b, h) • fB (wbS (ixS (t, b, h))))
        (fun t b h => lvS (t, b, h) • fC (wbS (ixS (t, b, h))) (xc (ixS (t, b, h))))
        (fun _ => fL' fun β => pack16 fun i => fc i β) sA sB sC sL
      let q := fun i => unpack (pw (bits (i / 8 % 4))) ⟨i % 8, by omega⟩
      Compiles (z.toPub (n1 := 2) e (fun p : Fin N => om be 12 p) (8 + l - 1) fun j i => algebraMap K LL (cf j i)) ly q ∧
      ∀ key, (∀ i < 32, pk key i = q i) → (wv = fun r j => pack fun i => wires key (64 * (r.1 - 6) + 8 * num j + i)) → ∀ T,
        (∀ t b h, z.ew (z.sy T) (z.A t b h) * z.ev (z.sy T) (z.B t b h) = z.ev (z.sy T) (z.C t b h)) ∧
        ∀ x, z.ew (z.sy T) (z.Lin x) = 0 := by
  have nw : ∀ u (b : US × Fin 8), b.1 ∉ WcS Unit → ¬ wbS u = b := fun u b h e => h (e ▸ cellS_ok _)
  let ly : Layout (Fin 4) 18 3 2 5 := ⟨cf, fun W => (e.symm (.inl (cellS W).1), (cellS W).2),
    fun t b h => ixS (t, b, h), fun u hu =>
      ⟨fun i => (u / 128).testBit i, fun i => (u / 4).testBit i, ⟨u % 4, by omega⟩, ix_onto u hu⟩⟩
  refine ⟨
    fun t b h => Submodule.smul_mem _ _ (by unfold fL'; exact Ex_supp _ _ _ fun β hβ _ => by simp only [sx _ β hβ, map_zero]),
    fun t b h => Submodule.smul_mem _ _ (by unfold fB; exact Ex_supp _ _ _ fun β hβ _ => if_neg (nw _ β hβ)),
    fun t b h => Submodule.smul_mem _ _ (by
      unfold fC; exact Ex_supp _ _ _ fun β hβ _ => by rw [if_neg (nw _ β hβ), sx _ β hβ, map_zero, map_zero, ite_self, add_zero]),
    fun _ => by unfold fL'; exact Ex_supp _ _ _ fun β hβ _ => (pack16_zero _).2 fun i _ => sf i β hβ, ly, fun wv pw h1 => ?_⟩
  intro z q
  have lv : ∀ u (y : LL), lvS u • y = if ixS u < 480 then y else 0 := fun u y => by unfold lvS; split_ifs <;> simp
  have hA : ∀ t b h τ, evF (syG z.pubv τ) (frob ^ 2 ^ 3) 3 (z.A t b h) =
      if ixS (t, b, h) < 480 then eL (xin q (fun u => byt (twS pw τ) (wbS u)) (ixS (t, b, h))) else 0 := fun t b h τ => by
    refine (map_smul _ _ _).trans ((lv _ _).trans (if_congr Iff.rfl ?_ rfl))
    erw [syG_tw, ev_fL]
    refine Eq.trans ?_ (congrArg eL (hx _ (twS pw τ) h1))
    simp only [map_sum, map_mul, byt]
  have hB : ∀ t b h τ, evF (syG z.pubv τ) frob 6 (z.B t b h) = if ixS (t, b, h) < 480 then
      eL (linInv (byt (twS pw τ) (wbS (ixS (t, b, h)))) ^ 128) + wL * eL (linInv (byt (twS pw τ) (wbS (ixS (t, b, h)))) ^ 2)
      else 0 := fun t b h τ => by
    refine (map_smul _ _ _).trans ((lv _ _).trans (if_congr Iff.rfl ?_ rfl))
    erw [syG_tw, ev_fB]; rfl
  have hC : ∀ t b h τ, evF (syG z.pubv τ) frob 6 (z.C t b h) = if ixS (t, b, h) < 480 then
      eL (xin q (fun u => byt (twS pw τ) (wbS u)) (ixS (t, b, h)) ^ 128) + wL * eL (linInv (byt (twS pw τ) (wbS (ixS (t, b, h)))))
      else 0 := fun t b h τ => by
    refine (map_smul _ _ _).trans ((lv _ _).trans (if_congr Iff.rfl ?_ rfl))
    erw [syG_tw, ev_fC]
    have : ∑ β, xc (ixS (t, b, h)) β * unpack (twS pw τ β.1) β.2 =
      xin q (fun u => byt (twS pw τ) (wbS u)) (ixS (t, b, h)) := hx _ (twS pw τ) h1
    rw [this]; simp only [byt]
  have hL : ∀ τ, evF (syG z.pubv τ) (frob ^ 2 ^ 3) 3 (z.Lin ()) = pack16 (fcl q fun u => byt (twS pw τ) (wbS u)) := fun τ => by
    have : fcl q (fun u => byt (twS pw τ) (wbS u)) = fun i => ∑ b, fc i b * byt (twS pw τ) b :=
      funext fun i => (hf i (twS pw τ) h1).symm
    erw [syG_tw, ev_fL, this]
    simp only [pack16_eq, map_sum, map_mul, byt, add_mul, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
    exact congrArg₂ _ sum_comm sum_comm
  have tr := tr_sym (n1 := 2) z e (fun p : Fin N => om be 12 p) (8 + l - 1) cf
  have pw' : (frob ^ 2 ^ 2) ^ 2 = frob ^ 2 ^ 3 := by rw [← pow_mul]; rfl
  refine ⟨⟨fun t b h F => (tr F ((frob ^ 2 ^ 2) ^ 2) 3 _).trans (pw' ▸ hA t b h _),
    fun t b h F => (tr F frob 6 _).trans (hB t b h _), fun t b h F => (tr F frob 6 _).trans (hC t b h _),
    fun F => (tr F ((frob ^ 2 ^ 2) ^ 2) 3 _).trans (pw' ▸ hL _)⟩, fun key hq hw T => ?_⟩
  subst hw
  have sat := sat_congr hq (sat_S key T.1)
  rw [sy_top]
  refine ⟨fun t b h => ?_, fun _ => (hL _).trans ((pack16_zero _).2 sat.2)⟩
  refine (congrArg₂ (· * ·) (hA t b h _) (hB t b h _)).trans (Eq.trans ?_ (hC t b h _).symm)
  split_ifs with hu
  · exact gate_e _ _ (sat.1 _ hu)
  · simp
/-- The hypotheses are inhabited. -/
theorem coef_ex : ∃ xc fc : ℕ → US × Fin 8 → B, (∀ u b, b.1 ∉ WcS Unit → xc u b = 0) ∧ (∀ u b, b.1 ∉ WcS Unit → fc u b = 0) ∧
    (∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, xc u b * byt tw b = xin (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u) ∧
    (∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, fc u b * byt tw b = fcl (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u) := by
  choose xc sx hx using l_xin
  choose fc sf hf using l_fcl
  exact ⟨xc, fc, sx, sf, hx, hf⟩

attribute [local irreducible] evF tblS pack om xin fcl fL' fB fC
theorem format_sound_all (N l hb g1 g : ℕ) (em : Fin N ↪ Fin (2 ^ hb))
    (set : (N, l, hb, g1, g) = (3328, 15, 12, 10, 6) ∨ (N, l, hb, g1, g) = (1024, 20, 10, 0, 9))
    (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2)
    (xc fc : ℕ → US × Fin 8 → B) (sx : ∀ u b, b.1 ∉ WcS Unit → xc u b = 0) (sf : ∀ u b, b.1 ∉ WcS Unit → fc u b = 0)
    (hx : ∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, xc u b * byt tw b = xin (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u)
    (hf : ∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, fc u b * byt tw b = fcl (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u) :
    ∃ (cf : Cube 3 → ℕ → K) (ly : Layout (Fin 4) 18 3 2 5), ∃ sA sB sC sL,
      ∀ wv (pw : Cube 3 → K), pw (bits 4) = 1 →
      let pb := (layS wv (fun (_ : Unit) j => algebraMap K LL (pw j))
        (fun t b h => lvS (t, b, h) • fL' fun β => eL (xc (ixS (t, b, h)) β))
        (fun t b h => lvS (t, b, h) • fB (wbS (ixS (t, b, h))))
        (fun t b h => lvS (t, b, h) • fC (wbS (ixS (t, b, h))) (xc (ixS (t, b, h))))
        (fun _ => fL' fun β => pack16 fun i => fc i β) sA sB sC sL).toPub (n1 := 2) e (fun p : Fin N => om be 12 p)
          (8 + l - 1) fun j i => algebraMap K LL (cf j i)
      let q := fun i => unpack (pw (bits (i / 8 % 4))) ⟨i % 8, by omega⟩
      (∀ (x : Fin l ⊕ Cube 3) j, pb.rd ((Nc (nx x) 0 (nx x)).map (algebraMap K LL)) j = if x = .inr j then 1 else 0) ∧
      ∀ (extra : (Fin l → Fin (2 ^ hb)) → Prop) D col (mask : Fin N → Fin 5 → K),
        Doomed ((pb.proto (fun c : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, em p = c i)
          (fun c => Function.Injective c ∧ (∀ i, ∃ p, em p = c i) ∧ extra c) D col mask fun G R =>
            ¬ ∀ i < 32, pk (key q (ly.wire pb.d (extr pb.x D col mask G R))) i = q i).gr
          [g1, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, g]) (List.replicate 20 (1 / 2 ^ 128)) := by
  obtain ⟨cf, hcf⟩ := cf_ex l (fun i => Nc i 0 i) cantor_deg
  obtain ⟨sA, sB, sC, sL, ly, h⟩ := format_all N l e cf xc fc sx sf hx hf
  have hN : N ≤ 4096 := by rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> omega
  refine ⟨cf, ly, sA, sB, sC, sL, fun wv pw h1 => ⟨fun x j => ?_, fun extra D col mask =>
    ls_aes N l hb g1 g em set _ ly _ (h wv pw h1).1 rfl rfl rfl (points_inj N hN)
      ((algebraMap K LL).injective.comp (points_inj 4 (by norm_num))) extra D col mask⟩⟩
  have := congrArg (algebraMap K LL) (hcf x j).2
  simp only [map_sum, map_mul, apply_ite (algebraMap K LL), map_one, map_zero, ← coeff_map] at this
  exact this
/-- fmt_weights applies to the same layout. -/
def weights_S (xc fc : ℕ → US × Fin 8 → B) (wv) (pw : Cube 3 → K) (sA sB sC sL) (N l : ℕ)
    (k : Coins K LL (Fin N) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 l) (ε tw) :=
  fmt_weights (layS wv (fun (_ : Unit) j => algebraMap K LL (pw j))
        (fun t b h => lvS (t, b, h) • fL' fun β => eL (xc (ixS (t, b, h)) β))
        (fun t b h => lvS (t, b, h) • fB (wbS (ixS (t, b, h))))
        (fun t b h => lvS (t, b, h) • fC (wbS (ixS (t, b, h))) (xc (ixS (t, b, h))))
        (fun _ => fL' fun β => pack16 fun i => fc i β) sA sB sC sL) k lvS (fun u => wbS (ixS u)) (fun u => xc (ixS u))
        (fun _ β => pack16 fun i => fc i β) rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) ε tw
end AesProofSig
#print axioms AesProofSig.weights_S
#print axioms AesProofSig.format_all
#print axioms AesProofSig.coef_ex
#print axioms AesProofSig.format_sound_all
