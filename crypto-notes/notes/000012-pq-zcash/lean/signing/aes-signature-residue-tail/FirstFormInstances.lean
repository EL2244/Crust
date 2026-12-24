import TypedPointsForm
import DeadGateWitnesses
import ClosedInstance
/-! Closed data for the hypotheses of ls_aes_M, ls_P, Lay.sim_cut, fmt_weights and shared_hints_fmt. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL linInv pack16 wL frob unpack wd evF tblS pack om xin fcl fL' fB fC

/-- Twelve rows of 16 symbols: word W is coefficient l + W mod 16 of row W / 16. -/
noncomputable def layout12 (l : ℕ) : Layout (Fin 4) 12 4 2 5 :=
  ⟨fun j i => if i = l + num j then 1 else 0, fun W => (⟨W / 16 % 12, by omega⟩, fun i => W.testBit i), gateNo, fun u hu =>
    ⟨fun i => (u / 128).testBit i, fun i => (u / 4).testBit i, ⟨u % 4, by omega⟩, ix_onto u hu⟩⟩

/-- All hypotheses of ls_aes_M hold together at its four sets, for every statement, with one version at each place and no pads;
if the statement is the image of a key, rows of degree at most 15 + l satisfy the relation. -/
theorem ls_aes_M_hyps (q : ℕ → B) : ∀ s ∈ [(3584, 17, 12, 0, 8, 3, 0), (1024, 24, 10, 0, 10, 3, 0),
      (3584, 18, 12, 0, 6, 6, 7), (1024, 25, 10, 2, 10, 5, 6)],
    ∃ (_ : Fin s.1 ↪ Fin (2 ^ s.2.2.1)) (pb : Pub K LL (Fin s.1) (Fin 4) Unit Empty 12 4 2 5 3)
      (Bm : Fin (s.2.2.2.2.2.1 + 1) → K[X]), Compiles pb (layout12 s.2.1) q ∧ pb.n1 = 2 ∧ pb.n2 = 3 ∧
      Function.Injective pb.x ∧ Function.Injective pb.hp ∧ (∀ j, (Bm j).Monic) ∧ (∀ j, (Bm j).natDegree = j) ∧
      (∀ p : Fin s.1, (univ.filter (id · = p)).card ≤ 2 ^ s.2.2.2.2.2.2) ∧ pb.d = 15 + s.2.1 ∧
      ∀ key, pk key = q → ∃ F, (∀ w, (F w).natDegree ≤ 15 + s.2.1) ∧ pb.Rel F := by
  rintro ⟨N, l, hb, g1, g, r, sh⟩ hs
  have hN : N ≤ 2 ^ hb ∧ N ≤ 4096 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    rcases hs with s | s | s | s <;> obtain ⟨rfl, -, rfl, -⟩ := s <;> decide
  let ly := layout12 l
  let p0 : Pub K LL (Fin N) (Fin 4) Unit Empty 12 4 2 5 3 := ⟨fun p => om be 12 p, fun j => algebraMap K LL (om be 12 j), frob, 2, 3,
    15 + l, fun j i => algebraMap K LL (ly.cfK j i), 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  obtain ⟨rA, rB, rC, Li, -, hL⟩ := reps (Wc := Set.univ) (sy := p0.sym)
    (fun F W => ∑ i ∈ range (15 + l + 1), ly.cfK (ly.cell W).2 i * (F (ly.cell W).1).coeff i)
    (fun W => (.inl (ly.cell W).1, (ly.cell W).2)) (fun _ => trivial)
    (fun _ _ => by simp only [Pub.sym, Pub.rd, Sum.elim_inl, coeff_map, map_sum, map_mul]; rfl)
    (ly.wire (15 + l)) (fun _ _ => rfl) q
  choose A _ hA using fun t b h => (rA (gateNo t b h)).ite (gateNo t b h < 480)
  choose B' _ hB using fun t b h => (rB (gateNo t b h)).ite (gateNo t b h < 480)
  choose C _ hC using fun t b h => (rC (gateNo t b h)).ite (gateNo t b h < 480)
  have pw : (frob ^ 2 ^ 2) ^ 2 = frob ^ 2 ^ 3 := by rw [← pow_mul]; rfl
  have hc : Compiles { p0 with A := A, B := B', C := C, Lin := fun _ => Li } ly q :=
    ⟨fun t b h F => (congrArg (evF _ · 3 _) pw).trans (hA t b h F), hB, hC, fun F => (congrArg (evF _ · 3 _) pw).trans (hL F)⟩
  refine ⟨Fin.castLEEmb hN.1, _, fun j => X ^ j.1, hc, rfl, rfl, points_inj N hN.2,
    (algebraMap K LL).injective.comp (points_inj 4 (by norm_num)), fun _ => monic_X_pow _, fun _ => natDegree_X_pow _,
    fun p => (card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm).trans Nat.one_le_two_pow, rfl, ?_⟩
  rintro key rfl
  refine ⟨fun w => ∑ k ∈ range 16, monomial (l + k) (pack fun i => wires key (128 * w + 8 * k + i)), fun w =>
    natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_monomial_le _).trans (by have := mem_range.1 hk; simp only; omega),
    (rel_iff hc _).2 (key_sat key _ fun u hu => ?_)⟩
  have nb : ∀ W < 62, num (fun i : Fin 4 => W.testBit i) = W % 16 := by decide +kernel
  have up : ∀ b, unpack (pack b) = b := by unfold unpack; exact (Equiv.ofBijective _ pack_bij).symm_apply_apply
  have h16 : u / 8 % 16 < 16 := by omega
  simp only [Layout.wire, ly, layout12, nb (u / 8) (by omega), ite_mul, one_mul, zero_mul, sum_ite_eq', finsetSum_coeff,
    coeff_monomial, add_right_inj, mem_range, h16, if_true]
  rw [if_pos (by simp only [p0]; omega), up]
  exact congrArg (wires key) (by simp only; omega)

/-- The hypothesis hc of ls_P holds at both sets, with the statement read from words 4..7 of the first message;
if the statement is the image of a key, rows of degree at most d satisfy the relation. -/
theorem ls_P_hyps : ∀ s ∈ [(3328, 15), (1024, 20)],
    ∃ (pb : List K → Pub K LL (Fin s.1) (Fin 4) Unit Unit 18 3 2 5 3) (ly : Layout (Fin 4) 18 3 2 5), ∀ ws,
      let q := fun i => unpack (ws.getD (4 + i / 8 % 4) 0) ⟨i % 8, by omega⟩
      (Compiles (fx23 (pb ws)) ly q ∧ (pb ws).d = 8 + s.2 - 1 ∧
        Function.Injective (pb ws).x ∧ Function.Injective (pb ws).hp ∧ ∀ j,
          (pb ws).rd ((Nc (8 + s.2 - 1) 0 (8 + s.2 - 1)).map (algebraMap K LL)) j = if j = fun _ => true then 1 else 0) ∧
      ∀ key, (∀ i < 32, pk key i = q i) → ∃ F : Fin 18 → K[X], (∀ r, (F r).natDegree ≤ 8 + s.2 - 1) ∧ (fx23 (pb ws)).Rel F :=
  fun s hs => by
  obtain ⟨xc, fc, sx, sf, hx, hf⟩ := coef_ex
  obtain ⟨cf, ly, sA, sB, sC, sL, h⟩ := inst_P (N := s.1) (l := s.2) (by
    rcases (by simpa using hs : s = (3328, 15) ∨ s = (1024, 20)) with rfl | rfl <;> decide) rowNo xc fc sx sf hx hf
  exact ⟨_, ly, fun ws => (h ws 0).2⟩

/-- sim_cut on the layout of a key. The real coins are echo with rho = 0, which sim does not allow, and the extension
is echo. Cut after the last zerocheck round, what is shown is uniform, and given it rows 0..3 at position 100
take each value with at most 2^-256. -/
theorem sim_cut_closed (key : ℕ → B) : ∃ kr : _ → Coins K LL (Fin 3328) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 15,
    let sent := fun T => (layAt 15 key).sent (kr T) (fun p => om be 12 p) (fun i => Nc i 0 i)
      (fun j => Nc (nx (l := 15) (.inr j)) 0 (nx (l := 15) (.inr j))) (fun _ => true) T
    let u := fun w => pr fun v : Sent K LL (Fin 14) (Fin 2) 3 2 5 3 3 3 5 15 fun _ => true => v.1 = w
    (∀ T, kr T = { echo (sent T) with ρ := 0 }) ∧ ∀ w, pr (fun T => (sent T).1 = w) = u w ∧ ∀ c : Fin 4 → K,
      pr (fun T => (sent T).1 = w ∧ (fun i : Fin 4 => ((layAt 15 key).row (fun i => Nc i 0 i)
        (fun j => Nc (nx (l := 15) (.inr j)) 0 (nx (l := 15) (.inr j))) T (i.castLE (by omega))).eval (om be 12 100)) = c) ≤
        u w / 2 ^ 256 := by
  choose run fix _ using (layAt 15 key).run_unique (fun p : Fin 3328 => om be 12 p) (fun i => Nc i 0 i)
    (fun j => Nc (nx (l := 15) (.inr j)) 0 (nx (l := 15) (.inr j))) (fun _ => true) (fun v => { echo v with ρ := 0 })
    fun t v v' h => have e := echo_hyps.1 t v v' h; ⟨e.Γ, e.τ, e.r, e.c, e.χ, e.δ1, e.θ, e.δ2, fun _ _ => rfl, e.J⟩
  have b := basis_ok (fun i : Fin 15 => Nc i 0 i) fun i => cantor_deg i
  refine ⟨fun T => { echo (run T) with ρ := 0 }, fun T => by simp only [fix], fun w => And.imp_right (fun h c => ?_)
    ((layAt 15 key).sim_cut _ (points_inj 3328 (by norm_num))
    _ b.1 b.2 _ (fun _ => true) (bits 0) (cantor_deg 15) (fun i => i.castLE (by omega)) (fun f i => ?_) (fun s s' ζ a o i j hj => ?_)
    echo (fun v => eqv_top _ (echo_hyps.2.1 v)) echo_hyps.1 (fun _ => 6) (·.1)
    (fun v v' h => Prod.ext (h.mq (by omega)) (funext fun i => h.mz i (by omega))) _ (fun T => ?_) w)⟩
  · have := h 100 (fun v _ i => by
      simp only [echo]
      split_ifs <;> exact fun e => by have := congrArg Fin.val e; simp at this; omega) c
    rwa [card_K, Fintype.card_fin, Nat.cast_pow, ← pow_mul, Nat.cast_ofNat, mul_one_div] at this
  · have n : ¬ ∃ x, loc x = (i.castLE (by omega), bits 0) := fun ⟨x, e⟩ => loc_off.2 x i e
    show tblS _ _ _ _ = _
    rw [tblS, Function.extend_apply' _ _ _ n, dif_pos ⟨i.2, rfl⟩]; rfl
  · show tblS _ _ _ _ = tblS _ _ _ _
    by_cases n : ∃ x, loc x = (i.castLE (by omega), j)
    · obtain ⟨x, e⟩ := n
      rw [tblS, tblS, ← e, loc_inj.extend_apply, loc_inj.extend_apply]
    · rw [tblS, tblS, Function.extend_apply' _ _ _ n, Function.extend_apply' _ _ _ n, dif_neg fun h => hj h.2,
        dif_neg fun h => hj h.2]
  · rw [fix T]; constructor <;> intros <;> first | omega | rfl | exact ⟨rfl, rfl⟩

/-- A layout with the byte format's forms, as fmt_weights and shared_hints_fmt take it, and coefficients Kc for it. -/
theorem fmt_hyps (wv : Fin 14 → Cube 3 → K) (pw : Cube 3 → K) (rw : Cube 4 ⊕ Unit → Rows (Fin 14) Unit (Fin 2)) :
    ∃ (z : Lay K LL (Fin 4) Unit (Fin 14) Unit (Fin 2) (Fin 4 → K) 3 2 5 3 3 3) (xc fc : ℕ → US × Fin 8 → B)
      (em : (Fin 3 × Cube 2 × Cube 5 × Fin 4) ⊕ Unit ↪ Cube 11) (Kc : (Cube 4 ⊕ Unit) × Cube 3 → ℕ → Cube 11 → LL),
      (∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, xc u b * byt tw b = xin (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u) ∧
      (∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, fc u b * byt tw b = fcl (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u) ∧
      z.φ = frob ∧ (∀ t b h, z.A t b h = lvS (t, b, h) • fL' fun β => eL (xc (ixS (t, b, h)) β)) ∧
      (∀ t b h, z.B t b h = lvS (t, b, h) • fB (wbS (ixS (t, b, h)))) ∧
      (∀ t b h, z.C t b h = lvS (t, b, h) • fC (wbS (ixS (t, b, h))) (xc (ixS (t, b, h)))) ∧
      (∀ x, z.Lin x = fL' fun β => pack16 fun i => fc i β) ∧ ∀ s J y, Kc s J (em y) =
        coefA (fun u => wbS (ixS u)) (fun u => xc (ixS u)) (fun _ β => pack16 fun i => fc i β) y (rw s.1, s.2) J := by
  obtain ⟨xc, fc, sx, sf, hx, hf⟩ := coef_ex
  obtain ⟨sA, sB, sC, sL, -⟩ := format_all 1024 20 rowNo 0 xc fc sx sf hx hf
  obtain ⟨em⟩ : Nonempty ((Fin 3 × Cube 2 × Cube 5 × Fin 4) ⊕ Unit ↪ Cube 11) := Function.Embedding.nonempty_of_card_le (by simp [Cube])
  exact ⟨layS wv (fun _ j => algebraMap K LL (pw j)) _ _ _ _ sA sB sC sL, xc, fc, em, fun s J => Function.extend em _ 0, hx, hf, rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun s J y => em.injective.extend_apply _ _ y⟩
end AesProofSig
#print axioms AesProofSig.ls_aes_M_hyps
#print axioms AesProofSig.ls_P_hyps
#print axioms AesProofSig.sim_cut_closed
#print axioms AesProofSig.fmt_hyps
