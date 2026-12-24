import ServiceChild.HonestCells
import RecursiveGate.HonestEncoder
/-! The honest log of the service child: whole honest trees under the mask make the committed table the decode. -/
set_option linter.deprecated false
namespace CompiledCircuits.ServiceLog
open TowerField TowerProofs TowerProofs.HiddenFolds CompiledCircuits.IndexedVerifierText RecursiveGate RecursiveGate.HonestCodewords LedgerRules.ChainCircuits Finset Classical
open RecursiveVerifier.ProductDecider (φ_add φ_mul φ_kf)
open LedgerRules.BackendDecider (F Fs Ws kf)
local notation "ψ" => RecursiveVerifier.ProductDecider.φ
/-- coefficients at multiples of 2^e -/
noncomputable def lift (e : ℕ) (G : ℕ → FF) (i : ℕ) : FF := if i % 2 ^ e = 0 then G (i / 2 ^ e) else 0
variable {e m : ℕ} {G : ℕ → FF}
theorem lift_row (l : e ≤ m) (i ρ) : lift e G (i + 2 ^ m * ρ) = lift e (fun j => G (j + 2 ^ (m - e) * ρ)) i := by
  rw [lift, lift, show 2 ^ m = 2 ^ e * 2 ^ (m - e) by rw [← pow_add]; congr 1; omega, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity)]
theorem lift_ev (k) {x} (h : x < 2 ^ 32) : ∑ i ∈ range (2 ^ e * k), xw (ptE x) i * lift e G i = ∑ i ∈ range k, xw (ptE (x / 2 ^ e)) i * G i := by
  simp only [mul_comm (xw _ _)]; rw [RecursiveVerifier.xw_sum, RecursiveVerifier.σ_ptE _ h]
  refine sum_congr rfl fun j _ => congrArg (· * _) ((sum_eq_single_of_mem 0 (mem_range.2 (by positivity)) fun i a b => ?_).trans ?_)
  · rw [lift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 a), if_neg b, zero_mul]
  · rw [lift, zero_add, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ (by positivity), RecursiveVerifier.xw_zero, mul_one]
theorem rp_eq {u : AgreeCount.Sh} (d : 13 ≤ u.d ∧ u.d ≤ 15) (l : e ≤ 6) (x) : rpM 6 (.ofNat 64 (64 - 2 ^ e)) u x = 2 ^ e * (x / 2 ^ e) := by
  rw [rpM]; obtain ⟨c, d⟩ := d; generalize u.d = n at *
  have a : (BitVec.ofNat 64 (64 - 2 ^ e) ^^^ .ofNat 64 (2 ^ n - 2 ^ 6)).toNat = 2 ^ e * (2 ^ (n - e) - 1) := by interval_cases n <;> interval_cases e <;> decide
  have b : x % 2 ^ n &&& 2 ^ e * (2 ^ (n - e) - 1) = 2 ^ e * (x % 2 ^ n / 2 ^ e) := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    by_cases c : e ≤ i <;> by_cases i < n <;> simp [*] <;> omega
  rw [a, b]; interval_cases n <;> interval_cases e <;> omega
theorem fFo : ∀ (l : List FF) f, AgreeCount.fF l f = HiddenFolds.fF l f
  | [], _ => rfl
  | _ :: l, _ => fFo l _
/-- one level back -/
theorem back {u : AgreeCount.Sh} {dec k U l rs g} (z : e ≤ 6 ∧ 6 ≤ u.m ∧ (13 ≤ u.d ∧ u.d ≤ 15) ∧ u.k = 2 ^ e * k ∧ u.a ≤ u.t * 2 ^ u.d ∧ u.t ≤ 64 ∧ rs.length = u.R) (hs : ∀ i, k ≤ i % 2 ^ (u.m - e) ∨ 2 ^ u.R ≤ i / 2 ^ (u.m - e) → G i = 0)
    (ho : ∀ X < u.t * 2 ^ (u.d - e), ∃ s, U[l]?.bind (· (2 ^ e * X)) = some s ∧ ∀ ρ < 2 ^ u.R, dec s ρ = ∑ i ∈ range k, xw (ptE X) i * G (i + 2 ^ (u.m - e) * ρ))
    (hg : ∀ i < u.k, g i = lift e (fun i => fF rs (fun ρ => G (i + 2 ^ (u.m - e) * ρ)) 0) i) : let L := AgreeCount.lv u dec (rpM 6 (.ofNat 64 (64 - 2 ^ e)) u); L.Back ptE (L.orc U l) rs g (lift e G) := by
  obtain ⟨a, b, d, c, f, t, r⟩ := z; intro L
  have p : 2 ^ u.m = 2 ^ e * 2 ^ (u.m - e) := by rw [← pow_add]; congr 1; omega
  have o : ∀ x : Fin L.n, x.1 < 2 ^ 32 ∧ ∃ s, L.orc U l x = some s ∧ ∀ ρ < 2 ^ u.R, s ρ = ∑ i ∈ range k, xw (ptE (x / 2 ^ e)) i * G (i + 2 ^ (u.m - e) * ρ) := fun x => by
    have y : x.1 < u.t * 2 ^ u.d := x.2; have := Nat.mul_le_mul t (Nat.pow_le_pow_right two_pos d.2)
    obtain ⟨s, v, w⟩ := ho (x / 2 ^ e) (Nat.div_lt_of_lt_mul (by rwa [mul_left_comm, ← pow_add, show e + (u.d - e) = u.d by omega]))
    exact ⟨by omega, dec s, by rw [← rp_eq d a] at v; exact congrArg (Option.map dec) v, w⟩
  have q : L.ag ptE 0 (fun x => (L.orc U l x).map (AgreeCount.fF rs)) g = univ := eq_univ_of_forall fun x => mem_filter.2 ⟨mem_univ _, by
    obtain ⟨y, s, v, w⟩ := o x; refine ⟨_, congrArg (Option.map (AgreeCount.fF rs)) v, fun ρ n => ?_⟩; cases Nat.lt_one_iff.1 n
    rw [AgreeCount.Lv.row, cmb_ev]; refine (sum_congr rfl fun i n => congrArg (xw _ i * ·) (hg i (mem_range.1 n))).trans ?_
    rw [c, lift_ev _ y, fFo]
    simp only [fF_eq, zero_add, mul_sum, r]; rw [sum_comm]
    exact sum_congr rfl fun ρ n => by rw [w ρ (mem_range.1 n), mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..⟩
  refine ⟨by rw [q, card_univ, Fintype.card_fin]; exact f, fun i n => ?_, fun x _ => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  · unfold lift; split; swap; rfl
    refine hs _ (n.imp (fun n => ?_) fun n => by rwa [Nat.div_div_eq_div_mul, ← p])
    rw [← Nat.mod_mul_right_div_self, ← p]; exact (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm, ← c]; exact n)
  · obtain ⟨y, s, v, w⟩ := o x
    exact ⟨s, v, fun ρ n => by rw [AgreeCount.Lv.row, cmb_ev, w ρ n, ← lift_ev _ y, ← c]; exact sum_congr rfl fun i _ => congrArg _ (lift_row (m := u.m) (by omega) i ρ)⟩
theorem fold_eq : ∀ r f i, ψ (fold r f i) = fF (r.map ψ) (fun j => ψ (f j)) i
  | [], _, _ => rfl
  | _ :: r, _, _ => by rw [fold, fold_eq r]; simp only [φ_add, φ_mul, List.map_cons, HiddenFolds.fF, HiddenFolds.steps, List.length_map]; rfl
theorem tw_eq (w) : eu (tw w) = ∑ z ∈ range 32, TF z * if ChildRows.tb w z then 1 else 0 := by
  rw [tw, eu_xsum]; exact sum_congr rfl fun z m => by split; exacts [by rw [bts, tab_get _ _ (mem_range.1 m), mul_one]; rfl, by rw [mul_zero]; exact ek_0]
theorem tw_fix (w) : φ (eu (tw w)) = eu (tw w) := by rw [tw_eq, map_sum]; exact sum_congr rfl fun z _ => by rw [map_mul, φ_TF]; split <;> simp
theorem tw0 : eu (tw 0) = 0 := by simp [tw_eq, ChildRows.tb_zero]
theorem cd_tw (w) {z} (l : z < 32) : cd (eu (tw w)) z = 1 ↔ ChildRows.tb w z = true := by
  have a := (cd_ex.choose_spec.2 _ (tw_fix w)).symm.trans (tw_eq w); have b := cd_ex.choose_spec.1 (eu (tw w))
  have := @TF_ind {i | cd (eu (tw w)) i = 1} {i | ChildRows.tb w i = true} (by
    simp only [sum_filter]; simp only [sum_range, mul_ite, mul_one, mul_zero] at a; rw [← a]
    exact sum_congr rfl fun i _ => by unfold cd; rcases b i with y | y <;> simp [y])
  simpa using Finset.ext_iff.1 this ⟨z, l⟩
theorem xw_fix (x i) : φ (xw (ptE x) i) = xw (ptE x) i := by
  have : ∀ b, φ (σ^[b] (ptE x)) = σ^[b] (ptE x) := fun b => by induction b with | zero => exact φ_pt x | succ b h => rw [Function.iterate_succ_apply', σ, map_add, map_mul, h]
  rw [xw_eq i i _ Nat.lt_two_pow_self, map_prod]; exact prod_congr rfl fun b _ => by split; exacts [this b, map_one _]
variable {E : Array Cx} {find : UInt64 → ℕ} {N : TowerProofs.CellExtract.HF} {S : Ws} {R : List (List Rows.In)} {D cl} (H : Lst E find D cl)
local notation "U" => List.mapIdx (Fmt.tab N.fmt D ()) R
include H in
theorem lvB_ok {l d t W n row} (z : e ≤ 6 ∧ (d ≤ 15 ∧ t ≤ rung(45, 61)) ∧ n ≤ 2 ^ (15 - e) ∧ l < R.length) (h : lvB E find N e l d t W n (R.getD l []) row = true) :
    ∀ X < t * 2 ^ (d - e), ∃ s, (U)[l]?.bind (· (2 ^ e * X)) = some s ∧ ∀ a < W, wdE s a = ∑ i ∈ range n, xw (ptE X) i * eu (row a i) := fun X x => by
  have p := Nat.mul_le_mul z.2.1.2 (Nat.pow_le_pow_right two_pos (show d - e ≤ 15 - e by omega))
  have q : 2 ^ (15 - e) ≤ 2 ^ 15 := Nat.pow_le_pow_right two_pos (by omega)
  have y : np (sp e) = rung(48, 64) * 2 ^ (15 - e) + 2 := rfl
  simp only [lvB, Array.all_eq_true_iff_forall_mem] at h
  have := of_decide_eq_true (List.all_eq_true.1 (h _ (Array.mem_of_getElem? ((par_get _ _ (X / 2 ^ (15 - e))).trans (if_pos (Nat.lt_succ_of_le (Nat.div_le_div_right x.le)))))) (X % 2 ^ (15 - e)) (List.mem_range.2 (Nat.mod_lt _ (by positivity))))
  rw [Nat.div_add_mod'] at this
  refine ⟨_, by rw [List.getElem?_mapIdx, List.getElem?_eq_getElem z.2.2.2, ← List.getD_eq_getElem _ []]; exact opnX_ok H (this x), fun a b => ?_⟩
  rw [wdE, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range, tab_get _ _ b, tab_get _ _ b]
  exact enc_at (by omega) _ z.2.2.1 (by omega)
theorem tab_out {α n i} (f : ℕ → α) (d) (h : n ≤ i) : (tab n f).getD i d = d := by simp [tab, h]
theorem g0_eq (i) : eu ((g0 e S).getD i 0) = eu (tw (sy e S i)) := by
  by_cases h : i < 2 ^ (15 - e) * 128; rw [g0, tab_get _ _ h]
  rw [g0, tab_out _ _ (by omega), sy, if_neg fun y => h (Nat.lt_mul_of_div_lt y.2 (by positivity) |>.trans_eq (mul_comm ..)), tw0]; exact ek_0
theorem kf0 (i) : ψ (kf ((g0 e S).getD i 0)) = eu (tw (sy e S i)) := (φ_kf _).trans (g0_eq i)
theorem gN_eq {r} {G : ℕ → F} {i} (l : e ≤ m) (h : i < 2 ^ m) : lift e (fun i => ψ ((gN e m r G).getD i 0)) i = lift e (fun i => fF (r.map ψ) (fun ρ => ψ (G (i + 2 ^ (m - e) * ρ))) 0) i := by
  unfold lift; dsimp only; rw [gN, tab_get _ _ (Nat.div_lt_of_lt_mul (by rwa [← pow_add, show e + (m - e) = m by omega])), fold_eq]
theorem dec3_ok {nr n X ρ s} {A : Fs} (h : ∀ a < 3 * nr, wdE s a = ∑ i ∈ range n, xw (ptE X) i * eu (rN e m A a i)) (z : nr ≤ ρ → ∀ i, ψ (A.getD (i + 2 ^ (m - e) * ρ) 0) = 0) :
    dec3 nr s ρ = ∑ i ∈ range n, xw (ptE X) i * ψ (A.getD (i + 2 ^ (m - e) * ρ) 0) := by
  unfold dec3 trunc; by_cases c : ρ < nr; swap
  · rw [sum_eq_zero fun i _ => by rw [if_neg (by omega), mul_zero], sum_eq_zero fun i _ => by rw [z (by omega), mul_zero]]
  rw [sum_congr rfl fun j b => by have := mem_range.1 b; rw [if_pos (by omega), h _ (by omega), mul_sum], sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_range_succ, range_zero, sum_empty, rN, Nat.mul_add_div three_pos, Nat.mul_add_mod]; generalize A.getD _ 0 = y
  show _ = _ * (eu y.a + eu y.b * yF + eu y.c * yF ^ 2); simp [crd]; ring
theorem half (c p q : FF) : p + c * q + c * (p + c * q + (p + (c + 1) * q)) = p ∧ p + c * q + (p + (c + 1) * q) = q := ⟨by linear_combination c * (p + q + c * q) * f2, by linear_combination (p + c * q) * f2⟩
theorem brg : AgreeCount.ptE = ptE ∧ AgreeCount.dec0 = dec0 ∧ AgreeCount.dec3 = dec3 := ⟨rfl, rfl, rfl⟩
include H in
attribute [local irreducible] gN g0 tw sy lvB AgreeCount.Lv.Back xw eu ek in
/-- THE DECODE -/
theorem decB_ok {C f x} (h : decB E find N e S R C f = true) (μ : x.getD 54 0 = .ofNat 64 (64 - 2 ^ e)) : DecU [AgreeCount.u1, AgreeCount.s2] AgreeCount.u0 64 6 54 (U) (x, C.map (·.map ψ), f) (lift e fun i => eu (tw (sy e S i))) := by
  simp only [decB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨l, r, c⟩, a0⟩, a1⟩, a2⟩, a3⟩ := h
  obtain ⟨c0, c1, c2, rfl⟩ := List.length_eq_three.1 ((List.length_map _).symm.trans (congrArg List.length c))
  simp only [List.map, List.cons.injEq, List.getD_cons_zero, List.getD_cons_succ] at c a1 a2 a3
  have w : ∀ j, e ≤ j → 2 ^ e * 2 ^ (j - e) = 2 ^ j := fun j u => by rw [← pow_add]; congr 1; omega
  have v : ∀ j k, e ≤ j → 2 ^ (j + k - e) = 2 ^ (j - e) * 2 ^ k := fun j k u => by rw [← pow_add]; congr 1; omega
  have y0 : ∀ i, 480 * 2 ^ (6 - e) ≤ i % 2 ^ (15 - e) ∨ 2 ^ 7 ≤ i / 2 ^ (15 - e) → eu (tw (sy e S i)) = 0 := fun i u => by rw [sy, if_neg (by omega), tw0]
  have hs : ∀ j r G, e ≤ j → ∀ i, 2 ^ (j - e) ≤ i % 2 ^ (j - e) ∨ 2 ^ 4 ≤ i / 2 ^ (j - e) → ψ ((gN e (j + 4) r G).getD i 0) = 0 := fun j r G u i n => by
    rw [gN, tab_out _ _ (by rw [v j 4 u, mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).1 (n.resolve_left (Nat.mod_lt _ (by positivity)).not_ge))]; exact iF_zero
  have n1 := fun i => gN_eq (e := e) (m := 15) (r := c0) (G := fun i => kf ((g0 e S).getD i 0)) (i := i) (by omega); have h1 := hs 11 c0 (fun i => kf ((g0 e S).getD i 0)) (by omega)
  have z1 : ∀ j, 480 * 2 ^ (6 - e) ≤ j → ψ ((gN e 15 c0 fun i => kf ((g0 e S).getD i 0)).getD j 0) = 0 := fun j u => by
    by_cases q : j < 2 ^ (15 - e); swap; rw [gN, tab_out _ _ (by omega)]; exact iF_zero
    rw [gN, tab_get _ _ q, fold_eq, fF_eq]; exact sum_eq_zero fun k _ => mul_eq_zero_of_right _ ((kf0 _).trans (y0 _ (.inl (by rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q]))))
  simp only [kf0, Nat.reduceAdd] at n1 h1; generalize (gN e 15 c0 fun i => kf ((g0 e S).getD i 0)) = G1 at *
  have n2 := fun i => gN_eq (e := e) (m := 11) (r := c1) (G := (G1.getD · 0)) (i := i) (by omega); have h2 := hs 7 c1 (G1.getD · 0) (by omega)
  simp only [Nat.reduceAdd] at h2; generalize gN e 11 c1 (G1.getD · 0) = G2 at *
  have n3 := fun i => gN_eq (e := e) (m := 7) (r := c2) (G := (G2.getD · 0)) (i := i) (by omega)
  unfold DecU lvK IndexedVerifierText.L0; rw [brg.1, brg.2.1, brg.2.2]; simp only [μ, List.map, AgreeCount.Dec, List.tail_cons, List.headD_cons]
  refine ⟨_, ⟨_, back (G := fun i => ψ (G2.getD i 0)) ⟨l, by decide, by decide, (w 7 (by omega)).symm, by decide, by decide, (List.length_map _).trans c.2.2.1⟩ h2 (fun X x => (lvB_ok H ⟨l, by omega, Nat.pow_le_pow_right two_pos (by omega), by omega⟩ a2 X x).imp fun s y => ⟨y.1, fun ρ n => dec3_ok (nr := 16) y.2 fun u => absurd n u.not_gt⟩) fun i n => (if_pos n).trans (Eq.trans ?_ (n3 i n)),
    back (G := fun i => ψ (G1.getD i 0)) ⟨l, by decide, by decide, (w 11 (by omega)).symm, by decide, by decide, (List.length_map _).trans c.2.1⟩ h1 (fun X x => (lvB_ok H ⟨l, by omega, Nat.pow_le_pow_right two_pos (by omega), by omega⟩ a1 X x).imp fun s y => ⟨y.1, fun ρ n => dec3_ok (nr := 15) y.2 fun u i => z1 _ (by erw [v 6 5 l]; nlinarith [Nat.two_pow_pos (6 - e)])⟩) n2⟩,
    back ⟨l, by decide, by decide, by rw [mul_left_comm, w 6 l]; rfl, by decide, by decide, (List.length_map _).trans c.1⟩ y0 (fun X x => (lvB_ok H ⟨l, by omega, by rw [v 6 9 l]; omega, by omega⟩ a0 X x).imp fun s y => ⟨y.1, fun ρ n => ?_⟩) fun i n => n1 i (n.trans (by decide))⟩
  · rw [show dE f i = ψ (f3 f i) from rfl, a3 i n]; unfold lift; split; exacts [rfl, iF_zero]
  · have b : φ (ek (cbK 32)) = ek (cbK 32) + 1 := cb_pow (n := 5) le_rfl le_rfl
    have t : ∀ j, φ (∑ i ∈ range (480 * 2 ^ (6 - e)), xw (ptE X) i * eu (tw (sy e S (i + 2 ^ (15 - e) * j)))) = ∑ i ∈ range (480 * 2 ^ (6 - e)), xw (ptE X) i * eu (tw (sy e S (i + 2 ^ (15 - e) * j))) := fun j => by simp only [map_sum, map_mul, xw_fix, tw_fix]
    have n : ρ < 128 := n; have u := y.2 (ρ / 2) (by omega)
    simp only [r0, eu_xor, eu_km, g0_eq, mul_add (xw _ _), sum_add_distrib, mul_left_comm (xw _ _) (eu ⟨cbK 32⟩), ← mul_sum] at u
    unfold dec0 trunc; dsimp only; rw [if_pos (show ρ / 2 < 64 by omega), u, map_add, map_mul, t, t, show eu ⟨cbK 32⟩ = ek (cbK 32) by rw [eu], b]; split
    exacts [by rw [show 2 * (ρ / 2) = ρ by omega]; exact (half ..).1, by rw [show 2 * (ρ / 2) + 1 = ρ by omega]; exact (half ..).2]
theorem ofB_cg {β γ} : ∀ n, (∀ z < n, β z = γ z) → ChildRows.ofB β n = ChildRows.ofB γ n
  | 0, _ => rfl
  | n + 1, h => by rw [ChildRows.ofB, ChildRows.ofB, h n (by omega), ofB_cg n fun z l => h z (by omega)]
/-- the table of the decode is the committed table -/
theorem tab_eq (pk x) : ChildRows.tabOf 12 pk x ((ServiceTables.RH pk).W (lift e fun i => eu (tw (sy e S i)))) = ⟨2 ^ 12, TX e S, ChildRows.port x, pk, QuadByteHash.p12⟩ := by
  have l : ∀ a b, limb a b = ChildRows.ofB (fun z => ChildRows.tb (if z < 32 then a else b) (z % 32)) 64 := fun a b => by unfold limb; split; swap; rfl; obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; decide +kernel
  have s : ∀ i, lift e (fun i => eu (tw (sy e S i))) i = eu (tw (sv e S i)) := fun i => by unfold lift sv; split; exacts [rfl, tw0.symm]
  refine congrArg (ChildRows.Tab.mk _ · _ _ _) (funext₂ fun n a => Eq.trans ?_ (l ..).symm)
  refine ofB_cg _ fun z u => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ?_)
  show cd (lift e _ (OracleLayers.gath kp ((z + 64 * a) / 2 ^ 5 + 2 ^ 10 * n))) ((z + 64 * a) % 2 ^ 5) = 1 ↔ _
  rw [s, show (z + 64 * a) % 2 ^ 5 = z % 32 by omega, cd_tw _ (Nat.mod_lt _ (by omega))]; split
  exacts [by rw [show (z + 64 * a) / 2 ^ 5 = 2 * a by omega], by rw [show (z + 64 * a) / 2 ^ 5 = 2 * a + 1 by omega]]
#print axioms decB_ok
#print axioms tab_eq
end CompiledCircuits.ServiceLog
