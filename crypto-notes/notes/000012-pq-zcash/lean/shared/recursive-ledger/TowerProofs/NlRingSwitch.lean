import TowerProofs.NlRounds
import TowerProofs.XorGraphs
/-! GeneratorTree.H0: the top weight, and the value after the layers and the ring switch. -/
open Finset
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier.GeneratorTree
open IP CellTableRel NL Cx
open FamilyFormats (Cell0)
attribute [local irreducible] instFintypeQ pull NL.glue
variable {π : FamilyFormats.Par} {ρ : ℕ → Q} {s : NL} {pm inst : ℕ → ℕ}
local notation "C0" => cx π ρ
theorem TH_eq : ∀ i < 64, TH.getD i 0 = thQ ^ i := fun i => by
  induction i with
  | zero => exact fun _ => by decide +kernel
  | succ i ih => intro l; rw [pow_succ, ← ih (by omega)]; exact (by decide +kernel : ∀ i < 63, TH.getD (i + 1) 0 = TH.getD i 0 * thQ) i (by omega)
theorem t5_a5 : ∀ a < 320, (t5 a < 320 ∧ a5 (t5 a) = a) ∧ (a5 a < 320 ∧ t5 (a5 a) = a) ∧ t5 a % 5 = a / 16 / 4 ∧ t5 a / 5 % 4 = a / 16 % 4 ∧ t5 a / 5 / 4 % 4 = a % 16 / 4 ∧ t5 a / 5 / 4 / 4 % 4 = a % 16 % 4 := by decide +kernel
theorem gR (f : ℕ → Tm) {n i} (h : i < n) : g ((NL.R n).map f) i = f i := by simp [g, NL.R, h]
theorem rp_val {v l L o} (h : (C0).RRs [5, 4, 4, 4] v l L o) {i n} (c : i < n ∧ n ≤ 320) : (C0).D (g ((t4 (L.map (·.P))).take n) i) = wt rad.P o.1 (t5 i) := by
  obtain ⟨o, _⟩ := o; obtain ⟨a, -, -, b⟩ := h
  rw [show g (List.take n _) i = g (t4 (L.map (·.P))) i by simp [g, List.getElem?_take, c]]
  match L, o, a, b with
  | _, [(_, _), (_, _), (_, _), (_, _)], rfl, .cons p (.cons q (.cons r (.cons t .nil))) =>
    obtain ⟨-, -, e1, e2, e3, e4⟩ := t5_a5 i (by omega); simp only [RL1] at p q r t
    simp only [t4, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, wt, e1, e2, e3, e4]
    rw [D_tn (m := 16) _ (by rw [tn_len, r.2.1, t.2.1]) (by omega), D_tn _ q.2.1 (by omega), D_tn _ t.2.1 (by omega), (p.2.2 _ (by omega)).2, (q.2.2 _ (by omega)).2, (r.2.2 _ (by omega)).2, (t.2.2 _ (by omega)).2]; ring
def Ψ (n : ℕ) (W t S : ℕ → Q) : (ℕ → ℕ → ℕ → Q) →ₗ[Q] Q where
  toFun F := ∑ d ∈ range 16, ∑ u ∈ range 320, ∑ I ∈ range n, W u * (t I * F I u d) * S d
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem Ψ_wf {n W t S c} (z : ∀ I, n ≤ I → t I = 0) (h : c % 256 < 200) : Ψ n W t S (wf thQ inst c) = t (inst (c / 256)) *
    ((∑ i ∈ range 8, thQ ^ (8 * i) * W (t5 (8 * ((c % 256 - 122) / 2) + i))) * ∑ i ∈ range 8, thQ ^ i * S (8 * ((c % 256 - 122) % 2) + i)) := by
  rw [show wf thQ inst c = ∑ b ∈ range (8 * 8), fun J y d => if (J, y, d) = (inst (c / 256), pl (c % 256) b) then thQ ^ b else 0 by funext J y d; simp only [wf, Finset.sum_apply], map_sum, sum_mul_range, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i a => ?_
  rw [mul_sum]; refine sum_congr rfl fun k b => ?_
  have a := mem_range.1 a; have b := mem_range.1 b; have m := mem_product.1 (pl_mem (b := i * 8 + k) rfl h (by omega))
  have e : pl (c % 256) (i * 8 + k) = (t5 (8 * ((c % 256 - 122) / 2) + i), 8 * ((c % 256 - 122) % 2) + k) := by rw [pl]; congr 3 <;> omega
  rw [e] at m ⊢
  simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq']
  split
  · simp only [sum_ite_eq', m.1, m.2, if_true]; rw [pow_add, Nat.mul_comm i]; ring
  · next u => simp [z _ (by simpa using u)]
theorem h0b (S : s.Sh) (hd : (C0).HD s) (hg : (C0).HG s pm inst) (gc : ∀ k sl I, ∀ x ∈ s.G pm k sl I, 166 ≤ x.1 % 256 ∧ x.1 % 256 < 166 + s.nwd) (g44 : ∀ k sl I, 44 ≤ sl → s.G pm k sl I = []) (i0 : inst (pm 0) = 0) :
  ∀ x a a3 a2 a1 a0 X3 X2 X1 X0 et L0 o y m (c : Cell0 π) b, a.w = Array.replicate 10496 0 → a.rs = [] → RC π ρ s x 3 a a3 X3 → RC π ρ s x 2 a3 a2 X2 → RC π ρ s x 1 a2 a1 X1 → RC π ρ s x 0 a1 a0 X0 →
    (C0).RRs [5, 4, 4, 4] X0.v X0.l L0 o → Got ρ 32 b y m c → (∀ z ∈ a3.r, (C0).D (z * (z + 1)) ≠ 0) → let N := N0 π s pm inst
    o.2.1 + ∑ d ∈ range 16, TowerProofs.dot 320 (wt rad.P o.1) (fun u => N.nW 0 X0 u d + mle X0.r fun _ => N.nW 1 X1 u d + mle X1.r fun _ => N.nW 2 X2 u d + mle X2.r fun I => N.nW 3 X3 u d +
      (∑ k ∈ range 3, X3.k k * X3.fd (fun J p => N.gl k ((C0).D et) J p I u d) + X3.c2 * ∑ i ∈ range 16, X3.mo i * N.pf i I u d) / eqT X3.r I) * dK m d +
      ∑ j ∈ range 16, sgQ π c j * ∑ d ∈ range 16, cbQ d * dK m d ^ 2 ^ j = (C0).D (s.vT a0 et L0 y) := by
  rintro x a a3 a2 a1 a0 X3 X2 X1 X0 et L0 o y m c b aw ar ⟨pb, l3, r3, s3, -, -, i3, w3, p3, c3, q3, -⟩ ⟨_, l2, r2, s2, -, -, i2, w2, -, c2, q2, -⟩ ⟨_, -, -, s1, -, -, i1, w1, -, c1, q1, -⟩ ⟨_, -, -, s0, -, -, i0', w0, -, c0, q0, v0⟩ R G nz N
  have cl := S.num.2.1
  simp only [if_true, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, if_false, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, add_zero] at c3 q3 c2 q2 c1 q1 c0 q0 v0
  have h3 := w3 ▸ hd.W 3 (by omega) a.w _ _ _ _ _ (by simp [aw]) i3; have h2 := w2 ▸ hd.W 2 (by omega) a3.w _ _ _ _ _ h3.1 i2
  have h1 := w1 ▸ hd.W 1 (by omega) a2.w _ _ _ _ _ h2.1 i1; have h0 := w0 ▸ hd.W 0 (by omega) a1.w _ _ _ _ _ h1.1 i0'
  have sd : ∀ d < 16, (C0).D (g ((NL.R 16).map (ms y)) d) = dK m d := fun d l => by rw [gR _ l, G.ms (by omega)]
  have mc : ∀ (r : List Q) (k : Q), mle r (fun _ => k) = k := fun r k => by simpa [mle_one] using mle_cmul r k fun _ => 1
  have cs : ∀ k < 3, ∀ sl < 44, (C0).D (g a0.cs (44 * k + sl)) = X3.k k * X3.E (s4 (62 * 64 + sl)) ∧ a0.cs.length = 132 := fun k u sl v => by
    have t := (i3.2 k (by omega)).2.2 (62 * 64 + sl) (by omega); have := (i3.2 0 (by omega)).2.1; have := (i3.2 1 (by omega)).2.1; have := (i3.2 2 (by omega)).2.1
    rw [show (62 * 64 + sl) / 64 = 62 by omega, show (62 * 64 + sl) % 64 = sl by omega, mul_comm] at t; rw [c0, c1, c2, c3]
    obtain ⟨l5, -⟩ := i3; generalize a3.lo = lo at *
    match lo, l5 with
    | [z0, z1, z2, _, _], _ =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at *
      refine ⟨?_, by simp [*]⟩
      interval_cases k <;> refine Eq.trans ?_ t <;> simp [g, List.getElem?_append, List.getElem?_take, show sl < 64 by omega, show ¬ 88 + sl < 44 by omega, show 88 + sl - 44 = 44 + sl by omega, *]
  simp only [vT, D_sm, List.cons_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  generalize ho : List.map _ (NL.R s.nwd) = o0
  rw [show (C0).D (s.glue a0 et o0) = _ from hg a0 et o0 a3.r a2.r (by simp [s0, s1, s2, s3, ar]) (by simp [s0, s1, s2, s3, ar]) l3 l2 (List.forall_mem_map.2 fun z u => by simpa using nz z u) (by simp [← ho, NL.R]) (cs 0 (by omega) 0 (by omega)).2
    (by rw [q0, q1, q2, q3]; exact p3.1), show (a0.v.map (C0).D).sum = _ from v0, R.2.1, ← r2, ← r3]
  have l2' : X2.r.length = s.NI := by rw [r2, dl_len, l2]
  have l3' : X3.r.length = s.NI := by rw [r3, dl_len, l3]
  have om : ∀ c, 166 ≤ c % 256 → c % 256 < 166 + s.nwd → Ψ (2 ^ s.NI) (wt rad.P o.1) (fun J => eqT X2.r J / eqT X3.r J) (dK m) (wf thQ inst c) = eqT X2.r (inst (c / 256)) / eqT X3.r (inst (c / 256)) * (C0).D (g o0 (c % 256 - 166)) := fun c u v => by
    rw [Ψ_wf (fun I h => by rw [eqT_big _ _ (l2' ▸ h), zero_div]) (by omega), ← ho, gR _ (by omega), D, den_mul, den_sm, den_sm, List.map_map, List.map_map, show NL.R 8 = List.range 8 from rfl, lsum, lsum]
    refine congrArg (_ * ·) (congrArg₂ (· * ·) (sum_congr rfl fun i h => ?_) (sum_congr rfl fun i h => ?_)) <;> have := mem_range.1 h <;> simp only [Function.comp, den_sc]
    · rw [TH_eq _ (by omega), show den _ _ _ = _ from rp_val R (by omega)]; congr 3; omega
    · rw [TH_eq _ (by omega), show den _ _ _ = _ from sd _ (by omega)]; congr 2; omega
  have A : ∑ d ∈ range 16, ∑ u ∈ range 320, wt rad.P o.1 u * (N.nW 3 X3 u d + N.nW 2 X2 u d + N.nW 1 X1 u d + N.nW 0 X0 u d) * dK m d =
      (C0).D (ipk ((NL.R (8 * s.CLB)).map fun i => ipk ((NL.R 16).map fun j => a0.w.getD (4096 + 64 * (2 * (i / 8) + j / 8) + 8 * (i % 8) + j % 8) 0) ((NL.R 16).map (ms y))) ((t4 (L0.map (·.P))).take (8 * s.CLB))) := by
    rw [sum_comm, D_ipk _ _ (8 * s.CLB) (by simp [NL.R]), sum_nbij' (t := range 320) (g := fun a => ∑ d ∈ range 16, wt rad.P o.1 (t5 a) * (N.nW 3 X3 (t5 a) d + N.nW 2 X2 (t5 a) d + N.nW 1 X1 (t5 a) d + N.nW 0 X0 (t5 a) d) * dK m d) a5 t5
      (fun u h => mem_range.2 (t5_a5 u (mem_range.1 h)).2.1.1) (fun u h => mem_range.2 (t5_a5 u (mem_range.1 h)).1.1) (fun u h => (t5_a5 u (mem_range.1 h)).2.1.2) (fun u h => (t5_a5 u (mem_range.1 h)).1.2)
      (fun u h => by rw [(t5_a5 u (mem_range.1 h)).2.1.2]), ← sum_subset (range_mono (show 8 * s.CLB ≤ 320 by omega)) fun i u v => sum_eq_zero fun d _ => ?_]
    · refine sum_congr rfl fun i u => ?_
      have u := mem_range.1 u
      rw [gR _ u, rp_val R ⟨u, by omega⟩, D_ipk _ _ 16 (by simp [NL.R]), sum_mul]; refine sum_congr rfl fun d v => ?_
      have v := mem_range.1 v; have a1 : 2 * (i / 8) + d / 8 < 78 := by omega
      have a2 : 8 * (i % 8) + d % 8 < 64 := by omega
      rw [gR _ v, sd d v, Nat.add_assoc, h0.2 _ a1 _ a2, h1.2 _ a1 _ a2, h2.2 _ a1 _ a2, h3.2 _ a1 _ a2, show pl (122 + (2 * (i / 8) + d / 8)) (8 * (i % 8) + d % 8) = (t5 i, d) by rw [pl]; congr 2 <;> omega,
        show (C0).D (a.w.getD _ 0) = 0 by rw [aw, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl, zero_add, mul_comm (_ * _) (wt _ _ _), mul_assoc]; rfl
    · have z : ∀ l < 4, ∀ X, N.nW l X (t5 i) d = 0 := fun l h X => sum_eq_zero fun k _ => mul_eq_zero_of_right _ (sum_eq_zero fun p _ => mul_eq_zero_of_right _ (by
        show toK (φ l k p _) = 0
        rw [φ_add h k p (a := fun _ => false) (b := fun _ => false) (fun j e t f => decide_eq_false fun q => by
          have := congrArg a5 (congrArg Prod.fst (Sum.inl.inj q)); simp only [pl] at this; rw [(t5_a5 _ (by omega)).1.2, (t5_a5 _ (mem_range.1 u)).1.2] at this; simp at v; omega) (fun _ _ => rfl), Bool.xor_self]; rfl))
      rw [z 3 (by omega), z 2 (by omega), z 1 (by omega), z 0 (by omega)]; simp
  have B : ∑ j ∈ range 16, sgQ π c j * ∑ d ∈ range 16, cbQ d * dK m d ^ 2 ^ j = (C0).D (ipk ((NL.R 16).map fun j => sm (((NL.R 16).map (ms y)).zipIdx.map fun (x, i) => .sc (s.CB i) (fr x j))) (sgT y)) := by
    rw [D_ipk _ _ 16 (by simp [NL.R])]; refine sum_congr rfl fun j u => ?_
    have u := mem_range.1 u
    rw [gR _ u, sgT, gR _ u, mul_comm, show ((NL.R 16).map (ms y)).zipIdx = (List.range 16).map fun i => (ms y i, i) from rfl, D_sm, List.map_map, List.map_map, lsum, gR _ (by omega), gR _ (by omega), sgQ, G.co (by have := (Fin.ofNat 4 j).2; omega), G.co (by have := (Fin.ofNat 4 (j / 4)).2; omega), show (C0).D (_ * _) = _ from den_mul ..,
      show (Fin.ofNat 4 (j / 4) : ℕ) = j / 4 from Nat.mod_eq_of_lt (by omega)]
    exact congrArg (· * _) (sum_congr rfl fun d v => by simp only [Function.comp, D, den_sc, den_fr, S.cb, G.ms (show 2 * d + 1 < 32 by have := mem_range.1 v; omega)])
  have ls : ∀ (l : TowerField.Lc) I u d, (l.map fun e => CellTableRel.ev thQ ((C0).D et) e.2 • wf thQ inst e.1).sum I u d = (l.map fun e => CellTableRel.ev thQ ((C0).D et) e.2 * wf thQ inst e.1 I u d).sum := fun l I u d => by induction l <;> simp [*]
  have E := congrArg (Ψ (2 ^ s.NI) (wt rad.P o.1) (fun J => eqT X2.r J / eqT X3.r J) (dK m)) (show (fun I u d => ∑ k ∈ range 3, X3.k k * X3.fd (fun J p => N.gl k ((C0).D et) J p I u d) + X3.c2 * ∑ i ∈ range 16, X3.mo i * N.pf i I u d) =
      ∑ k ∈ range 3, ∑ sl ∈ range 44, (X3.k k * X3.E (s4 (62 * 64 + sl))) • ∑ J ∈ range (2 ^ s.NI), eqT X3.r J • ((s.G pm k sl J).map fun e => CellTableRel.ev thQ ((C0).D et) e.2 • wf thQ inst e.1).sum +
        ∑ i ∈ range 16, (if i < 8 + s.xq then X3.c2 * X3.mo i else 0) • wf thQ inst (256 * pm 0 + 168 + i) by
    funext I u d; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ls, mul_assoc, ← mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => congrArg (_ * ·) ?_) ((mul_sum ..).trans (sum_congr rfl fun i _ => by simp only [N, N0, nlQ]; split <;> simp [mul_assoc]))
    rw [Co.fd, TowerProofs.dot, dot_s4, show 4096 = 64 * 64 from rfl, sum_mul_range, sum_eq_single 62 (fun h v n => sum_eq_zero fun i t => ?_) (by simp), ← sum_subset (range_mono (show 44 ≤ 64 by omega)) fun i t n => ?_, sum_congr rfl fun i t => ?_] <;>
      have := mem_range.1 t
    · simp only [N, N0, nlQ, mle_eq, TowerProofs.ip, l3', (s4_inv (62 * 64 + i) (by omega)).2, show (62 * 64 + i) / 64 = 62 by omega, show (62 * 64 + i) % 64 = i by omega, if_true]
    · simp only [N, N0, nlQ, (s4_inv (62 * 64 + i) (by omega)).2, show (62 * 64 + i) % 64 = i by omega, g44 _ i _ (by simpa using n), List.map_nil, List.sum_nil, ite_self, mc, mul_zero]
    · have := mem_range.1 v; simp only [N, N0, nlQ, (s4_inv (h * 64 + i) (by omega)).2, show (h * 64 + i) / 64 = h by omega, n, if_false, mc, mul_zero])
  simp only [map_add, map_sum, map_smul, map_list_sum, List.map_map, Function.comp_def, smul_eq_mul] at E
  rw [sum_congr rfl fun k u => sum_congr rfl fun sl v => by rw [← (cs k (mem_range.1 u) sl (mem_range.1 v)).1, sum_congr rfl fun J _ => by rw [List.map_congr_left fun e t => by rw [om _ (gc _ _ _ e t).1 (gc _ _ _ e t).2]]],
    sum_congr (s₁ := range 16) rfl fun i u => by have := mem_range.1 u; rw [om _ (by omega) (by omega), ← p3.2 i this, show (256 * pm 0 + 168 + i) / 256 = pm 0 by omega, show (256 * pm 0 + 168 + i) % 256 - 166 = 2 + i by omega, i0, mul_comm (_ / _), ← mul_assoc], ← sum_mul] at E
  rw [← A, ← B, q0, q1, q2, q3, ← E, show ∀ a b c d e : Q, a + (b + (c + (d + e))) = e + d + (a + c) + b from fun _ _ _ _ _ => by ring]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
  simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, mc]
  rw [← sum_add_distrib]; refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib, TowerProofs.dot, sum_mul]; refine sum_congr rfl fun u _ => ?_
  have := mc X2.r (N.nW 3 X3 u d); rw [mle_eq, TowerProofs.ip, l2'] at this ⊢
  rw [← sum_mul, ← mul_sum, sum_congr rfl fun I _ => by rw [mul_add, mul_div_assoc', ← div_mul_eq_mul_div], sum_add_distrib, this]
  ring
theorem G_col (h : ∀ q ∈ s.rows, ∀ x ∈ q.e, 44 ≤ x.2.1 ∧ x.2.1 < 44 + s.nwd ∧ x.2.1 < 108) (k sl I) : ∀ x ∈ s.G pm k sl I, 166 ≤ x.1 % 256 ∧ x.1 % 256 < 166 + s.nwd := fun x m => by
  obtain ⟨q, a, b⟩ := List.mem_flatMap.1 m
  obtain ⟨y, c, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 b).2; have := h q a y c; dsimp only; omega
theorem G_44 (h : ∀ q ∈ s.rows, q.slot < 44) (k sl I) (l : 44 ≤ sl) : s.G pm k sl I = [] := List.flatMap_eq_nil_iff.2 fun q a => if_neg fun c => by have := h q a; omega
#print axioms h0b
end TowerProofs.ReferenceVerifier.GeneratorTree
