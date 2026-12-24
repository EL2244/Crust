import TowerProofs.TowerBatchRank
/-! A leaf program inside a larger program (pm: the union of two): its rows are rows of the larger one, up to names. -/
namespace TowerProofs.KeccakPrograms
open SlotProgramsModel
/-- offsets of wires, calls, zero tests and fixed rows; places of hint lanes; numbers of maps -/
structure Emb where
  (w0 c0 a0 f0 : ℕ)
  (hl mm : ℕ → ℕ)
namespace Emb
variable (e : Emb) (U P : Prog) (r : ℕ)
def lam (L : ℕ) : ℕ := if L < 50 * P.ncall then L + 50 * e.c0 else e.hl L
def w1 : Wire → Option Wire → Bool
  | .view m a b, some (.view m' a' b') => m < P.mp.size ∧ m' = e.mm m ∧ a' = a.map (e.lam P) ∧ b' = b.map (e.lam P)
  | .sum c l p, some (.sum c' l' p') => c' = c ∧ l' = l.map (fun t => (t.1, e.w0 + t.2)) ∧ p' = p.map (Prod.map (e.w0 + ·) (e.w0 + ·))
  | .pub k, some (.pub k') => k < 4 ∧ k' = 4 * r + k
  | _, _ => false
/-- P stands in U, on the public lanes 4r..4r+3 -/
def ok : Bool := (P.w.toList.zipIdx.all fun x => e.w1 P r x.1 U.w[e.w0 + x.2]?) && ((List.range P.mp.size).all fun m => U.mp.getD (e.mm m) #[] = P.mp.getD m #[]) &&
  decide (P.az.map (e.w0 + ·) <+: U.az.drop e.a0 ∧ P.fx.map (fun x => (x.1.map (e.lam P), x.2.1.map (e.lam P), x.2.2)) <+: U.fx.drop e.f0 ∧ e.c0 + P.ncall ≤ U.ncall)
/-- the embedding of a program: P follows A (with h0 hints) in U -/
def pm (A : Prog) (h0 : ℕ) : Emb := let m := P.mp.map fun x => (U.mp.findIdx? (· = x)).getD 0
  ⟨A.w.size, A.ncall, A.az.length, A.fx.length, fun l => let h := (l / 50 - P.ncall) * 12 + l % 50 / 4 + h0; 50 * (U.ncall + h / 12) + h % 12 * 4 + l % 50 % 4, (m.getD · 0)⟩
variable {e U P r}
theorem xs_map (ln : ℕ → K) (f : ℕ → ℕ) : ∀ l, xs ln (l.map f) = xs (ln ∘ f) l
  | [] => rfl
  | _ :: l => congrArg _ (xs_map ln f l)
theorem sat (h : e.ok U P r = true) {ln pub pub' val} (s : U.Sat ln pub val) (p : ∀ k < 4, pub (4 * r + k) = pub' k) : P.Sat (ln ∘ e.lam P) pub' (val <| e.w0 + ·) ∧ ∀ c < P.ncall, e.c0 + c < U.ncall ∧ gate (ln ∘ e.lam P) c = gate ln (e.c0 + c) := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, c, d, n⟩ := h
  refine ⟨⟨fun i x u => ?_, fun i u => s.2.1 _ (List.mem_of_mem_drop (c.subset (List.mem_map_of_mem u))), fun x u => by simpa only [xs_map] using s.2.2 _ (List.mem_of_mem_drop (d.subset (List.mem_map_of_mem u)))⟩,
    fun c l => ⟨by omega, Prod.ext (funext fun i => congrArg ln ((if_pos (by omega)).trans (by omega))) (funext fun i => congrArg ln ((if_pos (by omega)).trans (by omega)))⟩⟩
  have := a (x, i) (List.mem_zipIdx_iff_getElem?.2 (by simpa using u))
  have v := s.1 (e.w0 + i)
  generalize U.w[e.w0 + i]? = y at this v
  unfold w1 at this; split at this <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at this <;> cases ‹_ = _› <;> refine (v _ rfl).trans ?_
  · obtain ⟨l, rfl, rfl, rfl⟩ := this; simp only [wv, ap, xs_map, b _ l]
  · obtain ⟨rfl, rfl, rfl⟩ := this; simp only [wv, List.map_map]; rfl
  · obtain ⟨l, rfl⟩ := this; simp only [wv, p _ l]
end Emb
end TowerProofs.KeccakPrograms
namespace TowerProofs.SliceQuantum
open ReferenceVerifier SlotProgramsModel Bt Vk Rgs
theorem Lf.row_of {l : Lf} {e : KeccakPrograms.Emb} {U r n J ln val} {w : ℕ → Q} {S : List Q} (h : e.ok U l.KP r = true) (s : U.Sat ln (pubK w J) val) (g : ∀ t < n, (KeccakPrograms.gate ln t).2 = KeccakPerm.f (KeccakPrograms.gate ln t).1) (c : U.ncall ≤ n)
    (a : ∀ i < 2, S.getD (2 * (J + r) + i) 0 = w (2 * (J + r) + i)) : l.Row RealK (item S (J + r)) (ln ∘ e.lam l.KP) := by
  have := e.sat h s (pub' := ((item S (J + r)).l.getD · 0)) fun k u => by
    rw [item, show S.getD (2 * (J + r)) 0 = _ from a 0 two_pos, a 1 one_lt_two, pubK, show (4 * r + k) % 2 = k % 2 by omega, show 2 * J + (4 * r + k) / 2 = 2 * (J + r) + k / 2 by omega]
    match k, u with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  exact ⟨⟨_, this.1⟩, fun t u => (this.2 t u).2 ▸ g _ ((this.2 t u).1.trans_le c)⟩
theorem clU_ok {k : Vk} {q l p s} (h : k.GoodU q l p s) : IOP.Safe (1 / 2 ^ (128 + k.f.X)) (fun T o => ∀ J < 2 ^ (k.f.gg + 3), let ln := (clK 1024 k q l p s (fun _ => ()) T o J).ln
    k.P.Sat ln (pubK (dK0 o.1) (k.ni * J)) (k.wval ln (pubK (dK0 o.1) (k.ni * J))) ∧ ∀ t < 64 * k.f.neu, (KeccakPrograms.gate ln t).2 = KeccakPerm.f (KeccakPrograms.gate ln t).1) (k.VK (coin0 1024) dK0 q l p s) [] :=
  IOP.Safe.mono le_rfl (fun T o _ y J m => by
    have a : J / 8 < 2 ^ k.f.gg := by rw [pow_add] at m; omega
    have c := brev_lt 3 (J % 8)
    have := y.2 (J / 8 + 2 ^ k.f.gg * IndexMaps.brev 3 (J % 8)) (by rw [pow_add]; have := Nat.mul_le_mul_left (2 ^ k.f.gg) (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; omega)
    rwa [show k.nat _ = J by rw [Vk.nat, (dm a _).1, (dm a _).2, brev_brev (by omega)]; omega] at this) (safeU dK0 h (by show 4096 ≤ 1 + 4 * 1024; omega))
#print axioms Lf.row_of
end TowerProofs.SliceQuantum
