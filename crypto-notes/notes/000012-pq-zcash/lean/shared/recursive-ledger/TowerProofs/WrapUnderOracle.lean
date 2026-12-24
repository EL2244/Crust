import TowerProofs.LogBoundSum
import TowerProofs.SealTopCheckSound
import TowerProofs.OracleFieldWords
/-! The tower with the wrap under G (plain top with claims): the step, the check on bytes, the test. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.SliceQuantum
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt TL GSeal.ImagePinning
open Rgs (dK0)
/-- idle clients repeat the first statement -/
def fillW (g : ℕ) (L : List Dg) : List (Q × Q) := (L ++ List.replicate (2 ^ g - L.length) (L.headD ⟨0, 0, 0, 0⟩)).map pq
/-- the list is the statements of the last rank rk -/
def wrapD {c} (fd : Rows.D) (id skip rk : ℕ) (f : ReferenceVerifier.Fmt) (tv : ℕ → List (List Q) → Q) (x : Fin c) : GD c := ⟨fd, id, skip, 1, 2 ^ f.gg, 0, dpO f, nwO f, fun _ L => L.length ≤ 2 ^ f.gg,
  fun _ L => wds ((List.range (2 ^ f.gg)).map fun j => digR rk (two ((fillW f.gg L).getD j (0, 0)))), tv, fun _ => f.ref, x⟩
namespace TU
structure Gw (t : TU) where
  m : ℕ
  ix : Fin m → Fin (t.n + 1)
  fd : Fin m → Rows.D
  (id skip : Fin m → ℕ)
  inj : ∀ i j, fd i = fd j → id i % 256 = id j % 256 → i = j
  top : ∀ i, ¬ t.bat (ix i) ∧ t.top (ix i)
variable {t : TU} (w : t.Gw)
namespace Gw
@[reducible] def tLanes : TLanes := ⟨t.toTL, w.m, fun i => wrapD (w.fd i) (w.id i) (w.skip i) (t.rk (t.ch (w.ix i))) (t.f (w.ix i)) t.tv (t.ch (w.ix i)), w.inj⟩
def Dec (D : TShort.LgShort) (m : t.Mu) : Prop := ∃ y tr o j, w.tLanes.Nq.fmt.Acc (· ∈ D) y (w.tLanes.Nq.ver (fun y => t.pW (w.ix y.i)) y) [] tr o ∧ m.2.1 = t.cl m.1 (w.tLanes.Nq.ins y (w.tLanes.Nq.fmt.tabs (· ∈ D) y tr)) o j
def Got (D : TShort.LgShort) (U : List (List Dg)) (V : List t.Mu) : Prop := V.length ≤ (U.map (·.length)).sum ∧ ∀ m ∈ V, w.Dec D m ∧ ∃ L ∈ U, m.2.2 ∈ L.map pq
def Down (D : TShort.LgShort) : Prop := ∀ U : List w.tLanes.St, ∃ V, w.Got D (U.map (·.L)) V ∧ ∀ y ∈ U, w.tLanes.PassLanes (GSeal.prim (· ∈ D)) y → ∀ N ∈ y.L, t.Ev t.R RealB V (pq N)
theorem step (h : t.Ok) {β : Type} {Q : ℕ} (A : OP _ _ β) (hQ : ∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) : GSeal.ideal.Pr (fun ω => ¬ w.Down (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 := by
  refine (Ideal.Pr_mono _ fun ω => mt fun k U => ?_).trans (GSeal.knowStep (N := w.tLanes.Nq) (p := fun y => t.pW (w.ix y.i)) (Φ := fun y => t.ΦW (w.ix y.i))
    (fun y => by rw [pW, if_pos (w.top _)]; exact safeW h _ (by show 4096 ≤ 1 + 4 * 1024; omega) (w.top _)) (by positivity) A hQ)
  refine (TShort.pool (A := fun y => y ∈ U ∧ w.tLanes.PassLanes (GSeal.prim (· ∈ GSeal.ideal.log ω A ∅)) y) (R := fun y l => ∀ N ∈ y.L, t.Ev t.R RealB l (pq N)) (·.L.length) (fun y ⟨q, n, ρ, a⟩ => ?_) U).imp
    fun V a => ⟨⟨by rw [List.map_map]; exact a.1, a.2.1⟩, fun y u p => a.2.2 _ (List.Subset.refl _) y u ⟨u, p⟩⟩
  have b := w.top y.i; have o := h.2.2.1 _ b.1; replace n : y.L.length ≤ _ := of_decide_eq_true n
  obtain ⟨r, c⟩ := runQ (cx0 1024 t.tv ρ (w.tLanes.Nq.stm y)) ((if_pos b.2).mp (o.good _)) (TL.tabs o.num.1.2.1)
  obtain ⟨tr, e, f⟩ := k y (_, r) (a _ _ (by show Cx.Run _ (t.pW _) _ _; rw [pW, if_pos b]; exact c))
  refine ⟨(List.range y.L.length).map fun j => (_, t.cl (w.ix y.i) _ _ j, (fillW (t.f (w.ix y.i)).gg y.L).getD j (0, 0)), by simp, List.forall_mem_map.2 fun j u => ⟨⟨y, tr, _, j, e, rfl⟩, _, List.mem_map_of_mem q,
    List.mem_of_getElem? (i := j) (by simp [fillW, List.mem_range.1 u, List.getElem?_append_left])⟩, fun V s N z => ?_⟩
  obtain ⟨j, v, rfl⟩ := List.getElem_of_mem z
  have := ev_top h b.2 (show j < (fillW _ y.L).length by simp [fillW]; omega) (s (List.mem_map_of_mem (List.mem_range.2 v)))
    (f _ (words_fl (S := t.stm (w.ix y.i, _)) (by rw [stm, wds_len, List.length_map, List.length_range]; exact o.num.1.2.2.2.2.symm)) j (v.trans_le n))
  simpa [fillW, v] using this
/-- The tower under G -/
theorem tower (h : t.Ok) {D} (d : w.Down D) (U : List w.tLanes.St) : ∃ V, w.Got D (U.map (·.L)) V ∧ t.Walk t.R V fun V0 A => Floor h V0 fun W =>
    ∀ y ∈ U, w.tLanes.PassLanes (GSeal.prim (· ∈ D)) y → ∀ N ∈ y.L, t.Tree (t.Cs A) (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) t.R (pq N) :=
  (d U).imp fun V a => ⟨a.1, (below h V).mono fun _ _ k => k.mono fun _ k y u p N v => k _ (a.2 y u p N v)⟩
end Gw
/-- the ladder below a wrap under G -/
theorem ladderN (h : t.Ok) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP _ _ β) : let I := ideal t.π (TL.hJ h.1); (∀ ω, (A.calls (I.ans ω)).length ≤ Q) →
    I.Pr (fun ω => ¬ ∀ j, t.Down j (I.log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q ∧ I.Pr (fun ω => ¬ t.DownB (I.log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q :=
  fun a => ⟨(Ideal.Pr_mono _ fun _ => mt fun k j => down h j k).trans (stepN h q0 A a), (Ideal.Pr_mono _ fun _ => mt (downB h)).trans (TL.stepH h.1 q0 A a)⟩
variable (t) {σ : Type} (b : AdB (t.n + 1)) (A : Fin (t.n + 1) → Adv σ × σ) (row : Fin (t.n + 1) → ℕ → ℕ → ℕ)
/-- as parts; no program holds the verifier of a wrap -/
def partsG : List (Unit → Bool) := (fun _ => bitOk t.VT t.bv) :: (List.finRange (t.n + 1)).flatMap fun x => [fun _ => t.bat x || t.n1 x A, fun _ => !t.node x || t.n2 x b, fun _ => t.bat x || t.n3 x row]
variable {t b A row}
attribute [local irreducible] n1 n2 n3 in
theorem partsG_ok (o : t.norm.toTL.Ok) (h : ∀ f ∈ t.norm.partsG b A row, f () = true) : t.norm.Ok := by
  simp only [partsG, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil, false_implies, implies_true, and_true, Bool.or_eq_true] at h
  exact ⟨o, h.1, fun x n => okP_of n ((h.2 x).1.resolve_left n) ((h.2 x).2.2.resolve_left n), fun x n => okV_of ((h.2 x).2.1.resolve_left (by simp [n]))⟩
end TU
def lyW {c} (d : GD c) (ep : Rows.D) (L : List Dg) : Ly := ⟨fun x => ⟨d.fd, ⟨0, ep.d, 0, 0⟩, x, ⟨.ofNat 64 (L.length + 2 ^ 32 * (d.id % 256 + 256 * 0)), ep.a, ep.b, ep.c⟩⟩, lg ((L.length + 2) / 3),
  flat L ++ List.replicate (12 * ((L.length + 2) / 3) - 4 * L.length) 0, fl (d.stm L.length L), d.skip, d.dp, d.nw⟩
/-- The check over G; r = d.ref (), ts = its test -/
def chkW {c} (d : GD c) (wi : Wr) (r : List ReferenceVerifier.Ins) (ts : (ℕ → Q) → Bool) (ep : Rows.D) (L : List Dg) (p : ByteArray) : P :=
  GSeal.ImagePinning.gd (d.k = 1 ∧ L.length < 2 ^ 32 ∧ L ≠ [] ∧ d.adm L.length L) <| checkRef (lyW d ep L) d.tv wi ts r p
theorem chkW_ok {t : TLanes} {i wi ts ep L p B} (e : ∀ ρ, ts ρ = true → Holds (t.gd i).tv ρ ((t.gd i).ref ())) (h : (chkW (t.gd i) wi ((t.gd i).ref ()) ts ep L p).Runs B true) : ∃ y : t.St, y.i = i ∧ y.L = L ∧ t.PassLanes B y :=
  have ⟨u, h⟩ := gd_ok h; let y : t.St := ⟨i, ep, L.length, 0, L, by rw [u.1]; simp, u.2.1, by norm_num⟩
  ⟨y, rfl, rfl, u.2.2.2, checkRef_ok (N := t.Nq) (x := y) e h⟩
theorem TU.Gw.chk {t : TU} (w : t.Gw) (i) {rk f tv c} {x : Fin c} {wi ts ep L p B} (q : t.f (w.ix i) = f ∧ t.rk (t.ch (w.ix i)) = rk ∧ tv = t.tv) (e : ∀ ρ, ts ρ = true → Holds tv ρ f.ref)
    (h : (chkW (wrapD (w.fd i) (w.id i) (w.skip i) rk f tv x) wi f.ref ts ep L p).Runs B true) : ∃ y : w.tLanes.St, y.L = L ∧ w.tLanes.PassLanes B y := by
  obtain ⟨rfl, rfl, rfl⟩ := q; exact (chkW_ok (t := w.tLanes) (i := i) e h).imp fun _ => (·.2)
#print axioms TU.Gw.step
#print axioms TU.Gw.tower
#print axioms TU.partsG_ok
#print axioms chkW_ok
end TowerProofs.SliceQuantum
