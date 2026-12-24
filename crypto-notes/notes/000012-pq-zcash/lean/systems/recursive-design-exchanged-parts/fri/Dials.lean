import Liveness
import HistoryTable
import LedgerRules.QuadSlotGames
/-! The end at the chosen dials. modeM with any alg (alg 2 or 3), modeP with any alg (alg 4, D = 12, room 49,151). The model writes alg = 1 in avk; oMA, oPA hash alg there and are the instance's hash on every other tag. -/
set_option linter.unusedVariables false
set_option linter.defProp false
set_option linter.deprecated false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List Fam LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
/-! modeP with alg -/
def swP (alg : U) (a : Wd) (t : T4) : Wd := if t.1 = Mode.tg 192 97 then sww alg a else a
def Csw (alg : U) (C : Wd → Wd → T4 → Wd) (a b : Wd) (t : T4) : Wd := C (swP alg a t) b t
section
variable {alg : U} {chid : W4} {C : Wd → Wd → T4 → Wd} {Gn : Safe.Call Wd → W4} {t : Nat} (n : t ≠ 192) (l : t < 2047)
include n l
theorem Csw_off {j} (h : j < 1024) (a b x) : Csw alg C a b (Mode.tg t j, x) = C a b (Mode.tg t j, x) := by
  rw [Csw, swP, if_neg fun e => n (Mode.tg_inj l (by omega) h (by omega) e).1]
theorem totChain_P : ∀ x, (modeP chid (Csw alg C) Gn).totChain t x = (modeP chid C Gn).totChain t x
  | [] => rfl | _ :: x => by simp only [Mode.totChain, totChain_P x]; exact Prod.ext (Csw_off n l (by omega) ..) rfl
theorem ch_P {k} (h : k < 32) : ∀ x, x.length ≤ 32 → (modeP chid (Csw alg C) Gn).ch t k x = (modeP chid C Gn).ch t k x
  | [], _ | [_], _ => rfl
  | _ :: y :: x, u => by simp only [length_cons] at u; simp only [Mode.ch, ch_P h (y :: x) (by simp only [length_cons]; omega)]; exact Prod.ext (Csw_off n l (by omega) ..) rfl
theorem PA_is_P (xs) : (modeP chid (Csw alg C) Gn).H0 t xs = (modeP chid C Gn).H0 t xs := by
  have f : (modeP chid (Csw alg C) Gn).G ((modeP chid (Csw alg C) Gn).total t xs).1 = (modeP chid C Gn).G ((modeP chid C Gn).total t xs).1 := by
    simp only [Mode.total, totChain_P n l]; exact Csw_off n l (by omega) ..
  have c : ∀ j < 1024, ∀ a b, (modeP chid (Csw alg C) Gn).C a b ((modeP chid (Csw alg C) Gn).τ t j) = (modeP chid C Gn).C a b ((modeP chid C Gn).τ t j) := fun j h a b => Csw_off n l h ..
  have p : (modeP chid (Csw alg C) Gn).pub t = (modeP chid C Gn).pub t := rfl
  have w : (modeP chid (Csw alg C) Gn).wid = (modeP chid C Gn).wid := rfl
  unfold Mode.H0 Mode.plan; rw [p, w]
  split; · rfl
  split
  · split; · simp only [Mode.G, c 129 (by omega), c 130 (by omega)]
    exact f
  split
  · split
    · split; exact Csw_off n l (by omega) ..; exact f
    exact f
  split; exact f; exact c 33 (by omega) ..
  split
  · simp only [Mode.G]; rw [ch_P n l ‹_› _ (by simp only [length_cons]; omega)]; exact c _ (by omega) ..
  exact f
end
def swE (alg : U) {β} : PC Wd β → PC Wd β | .c a b t => .c (swP alg a t) b t | x => x
theorem swE_swE (alg) {β} : ∀ x : PC Wd β, swE alg (swE alg x) = x
  | .b _ => rfl | .c a b t => by simp only [swE, swP]; split <;> simp only [sww_sww]
/-- dirty calls of the model's instance are dirty calls of C itself, with alg written for 1 -/
theorem clean_P {alg chid C Gn E} (h : (modeP chid C Gn).Clean (E.map (swE alg))) : (modeP chid (Csw alg C) Gn).Clean E :=
  have g : ∀ x, (modeP chid (Csw alg C) Gn).G x = (modeP chid C Gn).G (swE alg x) := fun x => by cases x <;> rfl
  ⟨fun a m b k e => by rw [← swE_swE alg a, h.inj _ (mem_map_of_mem m) _ (mem_map_of_mem k) (by rw [← g, ← g, e]), swE_swE], fun a m => g a ▸ h.nz _ (mem_map_of_mem m)⟩
def withAlgHigh {W β} (o : Ops W) (N : Mode W β) : Ops W := { o with H := fun t xs => if t = 192 ∨ 2047 ≤ t then N.H0 t xs else o.H t xs }
theorem Fit.withAlgHigh {W β} [DecidableEq W] {o : Ops W} {M N : Mode W β} (f : Fit o M) (ok : N.Ok) (z : M.z = N.z) (e : ∀ t, t ≠ 192 → t < 2047 → ∀ xs, N.H0 t xs = M.H0 t xs) : Fit (withAlgHigh o N) N :=
  ⟨f.num, f.ord, f.split, ⟨f.two.quad, f.two.link⟩, ok, f.z.trans z, fun t xs h => by unfold TenWordLedger.withAlgHigh; dsimp only; split; rfl; rw [e t (by omega) (by omega)]; exact f.H t xs h⟩
theorem withAlg_pol {W β} [DecidableEq W] (o : Ops W) (N : Mode W β) (d g t kr hv) : let x := [(val o).pk t g (.ofNat d) 0, kr, hv]
    hc (withAlg o N) (polC (withAlg o N) d g t kr hv) = N.H0 192 x ∧ hc (withAlgHigh o N) (polC (withAlgHigh o N) d g t kr hv) = N.H0 192 x ∧ hc o (polC o d g t kr hv) = o.H 192 x := ⟨rfl, rfl, rfl⟩
theorem H0_pol {β} (M : Mode Wd β) (h : M.pub 192 = true) (x y u) : M.H0 192 [x, y, u] = M.C (M.C x y (M.τ 192 97)) u (M.τ 192 98) := by simp [Mode.H0, Mode.plan, h, Mode.ch, Mode.G]
theorem uses_withAlg {β Pm q} {o : Ops Wd} (u : Uses Pm q o) (N : Mode Wd β) : Uses Pm q (withAlg o N) := ⟨u.n2, u.n3, u.lf, u.rc, u.fin, u.lt⟩
variable (alg net : U) (chid : W4) (C : Wd → Wd → T4 → Wd) (Gn : Safe.Call Wd → W4)
def oMA := withAlg (oM net chid C (key (2 ^ 29))) (modeA alg net chid C)
def oPA := withAlgHigh (oP chid C Gn (key 0)) (modeP chid (Csw alg C) Gn)
theorem fitPA : Fit (oPA alg chid C Gn) (modeP chid (Csw alg C) Gn) :=
  (fitP_ops chid C Gn).withAlgHigh (fitP_ops chid (Csw alg C) Gn).ok rfl fun _ => PA_is_P
theorem off_tags (t xs) (n : t ≠ 192) (l : t < 2047) : (oMA alg net chid C).H t xs = (oM net chid C (key (2 ^ 29))).H t xs ∧ (oPA alg chid C Gn).H t xs = (oP chid C Gn (key 0)).H t xs :=
  ⟨if_neg n, if_neg (by omega)⟩
theorem pkP (k a b c) : (val (oP chid C Gn k)).pk a b c 0 = emb ⟨a, b, c, 0⟩ := by
  show numP (limbs a b c 0 : Nat) = _; rw [numP, numW_limbs]; exact if_neg fun e => absurd (congrArg W4.d (emb_inj e)) (by decide : ¬ (0 : U) = 0 - 1)
/-- the model's avk, under oMA and oPA, is the avk of the chosen settings: [57] with alg, on the instance's own hash -/
theorem avk_M (t d) (kr hv : W4) : hc (oMA alg net chid C) (polC (oMA alg net chid C) d 1 t (emb kr) (emb hv)) = emb (hashT net chid 192 [⟨t, alg, .ofNat d, 0⟩, kr, hv]) := by
  have := A_avk alg net chid C t (.ofNat d) [kr, hv]; simp only [map_cons, map_nil] at this
  rw [oMA, (withAlg_pol ..).1, pkM, this]
theorem avk_P (t d kr hv) : hc (oPA alg chid C Gn) (polC (oPA alg chid C Gn) d 1 t kr hv) = hc (oP chid C Gn (key 0)) (polC (oP chid C Gn (key 0)) d alg t kr hv) := by
  have n : Mode.tg 192 98 ≠ Mode.tg 192 97 := by decide
  have e : sww alg (emb ⟨t, 1, .ofNat d, 0⟩) = emb ⟨t, alg, .ofNat d, 0⟩ := by simp [sww, swb, byte_emb, un_emb]
  rw [oPA, (withAlg_pol ..).2.1, (withAlg_pol _ (modeP chid C Gn) ..).2.2, (fitP_ops ..).H _ _ (by omega), pkP, pkP, H0_pol _ (by simp [modeP]), H0_pol _ (by simp [modeP])]
  simp only [modeP, Mode.τ, Csw, swP, n, ite_true, ite_false, e]
/-- so an account at the chosen settings meets the leaf's premise -/
theorem aw_M (w : Aw Wd) {kr hv} (a : w.kr = emb kr ∧ w.hv = emb hv) (h : 1 ≤ w.t ∧ w.T.full 4 ∧ (w.T.on → w.T.val (oMA alg net chid C) = w.kr)) :
    w.Ok (oMA alg net chid C) 4 (emb (hashT net chid 192 [⟨w.t, alg, .ofNat 4, 0⟩, kr, hv])) := ⟨by rw [a.1, a.2, avk_M], h⟩
theorem aw_P (w : Aw Wd) (h : 1 ≤ w.t ∧ w.T.full 4 ∧ (w.T.on → w.T.val (oPA alg chid C Gn) = w.kr)) :
    w.Ok (oPA alg chid C Gn) 4 (hc (oP chid C Gn (key 0)) (polC (oP chid C Gn (key 0)) 4 alg w.t w.kr w.hv)) := ⟨(avk_P ..).symm, h⟩
/-! dials -/
def PL (room : Nat) : Par := { C := 4, lgE := 12, lag := 511, dI := 25, dH := 32, MAX := 2100000000000000, maxN := 4095, branch := 1, room := room }
def dl (room d : Nat) (_ : Nat) : Dial := ⟨PL room, d, 8, 16384, 16, none⟩
theorem PL_ok {room} (h : 8191 ≤ room ∧ room ≤ 2 ^ 25) : (PL room).Ok := have k : (PL 65536).Ok := by constructor <;> first | exact fun _ => rfl | decide
  ⟨k.on, k.C, k.L, k.d, k.sum, h, k.lg, k.lag⟩
theorem dl_ok {room} (h : 8191 ≤ room ∧ room ≤ 2 ^ 25) (d) : DialOk (PL room) (dl room d) := ⟨⟨PL_ok h, by simp [PL]⟩, fun _ => ⟨PL_ok h, by simp [dl]⟩⟩
/-- The start test (every file fits its reads) holds at both settings, and fails at D = 12 one leaf higher -/
theorem dl_quadOk {R} : (PL 65536).QuadOk false true 13 8 R ∧ (PL 49151).QuadOk false true 12 8 R ∧ (hQuad (PL 49152) false true 12 8 R).start = false :=
  ⟨⟨PL_ok (by decide), ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩, ⟨PL_ok (by decide), ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩, by simp only [hQuad]; decide⟩
/-- registry_end with the dials put in. Premises beside Fit, Dom B, hon.Ok, the range of room and the accepted chain: a finite valid derivation for each stamp, Fresh (no input id and no mint id recurs). -/
theorem dials_end {W β} [DecidableEq W] {o : Ops W} {M : Mode W β} (ft : Fit o M) {room} (hr : 8191 ≤ room ∧ room ≤ 2 ^ 25) (d) {Ln : Lane W} {ch s B} {hon : Safe.Hon W} {sg : W → W → Bool} {tc} (hB : Dom B)
    (ho : hon.Ok 4 (fam ft 4 (dl_ok hr d))) (h : NodeO o (PL room) (h2 (PL room) false true d 8 16384) (fam ft 4 (dl_ok hr d)).sch Ln ch s) {Q : List (Nat × Pack W × W × List (StReg W))}
    (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ Q) :
    let P := PL room; let F := fam ft 4 (dl_ok hr d); let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls 4 F J)
    let own := fun q : Nat × Pack W × W × List (StReg W) => (ev o P q.2.1 q.2.2.1).own o P 4094 q.2.1
    (∀ q ∈ Q, (∀ y ∈ q.2.1, y.2.2 = q.2.2.1) ∧ Valid o P sg 4 d 8 16384 (pe8 o) tc q.2.2.2 ∧ o.H DomainTagNumber.it [((ev o P q.2.1 q.2.2.1).tr o 4094).1, q.2.2.1] ∈ q.2.2.2.map (·.root o P)) →
    (∃ q ∈ Q, ∃ z ∈ q.2.2.2.flatMap (·.td), Td o tc z) ∨ (∃ q ∈ Q, OrDirty M (own q) q.2.2.2 (·.calls o P 4 8 (pe8 o)) False) ∨
    ∃ X : List (Ub W), (∀ u ∈ X, ∃ q ∈ Q, ∃ f w, u = .inl (q.1, .inr (f, w)) ∧ f ∈ q.2.1.facts o P ∧ From o d 8 16384 4 (own q ++ q.2.2.2.flatMap (·.calls o P 4 8 (pe8 o))) q.2.2.2 f w) ∧
      ((NC o.H (zero o) (C ++ X.flatMap (cl1 4 F)) → Safe.Fresh ch) →
        OrDirty M (clear2 F ch) X (cl2 F) (OrDirty M C X (cl1 4 F) (hon.Safe o P (h2 P false true d 8 16384) 4 (fun p => sg p.1 p.2) J ch))) :=
  fun g => registry_end ft (dl_ok hr d) hB ho h (by decide) cv fun q i => ⟨Nat.le_refl 16, pe8_inj ft.num, g q i⟩
/-- every history class up to the cap, and inline reads, meet the premise -/
theorem Rd.mono {W} [DecidableEq W] {o : Ops W} {P d m n x y z} (l : n ≤ 16384) (h : Rd o P d m n x y z) : Rd o P d m 16384 x y z := ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 l, h.2.2.2⟩
def end_mixed := @dials_end _ _ _ _ _ (fitA alg net chid C) 65536 (by decide) 13
def end_poseidon := @dials_end _ _ _ _ _ (fitPA alg chid C Gn) 49151 (by decide) 12
/-! tenth elements. Circuits at D = 5 compute Cp (ten elements in, the left tenth kept); roots (tags 27, 1033) cross a slot on nine. Cq is the C under which the steps at the chosen settings are Valid; C9 is what is assumed. -/
def nz (x : Wd) : Wd := fun i => if i.1 < 9 then x i else 0
variable (Pm : (Fin 24 → Z) → ℕ → Z)
def C9 (a b : Wd) (t : T4) : Wd := nz (Cp Pm a b t)
def Cq (a b : Wd) (t : T4) : Wd := if t.1 = Mode.tg 27 65 ∨ t.1 = Mode.tg 1033 65 then C9 Pm a b t else Cp Pm a b t
theorem nz_nz (x) : nz (nz x) = nz x := funext fun i => by unfold nz; split <;> rfl
theorem nz_emb (x) : nz (emb x) = emb x := funext fun i => by unfold nz emb embN; split <;> rfl
theorem nz_Cq (a b t) : nz (Cq Pm a b t) = C9 Pm a b t := by unfold Cq; split; exact nz_nz _; rfl
theorem clean9 {β} {M N : Mode Wd β} (g : ∀ x, nz (N.G x) = M.G x) (z : nz N.z = M.z) {E} (h : M.Clean E) : N.Clean E :=
  ⟨fun a m b k e => h.inj a m b k (by rw [← g, ← g, e]), fun a m e => h.nz a m (by rw [← g, e, z])⟩
/-- no collision or zero of Tr_9(P(x) + x) over all 24 cells of x, nor across to BLAKE3 => clean -/
theorem clean_q {E E'} : ((modeA alg net chid (C9 Pm)).Clean E → (modeA alg net chid (Cq Pm)).Clean E) ∧ ((modeP chid (C9 Pm) Gn).Clean (E'.map (swE alg)) → (modeP chid (Csw alg (Cq Pm)) Gn).Clean E') :=
  ⟨clean9 (fun x => by cases x; exact nz_Cq ..; exact nz_emb _) (nz_emb _), fun h => clean_P (clean9 (fun x => by cases x; exact nz_Cq ..; exact nz_emb _) (nz_emb _) h)⟩
theorem Cq_off {t j} (h : t < 2047 ∧ j < 1024 ∧ t ≠ 27 ∧ t ≠ 1033) (a b x y z) : Cq Pm a b (t4 ((t + 1 + 2048 * j : ℕ) : Z) x y z) = Cp Pm a b (t4 ((t + 1 + 2048 * j : ℕ) : Z) x y z) := by
  rw [t4, toF_cast]; exact if_neg fun e => e.elim (fun e => h.2.2.1 (Mode.tg_inj h.1 (by omega) h.2.1 (by omega) e).1) fun e => h.2.2.2 (Mode.tg_inj h.1 (by omega) h.2.1 (by omega) e).1
/-- the premises of hist_rows and walk_rows hold for the instances at the chosen settings -/
theorem uses_dials : let q := fun i => toZ (emb chid (.ofNat 10 i)); let o := oMA alg net chid (Cq Pm)
    Uses Pm q o ∧ (∀ a b, ls o a b = Cp Pm a b (t4 ((1034 + 1 + 2048 * 65 : ℕ) : Z) (q 0) (q 1) (q 2))) ∧ ∀ a b, ls (oPA alg chid (Cq Pm) Gn) a b = Cp Pm a b (t4 ((1034 + 1 + 2048 * 65 : ℕ) : Z) (q 0) (q 1) (q 2)) := by
  intro q o
  have f := (fitM_ops net chid (Cq Pm)).H
  have τ : ∀ t j, (modeM net chid (Cq Pm)).τ t j = t4 ((t + 1 + 2048 * j : ℕ) : Z) (q 0) (q 1) (q 2) := fun t j => by rw [t4, toF_cast]; rfl
  have τ' : ∀ t j, (modeP chid (Cq Pm) Gn).τ t j = t4 ((t + 1 + 2048 * j : ℕ) : Z) (q 0) (q 1) (q 2) := τ
  have c : (modeM net chid (Cq Pm)).C = Cq Pm := rfl
  have lt : ∀ k : Wd → ℕ, ∀ x y, k x < k y → (oM net chid (Cq Pm) k).lt x y = true := fun k x y => decide_eq_true
  refine ⟨uses_withAlg ⟨fun a b => ?_, fun a b => ?_, fun a b c d => ?_, fun a b g l m x y z => ?_, fun x j => ?_, lt _⟩ _, fun a b => ?_, fun a b => ?_⟩
  · rw [f _ _ (by omega), H0_two _ (by simp [modeM]) (by omega) (by omega), τ, c, Cq_off _ (by omega)]; rfl
  · rw [f _ _ (by omega), H0_two _ (by simp [modeM]) (by omega) (by omega), τ, c, Cq_off _ (by omega)]; rfl
  · rw [f 64 _ (by omega), H0_lf _ (by simp [modeM]), τ, τ, show (modeM net chid (Cq Pm)).C = Cq Pm from rfl, Cq_off _ (by omega), Cq_off _ (by omega), Cq_off _ (by omega)]; rfl
  · have e : wid (emb ⟨.ofNat g, .ofNat l, .ofNat m, 0⟩) = some (fp g, fp l, fp m) := by
      simp only [wid, byte_emb, un_emb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]; exact if_pos ⟨trivial, by omega, by omega, by omega, trivial⟩
    rw [pkM, f _ _ (by omega), H0_rc _ (by simp [modeM]) _ _ e]; refine Eq.trans ?_ (Cq_off Pm (t := 71) (j := 65) (by omega) a b g l m); simp only [t4, toF_cast]; rfl
  · have e : (val (oM net chid (Cq Pm) (key (2 ^ 29)))).n j = emb ⟨j, 0, 0, 0⟩ := pkM ..
    rw [e]; show (if byte (emb x) then emb (finB (un (emb x)) (un (emb ⟨j, 0, 0, 0⟩)).a) else _) = _; rw [byte_emb, un_emb, un_emb]; rfl
  · refine (off_tags alg net chid _ Gn 1034 _ (by omega) (by omega)).1.trans ?_
    rw [f _ _ (by omega), H0_two _ (by simp [modeM]) (by omega) (by omega), τ, c, Cq_off _ (by omega)]
  · refine (off_tags alg net chid _ Gn 1034 _ (by omega) (by omega)).2.trans ?_
    rw [(fitP_ops ..).H _ _ (by omega), H0_two _ (by simp [modeP]) (by omega) (by omega), τ']; exact Cq_off Pm (t := 1034) (j := 65) (by omega) ..
/-- on trace rows the first, last and transition selectors are nonzero multiples u, v, y of the indicators -/
theorem sel_scale {u v y f l t : Z} (hu : u ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0) {c n} : (∀ tag pv s, (∀ x ∈ walkK tag pv s (u * f) (v * l) (y * t) c n, x = 0) → ∀ x ∈ walkK tag pv s f l t c n, x = 0) ∧
    ∀ pl pv r, (∀ x ∈ histR pl pv r (u * f) (v * l) (y * t) c n, x = 0) → ∀ x ∈ histR pl pv r f l t c n, x = 0 := by
  refine ⟨fun tag pv s => ?_, fun pl pv r => ?_⟩
  · simp only [walkK, forall_mem_append, forall_mem_cons, forall_mem_flatMap, forall_mem_map, mul_assoc, mul_eq_zero_iff_left hu, mul_eq_zero_iff_left hv, mul_eq_zero_iff_left hy]; exact id
  · have e : ind (r = 30) = 0 ∨ ind (r = 30) = 1 := by unfold ind; split; exact .inr rfl; exact .inl rfl
    obtain e | e := e <;> simp only [histR, histK, e, forall_mem_append, forall_mem_cons, forall_mem_flatMap, forall_mem_map, sub_self, zero_mul, mul_zero, add_zero, zero_add, mul_assoc, mul_eq_zero_iff_left hu, mul_eq_zero_iff_left hv, mul_eq_zero_iff_left hy] <;> exact id
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.sel_scale
#print axioms LedgerRules.TenWordLedger.end_mixed
#print axioms LedgerRules.TenWordLedger.end_poseidon
#print axioms LedgerRules.TenWordLedger.aw_M
#print axioms LedgerRules.TenWordLedger.aw_P
#print axioms LedgerRules.TenWordLedger.off_tags
#print axioms LedgerRules.TenWordLedger.dl_quadOk
#print axioms LedgerRules.TenWordLedger.clean_q
#print axioms LedgerRules.TenWordLedger.uses_dials
