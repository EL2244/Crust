import CommitFirst.GateSoundness
import LayoutCheckers.FlatSealCompletion
/-! The protocol's rows on an admitted dump give a witness of the FILE; cid names header, file and dump. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits Leaf Bits LayoutChecks
variable {D : Nat → List (Nat × K)} {H : Nat → HB} {v x : Nat → K} {c b c' b' : ByteArray} {Cn r0 id k rk : Nat} {cid : List K} {s : List Nat} {h : Hint} {O : List K → List K → List K}
theorem flF_seal {f vs Q pi rk} (zb : wd c 1 = 0) (ex : exF b Cn D c rk f = true) (h : leF b Cn D H c id k pi f vs Q = true) (g : gateF b (parseF b).d = true)
    (R : RelF b (parseF b) Cn v x) (pb : ∀ i < 4, lcv v (G (parseF b).d 3 (k + i) 0) = kT (x (k + i))) :
    Seal c id rk (d4 x k) (wit D H (extF b (parseF b) Cn v)) := by
  simp only [leF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, w1, w2⟩, w3⟩, w4⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [exF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at ex
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := ex
  have lw : (parseF b).LW = [] := rfl
  have sl : (parseF b).sel = false := rfl
  generalize parseF b = B at *
  rw [sl] at h5
  have lo : ∀ j < 2 ^ 30, extF b B Cn v j = v j := fun j e => if_pos e
  have hO : ∀ I, ∀ t < 8, extF b B Cn v (OB I t) = outF b B.d (WF B Cn v I) t := fun I t p => by
    rw [extF, OB, if_neg (by omega), show (2 ^ 30 + 8 * I + t - 2 ^ 30) / 8 = I by omega, show (2 ^ 30 + 8 * I + t - 2 ^ 30) % 8 = t by omega]
  have gl := R.glue
  generalize extF b B Cn v = w at *
  have o1 := (lo _ (by omega)).trans R.one
  have hb : ∀ i, isBit B.BT.toArray f i = true → w i = 0#64 ∨ w i = 1#64 := fun i e => by
    simp only [isBit, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at e
    obtain ⟨a, q, m, rfl⟩ := e
    rw [lo _ a, R.bits q (List.mem_toArray.1 (Array.mem_of_getElem? m)), bitK]; split <;> simp
  generalize isBit B.BT.toArray f = ib at *
  have tb : ∀ s ∈ tabB b B Cn ib, lcv (mv w) s.c = T.zero := fun s m => by
    simp only [tabB, List.mem_toArray, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq] at m
    obtain (rfl | ⟨I, a, r, p, q⟩) | ⟨q, a, y, p, t, ⟨s1, s2, s3, s4⟩, rfl⟩ := m
    · rfl
    · rw [instB_congr (G' := G B.d) fun k p s q => lookF _ a p q] at p
      split at q
      · next e =>
        have z : ∀ t, lcv (mv w) (CompiledCircuits.cp (co t) (pol (1024 * Cn) ib r)) = T.zero := fun t => by
          rw [cp_co, pol_ok o1 hb le_rfl e, gl I a r p, fadd_self]; unfold co; split; rfl; split <;> rfl
        obtain ⟨u, m, rfl⟩ := List.mem_map.1 q
        have m := (List.mem_filter.1 m).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl; exacts [canon_of (z 0), canon_of (z 1), canon_of (z 2)]
      · simp at q
    · simp [lw] at a
  have hh := hasB_ok o1 hb (k := inK _ (index (tabB b B Cn ib))) fun p e => by
    simp only [inK, Bool.and_eq_true, decide_eq_true_eq] at e
    exact of_canon e.1 (tb _ (Array.mem_of_getElem? e.2))
  have E : ∀ {j l}, j < 190 → hasB _ _ _ ⟨[], kl (D j) ++ l⟩ = true → wit D H w j = (lcv w l).c0 := fun p e =>
    (if_neg (by simp [free]; omega)).trans (congrArg T.c0 ((holds_eq _ _ _).1 (hh _ e)))
  have P : ∀ i < 4, wit D H w (169 + i) = x (k + i) := fun i e => by
    have := List.all_eq_true.1 h3 i (List.mem_range.2 e)
    rw [Bool.and_eq_true] at this
    rw [E (by omega) this.1, lcv_congr _ fun e m => lo _ (of_decide_eq_true (List.all_eq_true.1 this.2 e m)), pb i e]; rfl
  have W : ∀ {j}, j % 256 < 190 → wit D H w j = dv D w j := fun p => if_neg (by simp [free]; omega)
  have N : ∀ I, on56 (1024 * Cn) ib (D (256 * I + 167)) = some true → (wit D H w (256 * I + 167)).getLsbD 56 = true := fun I e => by
    rw [W (by omega)]; exact on56_ok o1 hb _ _ e
  refine ⟨by rw [E (by omega) h1, lcv_var]; exact o1, fun I e => ?_, (rowsG_iff _ _).1 fun r m => ?_,
    by rw [d4, d4, P 0, P 1, P 2, P 3] <;> first | rfl | omega, by rw [E (by omega) h2, lcv_cons, o1]; exact congrArg T.c0 ((fadd_zero _).trans (fmul_one _)),
    by rw [W (by omega), dv, x1, kl_cons, o1]; simp [kl, T.zero], by rw [W (by omega), dv, x2]; rfl,
    fun I e => (x3 I e).imp (N I) fun z => by rw [W (by omega), dv, z]; rfl,
    fun r m y p => ⟨(x4 r m y p).1.1.1, (x4 r m y p).1.1.2, fun u t => N _ (by rcases (x4 r m y p).2 with (z | z) | z; exact z; omega; omega)⟩⟩
  · have t := List.all_eq_true.1 h5 I (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    obtain ⟨lt, t⟩ := t
    rw [← wit_shift D H w I (pi I)]
    generalize vs I = vI at *; generalize Q _ I = qI at *; generalize I = I0 at *; generalize pi I0 = I at *
    refine blkB_ok _ _ _ hh (hO I) ?_ t (mux_ok _ o1 hb (by omega) hh (fun q m => ?_) (hO I))
    · convert gateF_sound g (R.gates I (by omega)) using 2 with u
      rw [WF, WB, WB, Wl_dI _ _ (by omega)]
      simp only [Array.getD_eq_getD_getElem?, bkt_get _ _ _ (show I < B.d.NB by omega), Option.getD_some, List.filter_filter]
      rw [List.filter_congr (q := fun x => x[0]! = I ∧ x[1]! = u) fun x _ => by generalize x[0]! = a; generalize x[1]! = b; by_cases a = I <;> simp [*]]
      refine congrArg _ (lcv_congr _ fun e m => lo _ ?_)
      simp only [Wl, List.mem_append, List.mem_map, List.mem_filter] at m
      rcases m with (⟨y, ⟨p, -⟩, rfl⟩ | ⟨y, -, rfl⟩) | ⟨y, ⟨p, -⟩, rfl⟩
      · have := of_decide_eq_true (List.all_eq_true.1 w3 y p); dsimp only; omega
      · dsimp only; omega
      · exact of_decide_eq_true (List.all_eq_true.1 w4 y p)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
      rw [Array.getD_eq_getD_getElem?]
      cases z : (tabB b B Cn ib)[k]?
      exacts [rfl, tb _ (Array.mem_of_getElem? z)]
  · have := List.all_eq_true.1 h4 r m
    simp only [Bool.and_eq_true] at this
    exact (dot_ok D H _ _ this.1.1).trans ((hh _ this.2).trans (sub_ok D H _ _ this.1.2).symm)
/-- The table of the file: a function of dump, hints and cells -/
def tabOf (b : ByteArray) (Cn : Nat) (h : Hint) (v : Nat → K) : Nat → K := wit h.D h.H (extF b (parseF b) Cn v)
theorem fitF_ok (a : fitF Cn r0 b c id rk h = true) : (framed c = true ∧ gwF b (parseF b).d = true ∧ wfF (parseF b) Cn r0 = true) ∧
    (RelF b (parseF b) Cn v x → Seal c id rk (d4 x 0) (tabOf b Cn h v)) := by
  simp only [fitF, Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨-, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := a
  have z : wd c 1 = 0 := by simp only [framed, Bool.and_eq_true, decide_eq_true_eq] at a2; exact a2.1.1.1.1.2
  exact ⟨⟨a2, a6⟩, fun R => flF_seal z a3 a4 a5 R fun i e => by rw [Nat.zero_add]; exact R.pub i e⟩
theorem admitF_ok (a : admitF O cid s b c id rk h = true) : cidF O (hdF s c) s[29]! c b = cid ∧ fitF (cnOf s) 4 b c id rk h = true := by
  simp only [admitF, Bool.and_eq_true, decide_eq_true_eq] at a; exact ⟨a.1.1, a.2⟩
end CommitFirst
#print axioms CommitFirst.fitF_ok
