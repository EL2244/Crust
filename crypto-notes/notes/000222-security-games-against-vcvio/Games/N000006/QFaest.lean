import Faest.QMain
import Faest.QMainSuf
import Potluck.Spec.QuantumGame
import Games.N000006.Faest
import Games.N000006.Quantum
/-! Note 000006: the quantum forgery games of FAEST against forgers with complex amplitudes, in the model of note 000005. -/
open Sylvanite Sylvanite.Quantum Faest Faest.Ctx
namespace Games.N000006
section
variable {S S' S'' : Faest.Sig} {m d N : ℕ} {α β σ Y : Type} {RY : Y → Type} {M : Reg Query}

theorem ofProg_bind (p : Prog S α) (f : α → Prog S β) : QProg.ofProg (m := m) (d := d) (p.bind f) = (QProg.ofProg p).bind fun a => .ofProg (f a) := by
  induction p <;> simp only [Prog.bind, QProg.ofProg, QProg.bind, *]
theorem qsim_bind (h : ∀ q : S.Q, σ → Prog S' (S.R q × σ)) (ov) (p : QProg S m d α) (f : α → QProg S m d β) (s) :
    (p.bind f).simulate h ov s = (p.simulate h ov s).bind fun o => (f o.1).simulate h ov o.2 := by
  induction p generalizing s <;> simp only [QProg.bind, QProg.simulate, qbind_assoc, *]
theorem qsim_ofProg (h : ∀ q : S.Q, σ → Prog S' (S.R q × σ)) (ov) (p : Prog S α) (s) :
    (QProg.ofProg (m := m) (d := d) p).simulate h ov s = .ofProg (p.simulate h s) := by
  induction p generalizing s <;> simp only [QProg.ofProg, QProg.simulate, Prog.simulate, ofProg_bind, *]
theorem qsim_lift (g : ∀ q : S.Q, Prog S' (S.R q)) (h : ∀ q : S'.Q, σ → Prog S'' (S'.R q × σ)) (ov) (p : QProg S m d α) (s) :
    (p.lift g).simulate h ov s = p.simulate (fun q s => (g q).simulate h s) ov s := by
  induction p generalizing s <;> simp only [QProg.lift, QProg.simulate, qsim_bind, qsim_ofProg, *]

theorem qAtMost_mono {w w'} {p : QProg S m d α} {n n'} (h : p.AtMost w w' n) (le : n ≤ n') : p.AtMost w w' n' := by
  induction p generalizing n n' with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i (h i) le
  | gate U _ k ih => exact ih h le
  | measure b k ih => exact fun i => ih i (h i) le
  | query q k ih =>
    simp only [QProg.AtMost] at h ⊢; split <;> simp only [*, if_true, Bool.false_eq_true, if_false] at h
    exacts [⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩, fun r => ih r (h r) le]
  | qquery x put _ k ih =>
    simp only [QProg.AtMost] at h ⊢; split <;> simp only [*, if_true, Bool.false_eq_true, if_false] at h
    exacts [⟨h.1.trans le, ih h.2 (by omega)⟩, ih h le]

theorem atMost_near {w w'} {p : QProg S m d α} {n} (δ U) (h : p.AtMost w w' n) : (near δ U p).AtMost w w' n := by
  unfold near; split <;> exact h

/-- The rational form makes the same queries. A superposition query has the weight `a`. -/
theorem atMost_steps (w : Y → Bool) (w' : Query → Bool) (a : ℕ) (ha : ∀ q, (w' q).toNat ≤ a) (v : Y → ℕ) (hv : ∀ y, (w y).toNat ≤ v y)
    (c : QDice m M Y RY α) (ε n) (h : (dice c).Cost (weight a v) n) : (steps N c ε).AtMost w w' n := by
  induction c generalizing ε n with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i _ _ (cost_sample.1 h i)
  | query x k ih =>
    obtain ⟨h0, h⟩ := cost_query.1 h
    rcases x with (I | q) | y
    · refine atMost_near _ _ ?_
      induction List.finRange I.n with
      | nil => exact ih _ _ _ (h _)
      | cons i l ih' => exact fun r => by cases r; exacts [ih', ih _ _ _ (h _)]
    · have := ih () ε _ (h ())
      simp only [weight] at h0 this
      rw [steps]; split
      · rw [QProg.AtMost]; split
        · rename_i e
          obtain ⟨j, -, e⟩ := List.any_eq_true.1 e
          have one : 1 ≤ a := by simpa [e] using ha _ |>.trans' (by rw [e]; rfl)
          exact ⟨by omega, qAtMost_mono this (by omega)⟩
        · exact qAtMost_mono this (by omega)
      · exact qAtMost_mono this (by omega)
    · have := hv y
      simp only [weight] at h0 h
      rw [steps, QProg.AtMost]; split
      · rename_i e; simp only [e, Bool.toNat_true] at this
        exact ⟨by omega, fun r => qAtMost_mono (ih r ε _ (h r)) (by omega)⟩
      · exact fun r => qAtMost_mono (ih r ε _ (h r)) (by omega)

theorem qAtMost_lift (g : S.Q → S'.Q) (G : ∀ q : S.Q, Prog S' (S.R q)) (c : ∀ q, S'.R (g q) → S.R q)
    (hG : ∀ q, G q = .query (g q) fun r => .pure (c q r)) (w w') (f : α → β) (p : QProg S m d α) (n : ℕ)
    (h : p.AtMost (fun q => w (g q)) w' n) : ((p.lift G).bind fun a => .pure (f a)).AtMost w w' n := by
  induction p generalizing n with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i n (h i)
  | gate U _ k ih => exact ih n h
  | measure b k ih => exact fun i => ih i n (h i)
  | query q k ih =>
    simp only [QProg.lift, hG, QProg.ofProg, QProg.bind, QProg.AtMost] at h ⊢; split <;> simp only [*, if_true, Bool.false_eq_true, if_false] at h
    exacts [⟨h.1, fun r => ih _ _ (h.2 _)⟩, fun r => ih _ _ (h _)]
  | qquery x put _ k ih =>
    simp only [QProg.lift, QProg.bind, QProg.AtMost] at h ⊢; split <;> simp only [*, if_true, Bool.false_eq_true, if_false] at h
    exacts [⟨h.1, ih _ h.2⟩, ih _ h]
end

variable (C : Ctx) (det : Bool) {M : Reg Query} (N : ℕ)

/-- Forgers with complex amplitudes on the register `M`. Signing queries are classical. -/
abbrev QuantumForger (M : Reg Query) := PK C.P → QDice C.P.M M (Std C).Q (Std C).R (Bits × Option Bits)

/-- Its meaning in note 000005, as a forger in the standard games. -/
noncomputable def meaning (A : QuantumForger C M) : Forger Query (fun _ => C.Ans) Bits (PK C.P) (Option Bits) :=
  fun pk => den (fun q => Comp.ask (R := (Std C).R) (.inl q)) (dice (A pk))

/-- A program over the hashes and the signer as a forger of the note. -/
def wired {d} (p : PK C.P → QProg (Std C) C.P.M d (Bits × Option Bits)) : C.QForger := ⟨d, fun pk =>
  ((p pk).lift (S := Std C) (S' := C.WSig) fun
    | .inl q => Prog.ask (S := C.WSig) (.ro q) | .inr m => Prog.ask (S := C.WSig) (.sign m)).bind fun o => .pure (o.1, o.2.getD [])⟩

/-- Its rational form, as a forger of the note. -/
noncomputable def rational (A : QuantumForger C M) (ε : ℝ) : C.QForger := ⟨dim M N, fun pk =>
  ((approx N (A pk) ε).lift (S := Std C) (S' := C.WSig) fun
    | .inl q => Prog.ask (S := C.WSig) (.ro q) | .inr m => Prog.ask (S := C.WSig) (.sign m)).bind fun o => .pure (o.1, o.2.getD [])⟩

theorem game_near {σ} (O : C.Key → PK C.P → ∀ q : WQ, σ → Prog C.O (C.WSig.R q × σ)) (f : List (Bits × Option Bits) → σ)
    (hro : ∀ k pk q s, O k pk (.ro q) s = .query q fun r => .pure (r, s))
    (hsign : ∀ k pk m l, O k pk (.sign m) (f l) = (C.signBits det k pk m).bind fun s => .pure (s, f ((m, s) :: l)))
    (fresh) (new : σ → Bits → Bits → Bool) (e : ∀ l m s, fresh l (m, some s) = new (f l) m s)
    (A : QuantumForger C M) {d} (p : PK C.P → QProg (Std C) C.P.M d (Bits × Option Bits)) {ε : ℝ}
    (hp : ∀ pk, Follows (fun q => Comp.ask (R := (Std C).R) (.inl q)) (A pk) (p pk) ε) :
    |probQROM ((QProg.ofProg C.keyGen).bind fun k : C.Key × PK C.P => (((wired C p).run k.2).simulate (O k.1 k.2) (fun _ _ => none) (f [])).bind
        fun r => .ofProg ((C.verifyBits k.2 r.1.1 r.1.2).bind fun ok => .pure (ok && new r.2 r.1.1 r.1.2))) -
      wins C ((scheme C det).forge fresh (meaning C A))| ≤ ε := by
  let h (k : C.Key × PK C.P) : ∀ q : (Std C).Q, σ → Prog C.O ((Std C).R q × σ)
    | .inl q, s => O k.1 k.2 (.ro q) s | .inr m, s => O k.1 k.2 (.sign m) s
  refine (congrArg₂ (fun (a : ℚ) (b : ℝ) => |a - b|) (congrArg probQROM (congrArg _ ?_)) (congrArg (wins C) ?_)).trans_le <| follows_near (fun q => Comp.ask (R := (Std C).R) (.inl q)) C.keyGen h
    (fun k r => (C.verifyBits k.2 r.1.1 (r.1.2.getD [])).bind fun ok => .pure (ok && new r.2 r.1.1 (r.1.2.getD [])))
    (fun k q s => by simp [h, hro, Comp.ask, Comp.sim, dice, Comp.bind]) (fun k => A k.2) (fun k => p k.2) (fun _ => f []) fun k => hp _
  · funext k
    simp only [wired, close, qsim_bind, qsim_lift, qbind_assoc, QProg.simulate, QProg.bind]
    congr; funext q s; rcases q with q | m <;> exact Prog.bind_pure' _
  · simp only [Scheme.forge, scheme, bind_assoc, Comp.bind, meaning]
    congr; funext k
    rw [sim_map f ((scheme C det).signer k.2 k.1), bind_assoc]
    · congr; funext ⟨⟨m, s⟩, l⟩
      cases s with
      | none =>
        have : Signature.parse C.P [] = none := if_neg (by simp [Params.sigLen])
        simp [verifyBits, this, dice, Comp.bind, Prog.bind]
      | some s => simp [e, Bool.and_comm, dice_bind, dice, Comp.bind]
    · rintro (q | m) l
      · simp only [h, hro]; rfl
      · simp only [h, hsign, dice_bind, Scheme.signer, scheme, bind_assoc]; rfl

theorem wired_near (A : QuantumForger C M) {d} (p : PK C.P → QProg (Std C) C.P.M d (Bits × Option Bits)) {ε : ℝ}
    (hp : ∀ pk, Follows (fun q => Comp.ask (R := (Std C).R) (.inl q)) (A pk) (p pk) ε) :
    |(if det then C.advQEUFDet 0 (wired C p) else C.advQEUF (wired C p) : ℚ) - wins C ((scheme C det).euf (meaning C A))| ≤ ε ∧
    |(if det then C.advQSUFDet 0 (wired C p) else C.advQSUF (wired C p) : ℚ) - wins C ((scheme C det).suf (meaning C A))| ≤ ε := by
  have := game_near C det (C.qOracles (C.pickRho det)) (·.map (·.1)) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by simp [qOracles, signBits, bind, pure]) (fun l o => @decide (o.1 ∉ l.map Prod.fst) (Classical.propDecidable _))
    (fun l m _ => !l.contains m) (by simp) A p hp
  have that := game_near C det (C.qSufOracles (C.pickRho det)) id (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by simp [qSufOracles, signBits, bind, pure]) (fun l o => @decide (o ∉ l) (Classical.propDecidable _))
    (fun l m s => !l.contains (m, some s)) (by simp) A p hp
  constructor
  · cases det <;> convert this <;> first | rfl | simp [Scheme.euf]
  · cases det <;> convert that <;> first | rfl | simp [Scheme.suf]

/-- A forger with complex amplitudes wins the standard game as often as its rational form wins the note's, up to `ε`. -/
theorem qeuf_near (A : QuantumForger C M) (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε) :
    |(if det then C.advQEUFDet 0 (rational C N A ε) else C.advQEUF (rational C N A ε) : ℚ) - wins C ((scheme C det).euf (meaning C A))| ≤ ε :=
  (wired_near C det A _ fun pk => approx_follows _ (hA pk) hε).1

/-- The same for strong unforgeability. -/
theorem qsuf_near (A : QuantumForger C M) (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε) :
    |(if det then C.advQSUFDet 0 (rational C N A ε) else C.advQSUF (rational C N A ε) : ℚ) - wins C ((scheme C det).suf (meaning C A))| ≤ ε :=
  (wired_near C det A _ fun pk => approx_follows _ (hA pk) hε).2

/-- With `q` queries to the hashes in all, classical or in superposition, the rational form makes at most `q` to each hash, and it keeps `qs`. -/
theorem rational_bounded (A : QuantumForger C M) (q qs : ℕ)
    (hA : ∀ pk, (dice (A pk)).Cost (weight 1 hashes) q ∧ (dice (A pk)).Cost (weight 0 signs) qs) (ε : ℝ) :
    C.QBounded (rational C N A ε) (fun _ => q) qs := fun pk => by
  have h := fun w w' n h => qAtMost_lift (S := Std C) (S' := C.WSig) (Sum.elim .ro .sign)
    (fun | .inl q => Prog.ask (S := C.WSig) (.ro q) | .inr m => Prog.ask (S := C.WSig) (.sign m)) (fun | .inl _ => id | .inr _ => id)
    (fun q => by cases q <;> rfl) w w' (fun o : Bits × Option Bits => (o.1, o.2.getD [])) (approx N (A pk) ε) n h
  exact ⟨fun t => h _ _ _ (atMost_near _ _ (atMost_steps _ _ 1 (fun _ => Bool.toNat_le _) hashes
      (by rintro (x | x); exacts [Bool.toNat_le _, le_rfl]) _ _ _ (hA pk).1)),
    h _ _ _ (atMost_near _ _ (atMost_steps _ _ 0 (fun _ => le_rfl) signs (by rintro (x | x) <;> exact le_rfl) _ _ _ (hA pk).2))⟩

/-- The note's bound for deterministic signing holds for forgers with complex amplitudes in the standard game, up to any `ε`. -/
theorem qfaest_bound (s : ParamSet) (T : Tables s.params) (b : Bool) (hT : (faest s T b).TablesOK) (A : QuantumForger (faest s T b) M)
    (hA : ∀ pk, Plain N (A pk)) (q qs : ℕ) (hq : ∀ pk, (dice (A pk)).Cost (weight 1 hashes) q ∧ (dice (A pk)).Cost (weight 0 signs) qs)
    (η g : ℚ) (h0 : 0 ≤ η) (h8 : η ≤ 1 / 8) (hg : (faest s T b).Unguessable g) (rt) (hrt : IsRoot rt) {ε : ℝ} (hε : 0 < ε) :
    let C := faest s T b
    let B := rational C N A ε
    wins C ((scheme C true).euf (meaning C A)) ≤ ε + (C.qEpsColl rt (fun _ => q) qs + (C.qOmegaEuf rt (fun _ => q) qs .tree η g (C.famPunct B)
      + rt q * C.qOmega rt (fun _ => q) qs .tree η g (C.famFind B) C.finBit 0) ^ 2 : ℚ) := by
  intro C B
  have h := qEufCmaDet s T b hT B _ qs (rational_bounded C N A q qs hq ε) .tree (by simp) η g h0 h8 hg rt hrt 0
  have := (abs_le.1 (qeuf_near C true N A hA hε)).1
  have h' := (Rat.cast_le (K := ℝ)).2 h
  simp only [if_true] at this
  linarith

/-- The game with presignatures: the rational form wins as often, up to `ε`. -/
theorem qpre_near (strong : Bool) (A : PK C.P → QDice C.P.M M C.PreSig.Q C.PreSig.R (Bits × Bits)) (hA : ∀ pk, Plain N (A pk)) {ε : ℝ} (hε : 0 < ε) :
    |probQROM (C.qPreGame strong ⟨dim M N, fun pk => approx N (A pk) ε⟩) - wins C ((dice (S := C.O) C.keyGen).bind fun k =>
      ((den (fun q => Comp.ask (R := C.PreSig.R) (.ro q)) (dice (A k.2))).sim (fun y s => dice (C.preOracles k.1 k.2 y s)) {}).bind fun r =>
        dice ((C.verifyBits' k.2 r.1.1 r.1.2).bind fun ok => .pure (ok && C.isFresh strong r.2.signed r.1.1 r.1.2)))| ≤ ε :=
  approx_near _ C.keyGen (fun k => C.preOracles k.1 k.2) _ (fun _ _ _ => rfl) (fun k => A k.2) (fun _ => hA _) {} hε

end Games.N000006
