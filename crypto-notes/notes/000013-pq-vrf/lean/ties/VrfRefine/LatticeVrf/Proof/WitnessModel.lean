import VrfRefine.LatticeVrf.Proof.Run
import Vrf.Lattice.Witness.AnyKey
import Vrf.Lattice.Witness.Broken
import Vrf.Lattice.Proof.Tables
/-! # The model at constant tables, a body that leaves a rest, and a run that proves -/
noncomputable section
namespace VrfRefine.LatticeVrf.Witness
open Classical Vrf.Lattice Vrf.Lattice.Witness Vrf.Core Common Common.Hop
variable {P : Params} {α β : Type}

theorem word_const {L : ℕ} (a : Fin 256) {i : ℕ} (h : i < L) : word (L := L) (fun _ => a) i 1 = a := by simp [word, h]
theorem word_zero {L : ℕ} (i : ℕ) : word (L := L) (fun _ => 0) i 1 = 0 := by simp [word]
theorem challenge_zero (j) : challenge (P := P) (fun _ => 0) j = 0 := by simp [challenge, word_zero]
theorem output_zero : output (P := P) (fun _ => 0) = fun _ => 0 := by funext i; simp [output, word_zero]
theorem challenge_top (h : 0 < P.stream) (t : 0 < P.T) : challenge (P := P) (fun _ => 255) ⟨0, t⟩ = 1 := by
  simp [challenge, word_const _ h]
theorem parts (body claim : Bytes) (h : body.length = P.body) :
    (body ++ claim).take P.body = body ∧ (body ++ claim).drop P.body = claim := ⟨List.take_left' h, List.drop_left' h⟩
theorem blank_zero (B : Blanks P) (x) : fixed (fun _ _ => 0) (verify P (zeroKey P) x (blank P 1)) = .pure (some fun _ => 0) := by
  rw [fixed_eval _ (verify_noDraw ..), ← verifyBy_eq, eval_blank B B.2.2.1, if_pos fun j => by rw [challenge_zero]; rfl, output_zero]
theorem blank_top (B : Blanks P) (h : 0 < P.stream) (t : 0 < P.T) (x) :
    fixed (fun _ _ => 255) (verify P (zeroKey P) x (blank P 1)) = .pure none := by
  rw [fixed_eval _ (verify_noDraw ..), ← verifyBy_eq, eval_blank B B.2.2.1, if_neg fun c => ?_]
  exact absurd ((c ⟨0, t⟩).trans (challenge_top h t)) (show ¬ (-8 : ℤ) % 2 = 1 by decide)

/-! ## A body that leaves the rest 1 -/
theorem inOrder_undoes {m : StateM ℕ α} {w : ℕ → ℕ} {a : α} (h : ∀ M, m (w M) = (a, M)) (n M : ℕ) :
    inOrder n (fun _ => m) (w^[n] M) = (fun _ => a, M) := by
  induction n with
  | zero => exact Prod.ext (funext fun i => i.elim0) rfl
  | succ n ih =>
    simp only [inOrder, Bind.bind, StateT.bind, Function.iterate_succ_apply', h, ih, pure, StateT.pure]
    exact Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl
theorem eachCoef_undoes {m : StateM ℕ ℤ} {w : ℕ → ℕ} {a : ℤ} (h : ∀ M, m (w M) = (a, M)) (n M : ℕ) :
    eachCoef n (fun _ _ => m) ((w^[256])^[n] M) = (fun _ => .of fun _ => a, M) := inOrder_undoes (inOrder_undoes h 256) n M
theorem bind_at {m : StateM ℕ α} {f : α → StateM ℕ β} {s a s'} (h : m s = (a, s')) : (m >>= f) s = f a s' := by
  show f (m s).1 (m s).2 = _; rw [h]
/-- Reading from 1 leaves 1. -/
def Stays (m : StateM ℕ α) : Prop := (m 1).2 = 1
theorem Stays.bind {m : StateM ℕ α} {f : α → StateM ℕ β} (h : Stays m) (h' : ∀ a, Stays (f a)) : Stays (m >>= f) := by
  have e : (m >>= f) 1 = f (m 1).1 (m 1).2 := rfl
  unfold Stays; rw [e, h]; exact h' _
theorem stays_inOrder {n : ℕ} {f : Fin n → StateM ℕ α} (h : ∀ i, Stays (f i)) : Stays (inOrder n f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => rfl
theorem stays_hinted (δ ℓ n : ℕ) (d W u) : Stays (hinted δ (ℓ := ℓ) (n := n) d W u) :=
  stays_inOrder fun i => stays_inOrder fun k => by
    have : ∀ b < 32, ((hintTable b).read 1).2 = 1 := by decide +kernel
    dsimp only
    split_ifs with b
    exacts [Stays.bind (this _ b) fun _ => rfl, rfl]
theorem stays_foldlM {f : β → α → StateM ℕ β} (h : ∀ b a, Stays (f b a)) (l : List α) (b : β) : Stays (l.foldlM f b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons]; exact (h b a).bind fun _ => ih _
theorem stays_digits (M : Masked) {n : ℕ} (φ : Blocks M.ℓ n) : Stays (M.digits (hinted M.step) φ) :=
  (stays_foldlM (fun _ _ => (stays_hinted ..).bind fun _ => by rfl) _ _).bind fun _ => (stays_hinted ..).bind fun _ => by rfl
/-- The integer that codes c = 0 and z = 0 above the rest 1. -/
def padded (P : Params) (F : Vrf.Lattice.Tables) : ℕ := (F.c.write 8)^[P.T] (((F.z.write P.Z)^[256])^[P.n0] 1)
theorem decode_padded (hP : P.Sized) (K : Head P) {body} (e : le body = padded P P.tables) :
    (decode P.tables K body).2 = 1 ∧ (decode P.tables K body).1.1 = fun _ => 0 := by
  have c := inOrder_undoes (m := (fun s : ℕ => (s : ℤ) - 8) <$> P.tables.c.read) (w := P.tables.c.write 8) (a := 0) (fun M => by
    simp only [Functor.map, StateT.map, Table.read_write sum_tables_c (getD_gaussTable_pos _ (by omega) : 0 < P.tables.c.getD 8 0)]; rfl) P.T
  have z := eachCoef_undoes (m := (fun s : ℕ => (s : ℤ) - P.Z) <$> P.tables.z.read) (w := P.tables.z.write P.Z) (a := 0)
    (fun M => by
      simp only [Functor.map, StateT.map, Table.read_write (sum_tables_z hP) (getD_gaussTable_pos _ (by omega) : 0 < P.tables.z.getD P.Z 0)]
      exact Prod.ext (sub_self _) rfl) P.n0
  unfold decode
  rw [e, padded, StateT.run, bind_at (c _), bind_at (z _)]
  exact ⟨Stays.bind ((stays_digits ..).bind fun _ => stays_digits ..) fun _ => by rfl, rfl⟩
theorem padded_fits : padded cat1 cat1.tables < 256 ^ 852 := by rw [← Exec.tables1]; decide +kernel

theorem rest_refused (g pk x) (body claim : Bytes) (l : body.length = P.body) (h : ∀ K : Head P, (decode P.tables K body).2 ≠ 0) :
    fixed g (verify P pk x (body ++ claim)) = .pure none := by
  rw [run_verify, (parts _ _ l).1, decides]
  simp only [h, false_and, if_false, ite_self]

/-! ## A run that proves -/
theorem some_run {e : ℕ} (c : Complete P (e + 1)) {rule} (hr : Precise P rule) (x rnd) :
    ∃ g seed π, fixed g ((·.1) <$> (expandSeed P seed >>= (prove rule · x rnd))) = .pure (some π) := by
  by_contra n
  have := c rule hr x rnd
  rw [Scheme.gapAt, pr_one (E := rom P) (Proof.whole_tabled (Proof.whole_random _) _) fun g => ?_] at this
  · exact absurd this (not_le.2 (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two e.succ_ne_zero))
  show fixed g (keygen P >>= _) = _
  simp only [keygen, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, fixed_bind g (sample _)]
  refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ (.pure True))
  obtain ⟨k, hk⟩ : ∃ k, fixed g (expandSeed P seed) = .pure k := ⟨_, run_expand g seed⟩
  obtain ⟨r, p⟩ : ∃ r, fixed g (prove rule k x rnd) = .pure r := ⟨_, run_prove g rule k x rnd⟩
  simp only [Scheme.fails, LatticeVrf.fixed_bind, LatticeVrf.fixed_map, hk, p, run_evaluate, PMF.pure_bind]
  cases h : r.1 with
  | none => rfl
  | some π => exact absurd ⟨g, seed, π, by rw [LatticeVrf.fixed_map, LatticeVrf.fixed_bind, hk, PMF.pure_bind, p, PMF.pure_bind, h]⟩ n
theorem first_of {Q γ : Type} {A : Q → Type} {g} {p : Prog Q A (α × β)} {f : α × β → γ} {a a' c}
    (h : fixed g ((fun r => (r.1, f r)) <$> p) = .pure (a, c)) (h' : fixed g ((·.1) <$> p) = .pure a') : a = a' := by
  have := congrArg (PMF.map Prod.fst) h
  rw [← Hop.fixed_map, Functor.map_map, PMF.pure_map] at this
  exact pure_inj (this.symm.trans h')
theorem empty_hits (h : P.offset 7 ≠ 0) (rule x) : (scheme P rule).hits (rom P) (fun _ _ => .univ) (fun _ => pure ([], x, [])) = 0 := by
  have : verify P [] x [] = pure none := if_neg fun c => h c.1.1.symm
  refine (Proof.pr_eq (Proof.whole_tabled (Proof.whole_random _) _) (p' := pure False) fun g => ?_).trans
    (by simp [Env.Pr, Env.law, Pure.pure, lawWith, PMF.pure_map])
  simp only [LawfulMonad.pure_bind, this]; simp
end VrfRefine.LatticeVrf.Witness
