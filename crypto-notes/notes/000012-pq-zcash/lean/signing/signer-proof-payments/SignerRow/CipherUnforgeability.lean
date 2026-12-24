import SignerRow.CipherToFunction
import SignerRow.KeyHiding
/-! Unforgeability with BLAKE3's block cipher modeled as an ideal cipher, with forward and inverse queries. Devices hold no state. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf TowerField Sq
open BlakeCipher (ρ rho1)
attribute [local irreducible] fK fD
/-- the knowledge theorem knowC, with no collision -/
theorem knowD {α β : Type} {ε : ℝ} {G Q : ℕ} (N : ℕ → Ln) {p : ℕ → List K → IOP (List K) Cell (List K) α} {Φ : ℕ → List K → List (Tab (List K)) → α → Prop} (s : ∀ g < G, ∀ x u, (p g x).Safe ε (Φ g x) [u]) (e0 : 0 ≤ ε) (e1 : 1 / 2 ^ 192 ≤ G * ε) (q0 : Q ≤ 2 ^ 131) (A : OP _ _ β)
    (hQ : ∀ ω, (A.calls ((SC.cip ff).ans ω)).length ≤ Q) : (SC.cip ff).Pr (fun ω => let D := back ((SC.cip ff).log ω A ∅); ¬ (¬ sig.Col (· ∈ D) ∧ ∀ g < G, (N g).Know (p g) (Φ g) D)) ≤ BlakeCipher.ρ * (Q * (G * ε) + 3 / 2 * Q ^ 2 / 2 ^ 256) := by
  obtain ⟨Bad, hb⟩ : ∃ Bad : Log In Cell → In × Cell → Prop, ∀ B e, Bad B e ↔ ∃ g ∈ range G, (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) (Φ g) B e := ⟨_, fun _ _ => .rfl⟩
  have hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ G * ε * Fintype.card Cell := fun B x => by
    have : #{y | Bad B (x, y)} ≤ ∑ g ∈ range G, #{y | (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) (Φ g) B (x, y)} := le_trans (card_le_card fun y m => have ⟨g, a, b⟩ := (hb _ _).1 (mem_filter.1 m).2; mem_biUnion.2 ⟨g, a, mem_filter.2 ⟨mem_univ _, b⟩⟩) card_biUnion_le
    refine (Nat.cast_le.2 this).trans ?_
    rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun g _ => (N g).fmt.bad_density _ _ e0 B x).trans (le_of_eq ?_)
    rw [card_range, nsmul_eq_mul, mul_assoc]
  have r0 := zero_le_one.trans BlakeCipher.rho1
  have ro : 2 ^ 131 * 4 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ BlakeCipher.ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (4 : ℕ) * (4 : ℕ) : ℝ) := by
    rw [cO]; set_option exponentiation.threshold 600 in norm_num [BlakeCipher.ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := SC.stepC ff (R := fun D => sig.Rb Bad (back D)) (u := G * ε) (v := 1 / 2 ^ 256) (p := 1 / 2 ^ 256) (by positivity) (by positivity) (by positivity) r0 ro.1 rp.1 rp.2 (fun d => by convert den (.refl Out) d; rfl)
    (fun D x n => by
      have := wt.fwd hB _ (prj x) n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
      have l : (#(back D) : ℝ) ≤ #D := Nat.cast_le.2 (card_image_le.trans (card_filter_le ..))
      refine le_trans (Nat.cast_le.2 (card_le_card fun y m => mem_filter.2 ⟨mem_univ _, ?_⟩)) (this.trans (by gcongr))
      have := (mem_filter.1 m).2; rw [back_ins] at this; split at this; exact this; exact (n this).elim)
    (fun D x c n i f b => by
      rw [back_ins] at b; split at b; swap; exact n b
      rename_i o; replace i : _ = 4 := i o
      refine ((Sig.flip fun u => ?_).1 b).elim n fun h => have ⟨_, _, _, _, _, ⟨_, t, _⟩, _⟩ := (hb _ _).1 h; t.is.1.2 i
      simp only [Sig.L1, Sig.forb, if_pos i, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
      obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; swap; cases u; swap; cases b; swap; cases u
      obtain ⟨e, m2, rfl⟩ := mem_image.1 me; obtain ⟨me, o'⟩ := mem_filter.1 m2
      exact f e me (o'.symm.trans ((congrArg emb (Sum.inr.inj b)).trans o))) fun k => by
      have : #{x : Out | ¬ SC.Is (k, x)} ≤ #((univ : Finset (Leaf.Dg × K)).image fun p => (p.1, cT p.2)) := card_le_card fun x m => mem_image.2 ⟨(x.1, x.2.c), mem_univ _, congrArg (·.2) (not_imp.1 (mem_filter.1 m).2).1⟩
      refine (Nat.cast_le.2 (this.trans card_image_le)).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right e1 (by positivity)))
      rw [card_univ, Fintype.card_prod, cO, cD, cK, ← pow_add, Nat.cast_pow, Nat.cast_pow, show 512 = 192 + (256 + 64) from rfl, pow_add _ 192]; field_simp; norm_num
  have := (SC.cip ff).bound (by positivity) (by positivity) st (D0 := ∅) Sig.not_rb_empty (by simpa) A hQ
  rw [Ideal.PrC_empty] at this
  refine ((SC.cip ff).Pr_mono fun ω c => by_contra fun n => c ⟨fun x => n (.inl x), fun g l L z y a t m r => ?_⟩).trans (this.trans (le_of_eq (by simp; ring)))
  have k := (N g).fmt.readout (ver := fun x => .commit 0 (p g x)) (fun _ _ b => (hb _ _).2 ⟨g, mem_range.2 l, b⟩) n (s g l _) (.commit (Ln.acc r [] (Ln.good t m)))
  exact (congrArg (fun x => Φ g _ (List.mapIdx _ x) a) (Ln.it_roots _ _)).mp k
/-- the attacker: forward and backward calls of the cipher, requests, leaks -/
inductive GmP (ι X Rq Rl α : Type) : Type
  | ret (a : α)
  | ask (q : Qy) (k : En → GmP ι X Rq Rl α)
  | sign (i : ι) (r : Rq) (k : Rl → GmP ι X Rq Rl α)
  | leak (i : ι) (k : X → GmP ι X Rq Rl α)
variable {Key Tk Rq Rl Sd X ι α β W σ : Type} {IM J : Rq → Type}
/-- at most a calls and n requests -/
inductive GmP.Bd : GmP ι X Rq Rl α → ℕ → ℕ → Prop
  | ret {x a n} : Bd (.ret x) a n
  | ask {q k a n} : (∀ e, Bd (k e) a n) → Bd (.ask q k) (a + 1) n
  | sign {i r k a n} : (∀ l, Bd (k l) a n) → Bd (.sign i r k) a (n + 1)
  | leak {i k a n} : (∀ x, Bd (k x) a n) → Bd (.leak i k) a n
/-- at most m requests to device i -/
inductive GmP.Per (i : ι) : GmP ι X Rq Rl α → ℕ → Prop
  | ret {x m} : Per i (.ret x) m
  | ask {q k m} : (∀ e, Per i (k e) m) → Per i (.ask q k) m
  | own {r k m} : (∀ l, Per i (k l) m) → Per i (.sign i r k) (m + 1)
  | oth {j r k m} : j ≠ i → (∀ l, Per i (k l) m) → Per i (.sign j r k) m
  | leak {j k m} : (∀ x, Per i (k x) m) → Per i (.leak j k) m
theorem GmP.Bd.per {A : GmP ι X Rq Rl α} {a n} (h : A.Bd a n) (i) : ∀ m ≥ n, A.Per i m := by
  induction h with
  | ret => exact fun _ _ => .ret
  | ask _ ih => exact fun m l => .ask (ih · m l)
  | leak _ ih => exact fun m l => .leak (ih · m l)
  | @sign j _ _ _ _ _ ih => rintro (_ | m) l; omega; by_cases e : j = i; exacts [e ▸ .own fun _ => e ▸ ih _ m (by omega), .oth e (ih · _ (by omega))]
def fwd : OP In Ent α → OP Qy En α
  | .ret a => .ret a
  | .ask z k => .ask (.inl (emb z)) fun e => fwd (k (z, e.2))
noncomputable def ins (e : En) (D : Finset Ent) : Finset Ent := if On e.1 then insert (prj e.1, e.2) D else D
theorem fwd_eq (ω) (p : OP In Ent α) : (fwd p).run ((SC.cip ff).ans ω) = p.run (ro.ans (fo ω)) ∧ (∀ D, back ((SC.cip ff).log ω (fwd p) D) = ro.log (fo ω) p (back D)) ∧
    ∀ k : α → OP Qy En β, (((fwd p).bind k).calls ((SC.cip ff).ans ω)).length = ((k (p.run (ro.ans (fo ω)))).calls ((SC.cip ff).ans ω)).length + (p.calls (ro.ans (fo ω))).length := by
  induction p with
  | ret => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | ask z k ih => exact ⟨(ih _).1, fun D => ((ih _).2.1 _).trans (congrArg _ ((back_ins ..).trans (if_pos rfl))), fun _ => congrArg (· + 1) ((ih _).2.2 _)⟩
def GmC.of (k : β → GmC Rq Rl α) : OP In Ent β → GmC Rq Rl α
  | .ret b => k b
  | .ask z f => .ask z fun e => GmC.of k (f e)
theorem Only.ofC {φ d q n} {p : OP In Ent β} {k : β → GmC Rq Rl α} (h : Only φ p d) (g : ∀ b, (k b).Bd q n) : (GmC.of k p).Bd (q + d) n := by
  induction h with
  | ret => exact (g _).le (by omega) le_rfl
  | ask _ _ ih => exact .ask ih
noncomputable def peekL (b : Out) : List K → ((K → Ov) → GmC Rq Rl α) → GmC Rq Rl α
  | [], k => k default
  | t :: l, k => .peek t b fun y => peekL b l fun g => k (update g t y)
theorem peek_bd {b q n} : ∀ l (k : _ → GmC Rq Rl α), (∀ g, (k g).Bd q n) → (peekL b l k).Bd (q + l.length) n
  | [], _, h => h _
  | _ :: l, _, h => .peek fun _ => peek_bd l _ fun _ => h _
theorem sm_eq {f g : ro.Ω} {T} {q : Qy} (a : ∀ z : In, z.2.2 = (q.elim id id).1 ∨ kind z = 4 → f z = g z) (c) : sm f T q c = sm g T q c ∧ (On (sm g T q c).1 → ro.ans g (prj (sm g T q c).1) = (prj (sm g T q c).1, (sm g T q c).2)) := by
  have s : sqs f = sqs g := funext₂ fun z y => by rw [sqs, sqs, a _ (.inr (SQ.is _ _ 0 (by omega)).1), a _ (.inr (SQ.is _ _ 1 (by omega)).1), a _ (.inr (SQ.is _ _ 2 (by omega)).1)]
  have t : ∀ x : Out × Out, x.1 = (q.elim id id).1 → at1 f T x = at1 g T x := fun x e => funext fun c => by rw [at1, at1, s, show SQ.cell f (prj x) = sqs f _ _ from rfl, s, a _ (.inl e)]; rfl
  refine ⟨?_, fun o => by cases q <;> exact Prod.ext rfl (if_pos o).symm⟩
  obtain x | ⟨b, y⟩ := q; exact congrFun (t x rfl) c
  have e : pt1 f T b y c = pt1 g T b y c := by simp only [pt1, show ∀ s, f (prj (b, s)) = g (prj (b, s)) from fun s => a _ (.inl rfl)]
  rw [sm, sm, e, t _ (by unfold pt1; split; swap; rfl; next h => exact h.choose_spec.2.1)]
theorem pr_mixC (N) [Fintype X] (E : X × ro.Ω → Prop) : pr E = av fun f0 => pr fun z : X × ro.Ω => E (z.1, mixC N f0 z.2) := by
  let e : ro.Ω × ro.Ω ≃ ro.Ω × ro.Ω := Involutive.toPerm (fun p => (mixC N p.1 p.2, mixC N p.2 p.1)) fun p => Prod.ext (funext fun x => by simp only [mixC]; split <;> rfl) (funext fun x => by simp only [mixC]; split <;> rfl)
  let H := fun ω => pr fun x => E (x, ω)
  rw [pr_swap, pr_avg]
  exact ((((av_prod fun p : ro.Ω × ro.Ω => H p.1).trans (congrArg av (funext fun z => av_const (H z)))).symm.trans (av_equiv e _).symm).trans (av_prod _)).trans (congrArg av (funext fun f0 => ((pr_swap fun z : X × ro.Ω => E (z.1, mixC N f0 z.2)).trans (pr_avg _)).symm))
theorem pr_av {Y : Type} [Fintype X] [Fintype Y] (E : X × Y → Prop) : pr E = av fun x => pr fun y => E (x, y) := pr_avg E
/-- the simulator with its coins and table -/
noncomputable def anF (f : ro.Ω) (s : List Out × Finset Pt) (q : Qy) : En × List Out × Finset Pt := let e := sm f s.2 q (s.1.headD default); (e, s.1.tail, nxT s.2 e)
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι] [Fintype Rq]
namespace Sgn
variable (S : Sgn Key Rq Rl IM J Sd) (x : ι → Key × (Rq → Sd))
/-- THE GAME; devices call forward. Result: output, requests, leaked devices, the attacker's calls that lie on the slice -/
noncomputable def gameP : GmP ι (Key × (Rq → Sd)) Rq Rl α → List (ι × Rq) → List ι → Finset Ent → OP Qy En (α × List (ι × Rq) × List ι × Finset Ent)
  | .ret a, R, L, D => .ret (a, R, L, D)
  | .ask q k, R, L, D => .ask q fun e => gameP (k e) R L (ins e D)
  | .sign i r k, R, L, D => (fwd (S.run (x i).1 r ((x i).2 r))).bind fun l => gameP (k l) ((i, r) :: R) L D
  | .leak i k, R, L, D => gameP (k (x i)) R (i :: L) D
variable (i : ι)
/-- the attacker's calls, and the record without the private calls of device i -/
noncomputable def resG (f : ro.Ω) (an : σ → Qy → En × σ) : GmP ι (Key × (Rq → Sd)) Rq Rl α → σ → Finset Ent → Finset Ent → Finset Ent × Finset Ent
  | .ret _, _, D0, D => (D0, D)
  | .ask q k, s, D0, D => let e := an s q; resG f an (k e.1) e.2 (ins e.1 D0) (ins e.1 D)
  | .sign j r k, s, D0, D => let p := S.run (x j).1 r ((x j).2 r); resG f an (k (p.run (ro.ans f))) s D0 (D ∪ {e ∈ ro.log f p ∅ | j = i → kind e.1 = 3})
  | .leak j k, s, D0, D => if j = i then (∅, D) else resG f an (k (x j)) s D0 D
noncomputable def onlyC (N : List K) (f0 : ro.Ω) : GmP ι (Key × (Rq → Sd)) Rq Rl α → List Out × Finset Pt → Finset Ent → GmC Rq Rl (Finset Ent)
  | .ret _, _, D => .ret D
  | .ask q k, s, D => peekL (q.elim id id).1 N fun g => let e := anF (mixC N f0 fun z => g z.1 z.2.1) s q; let c := onlyC N f0 (k e.1) e.2 (ins e.1 D); if On e.1.1 then .ask (prj e.1.1) fun _ => c else c
  | .sign j r k, s, D => if j = i then .sign r fun l => onlyC N f0 (k l) s D else GmC.of (fun l => onlyC N f0 (k l) s D) (S.run (x j).1 r ((x j).2 r))
  | .leak j k, s, D => if j = i then .ret ∅ else onlyC N f0 (k (x j)) s D
variable {S x i} {N : List K} {f0 : ro.Ω}
theorem onlyC_eq {x'} (h : ∀ j ≠ i, x j = x' j) (A : GmP ι _ Rq Rl α) : S.onlyC x i N f0 A = S.onlyC x' i N f0 A := by
  induction A with
  | ret => rfl
  | ask _ _ ih => funext; simp only [onlyC, ih]
  | sign j r k ih | leak j k ih => funext; simp only [onlyC, ih]; exact if_ctx_congr Iff.rfl (fun _ => rfl) fun n => by rw [h j n]
theorem resC_of {ω a} {k : β → GmC Rq Rl α} (p) : ∀ D, S.resC ω a (GmC.of k p) D = S.resC ω a (k (p.run (ro.ans ω))) (ro.log ω p D) := by
  induction p with
  | ret => exact fun _ => rfl
  | ask _ _ ih => exact fun _ => ih _ _
theorem resC_peek {ω a b D} : ∀ l (k : _ → GmC Rq Rl α), ∃ g, (∀ t ∈ l, ∀ v, g t v = ω (t, v, b)) ∧ S.resC ω a (peekL b l k) D = S.resC ω a (k g) D
  | [], _ => ⟨_, nofun, rfl⟩
  | t :: l, k => have ⟨g, u, e⟩ := resC_peek l fun g => k (update g t fun v => ω (t, v, b)); ⟨_, fun s m v => by rw [update_apply]; split; (subst s; rfl); exact u s ((List.mem_cons.1 m).resolve_left ‹_›) v, e⟩
theorem ins_sub {e D D'} (h : D ⊆ D') : ins e D ⊆ ins e D' := by unfold ins; split; exacts [insert_subset_insert _ h, h]
theorem gameP_sub {ω} (A : GmP ι _ Rq Rl α) : ∀ R L D0 D, let P := S.gameP x A R L D0; let y := P.run ((SC.cip ff).ans ω); L ⊆ y.2.2.1 ∧ (D0 ⊆ back D → y.2.2.2 ⊆ back ((SC.cip ff).log ω P D)) := by
  induction A with
  | ret => exact fun _ _ _ _ => ⟨fun _ => id, id⟩
  | ask _ _ ih => exact fun _ _ _ _ => (ih ..).imp_right fun h u => h ((ins_sub u).trans (back_ins ..).ge)
  | sign j r k ih => intro R L D0 D; simp only [gameP]; rw [run_bnd, Ideal.log_bnd]; exact (ih ..).imp_right fun h u => h (u.trans ((Ideal.sub_log ..).trans ((fwd_eq (β := α) ..).2.1 _).ge))
  | leak _ _ ih => exact fun _ _ _ _ => (ih ..).imp_left fun h _ m => h (.tail _ m)
section
variable {φ d a n} {A : GmP ι (Key × (Rq → Sd)) Rq Rl α} (b : ∀ x r k, Only φ (S.run x r k) d) (h : A.Bd a n)
include b h
theorem capP : ∀ {m}, A.Per i m → ∀ s D, (S.onlyC x i N f0 A s D).Bd (a * (N.length + 1) + n * d) m := by
  induction h with
  | ret => exact fun _ _ _ => .ret
  | @ask _ _ a n _ ih => rintro _ (_ | u) _ _; exact (peek_bd (q := a * (N.length + 1) + n * d + 1) _ _ fun _ => by dsimp only; split; exacts [.ask fun _ => ih _ (u _) .., (ih _ (u _) ..).le (by omega) le_rfl]).le (by rw [Nat.succ_mul]; omega) le_rfl
  | leak _ ih => rintro _ (_ | _ | _ | _ | u) _ _; rw [onlyC]; split; exacts [.ret, ih _ (u _) ..]
  | @sign _ _ _ _ n _ ih =>
    rw [Nat.succ_mul n, ← add_assoc]; rintro _ (_ | _ | u | ⟨e, u⟩) _ _ <;> rw [onlyC]
    exacts [(if_pos rfl).symm ▸ .sign fun _ => (ih _ (u _) ..).le (by omega) le_rfl, (if_neg e).symm ▸ (b ..).ofC fun _ => ih _ (u _) ..]
theorem lenP (ω) : ∀ R L D, ((S.gameP x A R L D).calls ((SC.cip ff).ans ω)).length ≤ a + n * d := by
  induction h with
  | ret => exact fun _ _ _ => Nat.zero_le _
  | ask _ ih => exact fun _ _ _ => (Nat.succ_le_succ (ih ..)).trans_eq (by omega)
  | leak _ ih => exact fun _ _ _ => ih ..
  | @sign _ _ _ _ n _ ih => intros; rw [Nat.succ_mul n, ← add_assoc]; exact ((fwd_eq ..).2.2 _).trans_le (add_le_add (ih ..) ((b ..).len _))
attribute [local irreducible] pr Tr sm in
theorem trans : ∀ (E : _ → Prop) T U D0 (D : ι → _), Kn T U → #U + 4 * (a + n * d) ≤ 2 ^ 133 → Tr (4 * (a + n * d)) U (fun ω => E fun i => S.resG x i (fo ω) (fun _ q => ((SC.cip ff).ans ω q, ())) A () D0 (D i))
    fun f => (pr fun τ : Fin a → Out => E fun i => S.resG x i f (anF f) A (.ofFn τ, T) D0 (D i)) + a * ((ρ + 1) / 2 ^ 192) := by
  have r0 := zero_le_one.trans rho1
  have lf : ∀ {m U} (a : ℕ) (P : Prop), Tr m U (fun _ => P) fun _ => (pr fun _ : Fin a → Out => P) + a * ((ρ + 1) / 2 ^ 192) := fun a P => (Tr.leaf P).mono (Nat.zero_le _) (fun _ _ => id)
    (sum_le_sum fun _ _ => le_add_of_le_of_nonneg ((pr_eq _).trans (av_const _)).ge (by positivity)) fun _ => by split <;> norm_num
  induction h with
  | ret => intros; simp only [resG]; exact lf ..
  | @leak j _ _ _ _ ih => exact fun E T U D0 D => ih _ (fun g => E fun i => if j = i then (∅, D i) else g i) T U D0 D
  | @sign j r k a n _ ih =>
    intro E T U D0 D t l; rw [Nat.succ_mul n, ← add_assoc a, mul_add] at l ⊢
    exact Tr.prog (b (x j).1 r ((x j).2 r)) (X := fun v L ω => E fun i => S.resG x i (fo ω) (fun _ q => ((SC.cip ff).ans ω q, ())) (k v) () D0 (D i ∪ {e ∈ L | j = i → kind e.1 = 3}))
      (Y := fun v L f => (pr fun τ : Fin a → Out => E fun i => S.resG x i f (anF f) (k v) (.ofFn τ, T) D0 (D i ∪ {e ∈ L | j = i → kind e.1 = 3})) + a * ((ρ + 1) / 2 ^ 192)) (fun _ _ _ => add_nonneg (pr_nonneg _) (by positivity)) U ∅ (by omega)
      fun v L V u => ih v E T V _ _ (t.ext u) (by have := u.2.1; omega)
  | @ask q k a n _ ih =>
    intro E T U D0 D t l
    refine (Tr.pick (m := 4 * (a + n * d)) (B := a * ((ρ + 1) / 2 ^ 192)) (by omega) t (by positivity) (fun _ _ => ⟨le_add_of_nonneg_left (pr_nonneg _), (add_comm ..).trans_le (add_le_add_right (pr_le_one _) _)⟩)
      (fun e V u w => ih e E _ V (ins e D0) (ins e <| D ·) w (by omega)) q).mono (by omega) (fun _ _ => id) (sum_le_sum fun f _ => le_of_eq ?_) fun _ => add_nonneg (av_nn fun _ => add_nonneg (pr_nonneg _) (by positivity)) (by positivity)
    rw [av_add, av_const, Nat.cast_succ, add_mul, one_mul, add_assoc, ← pr_equiv (Fin.consEquiv fun _ => Out), pr_avg]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]; rfl
theorem perm (E : _ → Prop) (l : a + n * d ≤ 2 ^ 131) : pr (fun ω : Cw => E fun i => S.resG x i (fo ω) (fun _ q => ((SC.cip ff).ans ω q, ())) A () ∅ ∅) ≤
    ρ ^ (4 * (a + n * d)) * ((av fun τ : Fin a → Out => pr fun f => E fun i => S.resG x i f (anF f) A (.ofFn τ, ∅) ∅ ∅) + a * ((ρ + 1) / 2 ^ 192)) := by
  have u : cn ff ∅ = univ := eq_univ_of_forall fun _ => mC.2 fun _ m => (notMem_empty _ m).elim
  have v : cF ∅ = univ := eq_univ_of_forall fun _ => mF.2 fun _ m => (notMem_empty _ m).elim
  have p : (0 : ℝ) < Fintype.card ro.Ω := by exact_mod_cast Fintype.card_pos
  have := trans (x := x) b h E ∅ ∅ ∅ (fun _ => ∅) ⟨Subset.rfl, fun _ => .inl⟩ (by rw [card_empty]; omega) (Fintype.card Cw / Fintype.card ro.Ω) (by positivity) (by rw [u, v, card_univ, card_univ, div_mul_cancel₀ _ p.ne'])
  rw [u, v] at this
  refine (pr_card this).trans_eq ?_
  have c : (0 : ℝ) < Fintype.card Cw := by exact_mod_cast Fintype.card_pos
  simp only [pr_eq]; rw [av_comm, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, av.eq_1 (X := ro.Ω)]; generalize a * (_ : ℝ) = y; generalize (∑ _ : ro.Ω, _ : ℝ) = z; field_simp
end
variable {F : Key → Tk} {nm opn pt} {p p' ε : ℝ} {l : ℕ} (o : S.OK F nm opn pt p' l)
include o
theorem vr_eq (ω a r s) : S.vr ω a r s = ((S.run a r s).run (ro.ans ω), {e ∈ ro.log ω (S.run a r s) ∅ | kind e.1 = 3}) := have v := run_ok o ω a r s
  Prod.ext v.1.symm (Finset.ext fun e => ⟨fun m => mem_filter.2 ⟨(v.2 ∅).1 m, (mem_filter.1 m).2⟩, fun m => have m := mem_filter.1 m; empty_union (S.vr ω a r s).2 ▸ ((v.2 ∅).2 e m.1).resolve_right (by
    rintro (u | ⟨j, u, y, -, w, -, rfl | ⟨w, -⟩⟩); exact u.2 m.2
    all_goals cases m.2.symm.trans (w.kind.trans (CompiledCircuits.BlakeRowVerifier.kd_tg (by omega))))⟩)
theorem resG_eq (t : ∀ z : In, z.1 ∈ N → kind z ≠ 4) {f} (A : GmP ι _ Rq Rl α) : let ω := mixC N f0 f; ∀ s D0 D, S.resC ω (x i) (S.onlyC x i N f0 A s D0) D = S.resG x i ω (anF ω) A s D0 D := by
  intro ω; induction A with
  | ret => exact fun _ _ _ => rfl
  | leak _ _ ih => intro s D0 D; rw [onlyC, resG]; split; exacts [rfl, ih ..]
  | sign j r k ih =>
    intro s D0 D; rw [onlyC, resG]; split
    · subst j; rw [resC, vr_eq o, ih]; simp only [true_imp_iff]
    · rw [resC_of, ih, Ideal.log_cup, filter_true_of_mem fun _ _ e => absurd e ‹_›]
  | ask q k ih =>
    intro s D0 D; obtain ⟨g, u, e⟩ := resC_peek (S := S) (ω := ω) N _
    have w := sm_eq (f := mixC N f0 fun z => g z.1 z.2.1) (g := ω) (T := s.2) (q := q) (fun z y => if_ctx_congr Iff.rfl (fun m => (u _ m _).trans ((if_pos m).trans (congrArg (fun b => f (z.1, z.2.1, b)) (y.resolve_right (t z m)).symm))) fun _ => rfl) (s.1.headD default)
    rw [onlyC, e, resG, anF, w.1, ← anF, ← ih, ins.eq_1 _ D]; dsimp only; split; exacts [congrArg (S.resC ω _ _ <| insert · D) (w.2 ‹_›), rfl]
theorem linkP {ω} (A : GmP ι _ Rq Rl α) : ∀ R L D0 D D', let P := S.gameP x A R L D0; let y := P.run ((SC.cip ff).ans ω); let z := S.resG x i (fo ω) (fun _ q => ((SC.cip ff).ans ω q, ())) A () D0 D'
    i ∉ y.2.2.1 → S.Rec i R (back D) D' → z.1 = y.2.2.2 ∧ S.Rec i y.2.1 (back ((SC.cip ff).log ω P D)) z.2 := by
  induction A with
  | ret => exact fun _ _ _ _ _ _ u => ⟨rfl, u⟩
  | ask _ _ ih =>
    refine fun _ _ _ _ _ e u => ih _ _ _ _ _ _ e ?_
    erw [back_ins, ins]; split; swap; exact u
    exact ⟨insert_subset_insert _ u.1, (forall_mem_insert ..).2 ⟨.inl (mem_insert_self ..), fun e m => (u.2 e m).imp mem_insert_of_mem (·.mono (fun _ => id) (subset_insert ..))⟩⟩
  | leak j k ih => intro R L D0 D D' _ _ z e u; rw [show z = _ from if_neg fun v : j = i => e ((gameP_sub (k _) _ _ _ D).1 (v ▸ .head _))]; exact ih _ _ _ _ _ _ e u
  | sign j r k ih =>
    intro R L D0 D D'; simp only [gameP]; rw [run_bnd, Ideal.log_bnd, resG, (fwd_eq (β := α) ..).1]; intro e u
    refine ih _ _ _ _ _ _ e ?_
    rw [(fwd_eq (β := α) ..).2.1, Ideal.log_cup]
    refine ⟨union_subset_union u.1 (filter_subset ..), fun e m => (mem_union.1 m).elim (fun m => (u.2 e m).imp (mem_union_left _) (·.mono (fun _ => .imp fun _ => .imp_left (.tail _)) subset_union_left)) fun m => ?_⟩
    by_cases c : j = i; swap; exact .inl (mem_union_right _ (mem_filter.2 ⟨m, (absurd · c)⟩))
    exact (((run_ok o ..).2 ∅).2 e m).imp (fun y => mem_union_right _ (mem_filter.2 ⟨m, fun _ => by rw [empty_union, vr_eq o] at y; exact (mem_filter.1 y).2⟩)) (·.mono (fun _ z => ⟨r, c ▸ .head _, z⟩) subset_union_right)
attribute [local irreducible] onlyC resG resC pr av in
theorem any_dev (H : S.Hid F N p l) (t : ∀ z : In, z.1 ∈ N → kind z ≠ 4) {φ d a n m} (b : ∀ x r k, Only φ (S.run x r k) d) {A : _ → GmP ι _ Rq Rl α} (h : ∀ e, (A e).Bd a n ∧ ∀ i, (A e).Per i m) (q0 : a + n * d ≤ 2 ^ 131) {gs : _ → List Key} {G : ℕ} (g : ∀ y, (gs y).length ≤ G) :
    pr (fun z : (ι → Key × (Rq → Sd)) × Cw => ∃ i, (z.1 i).1 ∈ gs (S.resG z.1 i (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) (A fun j => F (z.1 j).1) () ∅ ∅)) ≤
    ρ ^ (4 * (a + n * d)) * (Fintype.card ι * (m * (2 * (a * (N.length + 1) + n * d : ℕ) + m * l) * p + Fintype.card Tk * G / Fintype.card Key) + a * ((ρ + 1) / 2 ^ 192)) := by
  refine (pr_av _).trans_le ((av_le fun z => perm (x := z) b (h fun j => F (z j).1).1 (fun y => ∃ i, (z i).1 ∈ gs (y i)) q0).trans ((av_mul ..).trans_le (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans rho1) _))))
  rw [av_add, av_const, av_comm]
  refine add_le_add_left ((av_le fun τ => (pr_av fun w : (ι → _) × ro.Ω => ∃ i, (w.1 i).1 ∈ gs (S.resG w.1 i w.2 (anF w.2) (A fun j => F (w.1 j).1) (.ofFn τ, ∅) ∅ ∅)).ge.trans
    (pr_any fun i => pr_upd i fun z => (pr_mixC N _).trans_le ((av_le fun f0 => ?_).trans (av_const _).le))).trans (av_const _).le) _
  refine le_of_eq_of_le (congrArg pr (funext fun y => ?_)) (H gs _ (fun e => S.onlyC z i N f0 (A (update (fun j => F (z j).1) i e)) (.ofFn τ, ∅) ∅) _ m f0 g fun e => capP b (h _).1 ((h _).2 i) _ _)
  dsimp only
  rw [← resG_eq o t, update_self, show (fun j => F (update z i y.1 j).1) = update (fun j => F (z j).1) i (F y.1.1) from funext fun j => by simp only [update_apply]; split <;> rfl, onlyC_eq (x' := z) fun j n => update_of_ne n ..]
variable {R : ℕ → Fm β W} {G : ℕ} (key : ℕ → W → Key)
attribute [local irreducible] Ideal.log gameP onlyC resG resC Ideal.Pr pr Fm.dec OP.run Sig.Col Ln.Know back in
/-- UNFORGEABILITY UNDER THE CIPHER: a calls, either way, n requests in all, m to each device, d calls a run -/
theorem eufC [Nonempty β] (H : S.Hid F N p l) (t : ∀ z : In, z.1 ∈ N → kind z ≠ 4) (e0 : 0 ≤ ε) (e1 : 1 / 2 ^ 192 ≤ G * ε) (k : ∀ g < G, (R g).OK ε) {φ d a n m} (b : ∀ x r k, Only φ (S.run x r k) d) {A : _ → GmP ι _ Rq Rl α} (h : ∀ e, (A e).Bd a n ∧ ∀ i, (A e).Per i m) :
    let Q := a + n * d; Q ≤ 2 ^ 131 → pr (fun z : (ι → Key × (Rq → Sd)) × Cw => let P := S.gameP z.1 (A fun j => F (z.1 j).1) [] [] ∅; let y := P.run ((SC.cip ff).ans z.2)
      ¬ Good R G S.lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 y.2.2.2 (back ((SC.cip ff).log z.2 P ∅))) ≤ ρ * (Q * (G * ε) + 3 / 2 * Q ^ 2 / 2 ^ 256) +
    ρ ^ (4 * Q) * (Fintype.card ι * (m * (2 * (a * (N.length + 1) + n * d : ℕ) + m * l) * p + Fintype.card Tk * (G * Q : ℕ) / Fintype.card Key) + a * ((ρ + 1) / 2 ^ 192)) := by
  intro Q q0; let P := fun z : ι → Key × (Rq → Sd) => S.gameP z (A fun j => F (z j).1) [] [] ∅; have r0 := zero_le_one.trans rho1
  have v : ∀ z ω, ((P z).run ((SC.cip ff).ans ω)).2.2.2 ⊆ back ((SC.cip ff).log ω (P z) ∅) := fun _ _ => (gameP_sub _ _ _ _ ∅).2 (empty_subset _)
  let gs := fun y : Finset Ent × Finset Ent => (List.range G ×ˢ y.1.toList.take Q).map fun x => key x.1 ((R x.1).dec y.2 x.2 (epsilon ((R x.1).Acc y.1 x.2)))
  refine (pr_or (p := fun z => let D := back ((SC.cip ff).log z.2 (P z.1) ∅); ¬ (¬ sig.Col (· ∈ D) ∧ ∀ g < G, (R g).N.Know (R g).V (fun x T a => (R g).Rel x ((R g).ex x T a)) D))
    (q := fun z => ∃ i, (z.1 i).1 ∈ gs (S.resG z.1 i (fo z.2) (fun _ q => ((SC.cip ff).ans z.2 q, ())) (A fun j => F (z.1 j).1) () ∅ ∅)) fun z u => or_iff_not_imp_left.2 fun c => by_contra fun x => u ⟨v .., fun g l e w s => ⟨?_, fun j m t d => x ⟨j, ?_⟩⟩⟩).trans
    (add_le_add (pr_prod (by positivity) fun z => (Pr_eq (SC.cip ff) _).trans_le (knowD (fun g => (R g).N) (fun g l => (k g l).safe) e0 e1 q0 (P z) (lenP b (h _).1 · [] [] ∅))) ?_)
  rotate_left
  · have := (not_not.1 c).2 g l; have s := s.mono (v ..); unfold Ln.Know at this; unfold Fm.dec; exact this _ _ _ _ s.1 s.2.1 s.2.2
  · obtain ⟨y1, y2⟩ := linkP (ω := z.2) o (A fun j => F (z.1 j).1) [] [] ∅ ∅ ∅ m ⟨empty_subset _, fun _ m => by simp [back] at m⟩; have c := (not_not.1 c).1
    refine List.mem_map.2 ⟨(g, e), List.mem_product.2 ⟨List.mem_range.2 l, ?_⟩, ?_⟩ <;> rw [y1]
    · rw [List.take_of_length_le ((length_toList _).trans_le ((card_le_card (v ..)).trans (by unfold back; exact card_image_le.trans ((card_filter_le ..).trans ((log_card ..).trans ((zero_add _).trans_le (lenP b (h _).1 ..)))))))]; exact mem_toList.2 s.2.1
    · rw [((epsilon_spec ⟨w, s⟩).mono (v ..)).uniq c (s.mono (v ..)), ← Fm.dec_cut (k g l) c y2.1 y2.2 fun ⟨r, a, b⟩ => t r a b]; exact d
  exact any_dev o H t b h q0 fun _ => by rw [List.length_map, List.length_product, List.length_range]; exact Nat.mul_le_mul_left _ (List.length_take_le ..)
#print axioms eufC
end Sgn
end TowerProofs.SqueezeOracle
