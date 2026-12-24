import Vrf.Qrom.Proof.Normal.InnerInputs
import Vrf.Qrom.Proof.Normal.InnerWeak
import Vrf.Qrom.Proof.Samples.Forms
/-! # Part (e), and (d) with the sample lemma proved -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
open Quantum.Lifting (law_fixSide)
variable {Q G Z X α β σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {n r : ℕ}

theorem fixed_past (g : (x : G) → RG x) (H : (z : Z) → V z) (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ)
    (f : α × σ → Prog G RG β) : fixed (Math.join g H) (p.serve (past V h) s >>= fun y => left (f y)) =
      fixed g ((Quantum.fixSide H p).serve h s >>= f) := by
  simp only [fixed_seq, fixed_left, fixed_serve, law_fixSide]
  congr 2; funext c s
  cases c; exacts [fixed_left .., rfl]
variable {S : Scheme Q R} [Fintype S.In] [Nonempty S.In] [Fintype X] {plain : ∀ pk k u, NoDraw (S.eval pk k u)} {corrupt asked : Bool} {b : S.Leak}
omit [Fintype S.In] [Nonempty S.In] in
theorem mean_run' (g) (p : Prog _ (Two R (Sys n plain corrupt asked).Reply) _) (k : Fin n → S.PK × S.SK) :
    mean (fixed g (p.serve (Sys n plain corrupt asked).host (fun i => (k i).1, (fun i => ((k i).2, (k i).2), []), []) >>= fun y =>
      guesses (scheme.valued S (S.lasting n corrupt asked) plain) true y.1 y.2)) ind =
    mean (lawWith ((rules S corrupt asked g fun i => (k i).1).host g) p (opening k)) fun y =>
      ind ((rules S corrupt asked g fun i => (k i).1).Wins y) := by
  simpa only [and_true, id_map'] using mean_run g (fun _ => True) p k
theorem inputs_keep : ∀ c s, quiet c → ∃ f, Samples.Lead (Sum.elim quiet fun _ => true) 1 f ∧
    (fromInputs S X n r plain corrupt asked b).host c s = (·, s) <$> f := by
  rintro ((x | z) | e | a | (p | e) | c) s h
  · refine ⟨_, ?_, rfl⟩; exact ⟨rfl, one_pos, fun _ => trivial⟩
  · refine ⟨_, ?_, rfl⟩
    cases holder s.1 z.1
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, fun _ => trivial]
  · nomatch h
  · nomatch h
  · exact p.elim
  all_goals refine ⟨_, ?_, rfl⟩; exact fun _ => ⟨rfl, one_pos, fun _ => trivial⟩
variable {A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (Hashed X n plain corrupt asked).Reply) (Option ((Fin n × X) × S.Out))} {q d h : ℕ}
  (hA : A.Meets reading (Law.Plain quiet · 1) q d h)
variable (r b) in
abbrev reader (A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (Hashed X n plain corrupt asked).Reply) (Option ((Fin n × X) × S.Out))) :=
  A.inside (fromInputs S X n r plain corrupt asked b)
variable (r b) in
abbrev poolSim (A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (Hashed X n plain corrupt asked).Reply) (Option ((Fin n × X) × S.Out))) (t : ℕ) :=
  Samples.simulator (reader r b A) t ((r - t) / (2 * t)) r none
theorem in_pool (t) (k) (u : Fin n → Fin r → S.In) : let M i x := x ∈ Set.range (u i); let p := (poolSim r b A t).shadow (k, fun j i => u i j)
    Leaves (fun a => ∀ e ∈ a, M e.1.1 e.1.2) p ∧ Law.Calls (fun c => !decide (inside M c)) p 0 := by
  intro M p
  have m {y : Fin n → S.In} (hy : y ∈ Set.range fun j i => u i j) (i) : M i (y i) := hy.imp fun _ e => congrFun e i
  have := stays_tree (T := Set.range fun j i => u i j) (M := inside M) (P := fun a => ∀ e ∈ a, M e.1.1 e.1.2)
    (h := (fromInputs S X n r plain corrupt asked b).host) (last := (fromInputs S X n r plain corrupt asked b).last) (by
      rintro ((x | z) | e | (⟨i, x, a⟩ | i) | (p | e) | c) s
      · exact ⟨trivial, fun _ => trivial⟩
      · simp only [fromInputs]; cases holder s.1 z.1
        exacts [⟨trivial, fun _ => trivial⟩, fun _ _ => trivial]
      exacts [fun _ hy => ⟨m hy _, fun _ => trivial⟩, fun _ hy => ⟨m hy _, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, p.elim,
        fun _ hy => ⟨m hy _, fun _ => trivial⟩, fun _ hy => ⟨m hy _, fun _ => trivial⟩])
    (by rintro (_ | a) s; exacts [fun _ h => (nomatch h), fun _ hy _ e => by cases e; exact m hy _]) (A.tree k) (k, [])
  have := Samples.fromPool _ _ _ _ _ _ (reader r b A) t ((r - t) / (2 * t)) r none k _ _ _ this.1 this.2 fun _ h => (nomatch h)
  exact ⟨this.1, this.2 _ fun g hg => by simp [hg]⟩
include hA
theorem reader_reads (k) : Samples.Reads ((reader r b A).tree k) (q + h + 1) := by
  have := Samples.inside _ _ _ _ _ _ _ _ _ _ A (fromInputs S X n r plain corrupt asked b) quiet reading Sum.isRight _ 1 q d h 1 0 1 hA inputs_keep
    (fun _ => trivial) (by
      rintro ((x | z) | e | (⟨i, x, a⟩ | i) | (p | e) | c) s
      · exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [fromInputs]; cases holder s.1 z.1 <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
      all_goals first | exact p.elim | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨Bool.toNat_le _, fun _ => trivial⟩)
    (by rintro (_ | a) s; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩])
  exact Samples.reads_of_caps (fun _ => rfl) (this.2 k) (by omega)
theorem reader_meets (u) (hu : ∀ x, u (.inl (.inl x)) = false) : (reader r b A).Meets (Sum.elim u fun _ => false)
    (Samples.Lead (Sum.elim quiet fun _ => true) 1) q d h := by
  have := Samples.inside _ _ _ _ _ _ _ _ _ _ A (fromInputs S X n r plain corrupt asked b) quiet reading
    (Sum.elim u fun _ => false) _ 1 q d h 1 0 0 hA inputs_keep
    (fun _ => trivial) (by
      rintro ((x | z) | e | (⟨i, x, a⟩ | i) | (p | e) | c) s
      · exact ⟨(congrArg Bool.toNat (hu x)).le, fun _ => trivial⟩
      · simp only [fromInputs]; cases holder s.1 z.1 <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
      all_goals first | exact p.elim | exact ⟨Nat.zero_le _, fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩ | exact ⟨Bool.toNat_le _, fun _ => trivial⟩)
    (by rintro (_ | a) s; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩])
  simpa only [zero_add, add_zero, one_mul] using this
/-- The sample lemma under the challenger that serves every input, and then the pools. -/
theorem pool_near (l : q + h + 1 ≤ r) (ρ : Rules n S.In S.Aux S.Out S.Proof S.Leak S.SK) (g : (x : Q) → R x) (H : S.PK × X → S.In) (k) (s) :
    mean (unif (X → Fin n → S.In)) (fun O => mean (lawWith (Quantum.Lifting.beside (Quantum.Lifting.beside ((ρ.within fun _ _ => True).host g) H) O)
      ((fromInputs S X n r plain corrupt asked b).run A.shadow k) s) fun y => ind ((ρ.within fun _ _ => True).Wins y)) ≤
    mean (unif (Fin n → Fin r → S.In)) (fun u => mean (lawWith ((ρ.within fun i x => x ∈ Set.range (u i)).host g)
      (Quantum.fixSide H ((poolSim r b A (q + h + 1)).shadow (k, fun j i => u i j))) s) fun y => ind ((ρ.within fun i x => x ∈ Set.range (u i)).Wins y)) +
    .ofReal (2 * (6 * (q + h + 1 : ℕ) ^ 2 / r)) := by
  have still : Still quiet ((ρ.within fun _ _ => True).host g) := by
    rintro (x | e | a | (p | e) | c) s h
    exacts [⟨_, rfl⟩, (nomatch h), (nomatch h), p.elim, ⟨_, rfl⟩, ⟨_, rfl⟩]
  have := (le_of_within (φ := (ρ.within fun _ _ => True).Wins) ((Samples.simulates_of Samples.forms _ _ _ _ _ _ _ _ _ 1 q d h _ (reader_meets (r := r) (b := b) hA (fun _ => false) fun _ => rfl)
    (reader_reads hA) (unif (Fin n → S.In)) r none k ⟨_, .pure s, Quantum.Lifting.beside ((ρ.within fun _ _ => True).host g) H⟩ l).1
    (Quantum.Lifting.still_beside still H) _)).1
  simp only [PMF.pure_bind] at this
  rw [← (same_aside _ (inside_same hA (fun c s h => (inputs_keep c s h).imp fun _ => And.right) k)) _ _ s, aside_unif _ _ _ s,
    mean_lawWith_sample_seq, mean_lawWith_sample_seq, iid_unif, ← mean_unif_congr (Equiv.piComm fun (_ : Fin n) (_ : Fin r) => S.In)] at this
  simp only [← fixSide_eq, law_fixSide] at this ⊢
  exact this.trans (add_le_add (mean_mono _ fun u _ => restrict ρ g H _ (in_pool _ k u).2 (in_pool _ k u).1 s) le_rfl)
theorem real_le (g : (x : Q) → R x) (k : Fin n → S.PK × S.SK) (hk : Injective fun i => (k i).1) (H : S.PK × X → S.In) (O : X → Fin n → S.In) :
    let ρ := (rules S corrupt asked g fun i => (k i).1).within fun _ _ => True
    mean (fixed (Math.join g (hashOf (fun i => (k i).1) H O)) (hashedRun A.shadow k >>= fun y =>
      guesses (hashedValues S X n plain corrupt asked) true y.1 y.2)) ind ≤
    mean (lawWith (Quantum.Lifting.beside (Quantum.Lifting.beside (ρ.host g) H) O)
      ((fromInputs S X n r plain corrupt asked b).run A.shadow fun i => (k i).1) (opening k)) (fun y => ind (ρ.Wins y)) +
    mean (fixed (hashOf (fun i => (k i).1) H O) ((hashedRun A.shadow k).via (Math.fill g) >>= fun y =>
      clashes (points (fun i => (k i).1) h y.1 (desk y.2).2.2))) ind := by
  intro ρ
  have own : (fun x i => hashOf (fun i => (k i).1) H O ((k i).1, x)) = O := by
    funext x i; simp only [hashOf, holder_self hk, Option.elim]
  refine le_trans ?_ (add_le_add (translate (rules S corrupt asked g fun i => (k i).1) rfl rfl g H O _ A.shadow (opening k) rfl rfl) le_rfl)
  have e := congrArg (mean · fun y => ind (∃ z ∈ points (fun i => (k i).1) h y.1 y.2.2.2.2, ∃ z' ∈ points (fun i => (k i).1) h y.1 y.2.2.2.2,
    hashOf (fun i => (k i).1) H O z = hashOf (fun i => (k i).1) H O z' ∧ z ≠ z')) (run_desk (plain := plain_inner X plain) (corrupt := corrupt) (asked := asked)
    (Math.join g (hashOf (fun i => (k i).1) H O)) (A.shadow fun i => (k i).1) (fun i => (k i).1, (fun i => ((k i).2, (k i).2), []), []))
  simp only [mean_map, rules_inner, own] at e
  simp only [fixed_seq _ (Prog.via _ _), fixed_fill, fixed_clashes, mean_bind, mean_pure]
  refine (mean_run' (plain := plain_inner X plain) _ _ k).trans_le (le_of_le_of_eq ?_ (congrArg _ e.symm))
  rw [rules_inner, own]
  refine le_of_le_of_eq (mean_mono _ fun y hy => le_trans (ind_mono fun w => ?_) (ind_or_le _ _)) (mean_add ..)
  refine (Classical.em _).imp (⟨w, ·⟩) fun u => ?_
  push Not at u
  obtain ⟨a, ha, x, hx, u⟩ := u
  obtain ⟨_, ha', v, -⟩ := w
  obtain rfl := Option.mem_unique ha ha'
  have := grows _ _ (calls_shadow (hA.2 _) (by rintro ((x | z) | c) h <;> first | rfl | exact absurd rfl h) _) k y hy
  refine ⟨((k a.1.1).1, x), List.mem_append_right _ (List.mem_filterMap.2 ⟨_, (List.take_of_length_le this).symm ▸ hx, rfl⟩),
    ((k a.1.1).1, a.1.2), List.mem_append_left _ (by rw [Option.mem_def.1 ha]; simp), ?_, fun e => v (.inl ((Prod.mk.inj e).2 ▸ hx))⟩
  simpa only [hashOf, holder_self hk, Option.elim] using u
theorem pool_keyed (l : q + h + 1 ≤ r) (g : (x : Q) → R x) (k : Fin n → S.PK × S.SK) (hk : Injective fun i => (k i).1) :
    let W := poolValues S n r plain corrupt asked
    mean ((Env.random fun _ => unif S.In).law ((hashedRun A.shadow k >>= fun y =>
      guesses (hashedValues S X n plain corrupt asked) true y.1 y.2).via (Math.fill g))) ind ≤
    mean ((unif (Fin n → Fin r → S.In)).bind fun u => fixed g ((aside (fun _ => unif S.In) ((poolSim r b A (q + h + 1)).shadow
      (fun i => (k i).1, fun j i => u i j))).serve (probed W true).host (fun i => ((k i).1, u i), (fun i => ((k i).2, (k i).2), []), []) >>= fun y =>
        guesses W true y.1 y.2)) ind + .ofReal (2 * (6 * (q + h + 1 : ℕ) ^ 2 / r) +
      Quantum.collisionBound (q + h) (d + h) (h + 1) (1 / Fintype.card S.In)) := by
  intro W
  have c := collide hA g k
  have c0 := (Env.pr_nonneg ..).trans c
  have c := (Env.ofReal_pr ..).symm.trans_le (ENNReal.ofReal_le_ofReal c)
  rw [law_laid fun i => (k i).1, ← Env.law_sample_seq] at c ⊢
  simp only [serve_aside, fixed_aside]
  rw [← Env.law_sample_seq, ENNReal.ofReal_add (by positivity) c0, add_comm (ENNReal.ofReal _), ← add_assoc, mean_ind_true, mean_ind_true]
  refine (mix_pr (Quantum.Lifting.tabled_random _ _) fun H => ?_).trans (add_le_add (add_le_add le_rfl c) le_rfl)
  have tab (O : X → Fin n → S.In) {γ : Type} (p : Prog _ _ γ) : fixed H (p.via (laid (fun i => (k i).1) O)) = fixed (hashOf (fun i => (k i).1) H O) p :=
    fixed_via H _ _ (fun z => by simp only [laid, hashOf]; cases holder (fun i => (k i).1) z.1 <;> rfl) p
  simp only [← mean_ind_true, fixed_seq H (sample _), fixed_sample, mean_bind, tab, fixed_fill, fixed_past]
  rw [add_right_comm]
  have near := pool_near (b := b) hA l (rules S corrupt asked g fun i => (k i).1) g H (fun i => (k i).1) (opening k)
  have e (u : Fin n → Fin r → S.In) := mean_run' (S := pooled S r) (plain := fun pk k u => by
    show NoDraw (ite ..); split_ifs; exacts [plain .., trivial]) (corrupt := corrupt) (asked := asked) g
    (Quantum.fixSide H ((poolSim r b A (q + h + 1)).shadow (fun i => (k i).1, fun j i => u i j))) fun i => (((k i).1, u i), (k i).2)
  simp only [rules_pooled] at e
  refine (mean_mono _ fun O _ => real_le (r := r) (b := b) hA g k hk H O).trans ((mean_add ..).trans_le (add_le_add (near.trans ?_) le_rfl))
  exact add_le_add (mean_congr _ fun u _ => (e u).symm).le le_rfl
end Vrf.Qrom.Normal.Rows
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math Rows
open Common hiding right low map_bind
theorem weak_holds : Weak := weak_of (Samples.simulates_of Samples.forms)
theorem pool : Pool := by
  intro Q X R S _ _ _ n r plain corrupt asked b E m q d h W W' A hE _ hA l t B
  have m : (probed W true).mark = quiet := by funext c; rcases c with _ | _ | _ | _ <;> rfl
  have m' : (probed W' true).mark = quiet := by funext c; rcases c with _ | _ | _ | _ <;> rfl
  rw [m] at hA; rw [m']
  refine ⟨?_, Samples.keeps _ _ _ _ _ _ _ _ _ 1 q d h _ (reader_meets hA _ fun _ => rfl) (reader_reads hA) _ _ _ (Samples.copies_le l)⟩
  have c0 : 0 ≤ Quantum.collisionBound (q + h) (d + h) (h + 1) (1 / Fintype.card S.In) := by unfold Quantum.collisionBound; positivity
  have := pr_keyed hE (κ := keys n S) (add_nonneg (by positivity) c0) (fun k => ¬ Injective fun i => (k i).1)
    (p := aside (fun _ => unif S.In) (((probed W true).game (guesses W true)).run A.shadow ()))
    (p' := ((probed W' true).game (guesses W' true)).run (fun k => aside (fun _ => unif S.In) (B.shadow (fun i => (k i).1, fun j i => (k i).2 j))) ())
    (fun g => (congrArg (fun p => fixed g (aside _ p)) (game_run (plain := plain_inner X plain) ..)).trans (start_fill g _))
    (fun g => (congrArg (fixed g) (game_run (S := pooled S r) ..)).trans (by
      rw [fixed_seq, keys_pooled, PMF.bind_bind]; simp only [PMF.bind_map]; rfl))
    fun g k hk => pool_keyed (b := b) hA l g k (not_not.1 hk)
  have e : 12 * (t : ℝ) ^ 2 / r = 2 * (6 * (q + h + 1 : ℕ) ^ 2 / r) := by simp only [t]; ring
  rw [System.chance, System.chance, world, Env.Pr, law_beside, ← Env.Pr, e]
  exact this.trans_eq (by ring)
end Vrf.Qrom.Normal
